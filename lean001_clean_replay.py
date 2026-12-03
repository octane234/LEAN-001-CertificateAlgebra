#!/usr/bin/env python3
"""Reproduce LEAN-001 in a new directory and fresh Elan home; no source edits."""
import argparse, collections, csv, hashlib, io, json, os, pathlib, platform, re, shutil, subprocess, sys, tempfile, zipfile

EXPECTED = '8d9e6630edc52c57f7d49900c32d979c5ee303cb368deedadeae0014d98fa99c'
COMMIT = '0b77e12952ad39077d80d8bd6b66d601f225c321'
MODULES = dict(zip('Relational Contracts Witnesses JoinTree JoinTreeConstructive Pareto ParetoFinite Temporal Incremental Abstraction Sufficiency'.split(), [7,11,13,18,24,29,24,23,34,32,41]))
AUDIT = re.compile(r"^'([^']+)' (?:does not depend on any axioms|depends on axioms: \[(.*)\])$")

def digest(p): return hashlib.sha256(p.read_bytes()).hexdigest()
def decode(b): return b.decode('utf-16' if b.startswith((b'\xff\xfe',b'\xfe\xff')) else 'utf-8-sig')
def require(ok, msg):
    if not ok: raise RuntimeError(msg)
def parse(s):
    audits, outputs = [], []
    for line in s.splitlines():
        line=line.strip()
        if not line: continue
        m=AUDIT.fullmatch(line)
        if m: audits.append((m[1],tuple(sorted(x.strip() for x in (m[2] or '').split(',') if x.strip()))))
        else: outputs.append(line)
    return audits, outputs

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('archive',type=pathlib.Path)
    ap.add_argument('--preflight',action='store_true',help='Only verify and stage the exact archive, without compiling.')
    ap.add_argument('--work-parent',type=pathlib.Path,default=None,help='Existing directory in which to create a fresh replay folder.')
    args=ap.parse_args()
    archive=args.archive.resolve(); require(digest(archive)==EXPECTED,'Archive SHA-256 mismatch')
    work=pathlib.Path(tempfile.mkdtemp(prefix='LEAN-001-clean-',dir=args.work_parent)).resolve()
    project=work/'project'; project.mkdir(); evidence=work/'replay-logs'; evidence.mkdir()
    print('Replay directory:',work,flush=True)
    with zipfile.ZipFile(archive) as z:
        require(z.testzip() is None,'ZIP CRC failure')
        names=set()
        for entry in z.infolist():
            name=entry.filename.replace('\\','/'); rel=pathlib.PurePosixPath(name)
            require(not rel.is_absolute() and '..' not in rel.parts and ':' not in name and name not in names,'Unsafe or duplicate archive path')
            names.add(name); dest=project.joinpath(*rel.parts)
            if entry.is_dir(): dest.mkdir(parents=True,exist_ok=True)
            else: dest.parent.mkdir(parents=True,exist_ok=True); dest.write_bytes(z.read(entry))
        require(len([p for p in project.rglob('*') if p.is_file()])==31,'Unexpected file count')
    records=list(csv.DictReader(io.StringIO(decode((project/'VerificationAudit/SourceHashes.csv').read_bytes()))))
    require(len(records)==17,'Expected 17 source fingerprints')
    def check_hashes():
        for row in records:
            p=project/row['Path'].replace('\\','/')
            require(digest(p)==row['Hash'].lower(),f'Source/configuration mismatch: {p}')
    check_hashes(); require(not (project/'.lake').exists(),'Unexpected project build cache')
    toolchain=(project/'lean-toolchain').read_text().strip()
    require(toolchain=='leanprover/lean4:v4.37.0-rc1','Unexpected toolchain')
    manifest=json.loads((project/'lake-manifest.json').read_text())
    expected={m:parse(decode((project/'VerificationAudit'/f'{m}.txt').read_bytes())) for m in MODULES}
    require(sum(len(a) for a,_ in expected.values())==366,'Unexpected audit count')
    require(sum(len(o) for _,o in expected.values())==15,'Unexpected executable control count')
    for m,n in MODULES.items():
        src=decode((project/'CertificateAlgebra'/f'{m}.lean').read_bytes())
        require(len(re.findall(r'^theorem\s+',src,re.M))==n,f'Theorem count mismatch: {m}')
    print('Preflight PASS: 31 files, 17 hashes, 256 theorem declarations, 366 recorded audits, 15 recorded controls.',flush=True)
    print('Platform:',platform.platform(),flush=True)
    if args.preflight:
        print('NOT COMPILED (--preflight).'); return
    elan=shutil.which('elan'); require(elan is not None,'Elan not installed; install it from the official Lean distribution first.')
    env=os.environ.copy(); env['ELAN_HOME']=str(work/'elan-home')
    for key in ('LEAN_PATH','LEAN_SRC_PATH','LEAN_SYSROOT','ELAN_TOOLCHAIN','LAKE_HOME'):
        env.pop(key,None)
    def run(label, cmd):
        print(f'[{label}]', ' '.join(map(str,cmd)),flush=True)
        r=subprocess.run(cmd,cwd=project,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        (evidence/f'{label}.txt').write_bytes(r.stdout)
        out=r.stdout.decode('utf-8',errors='replace')
        require(r.returncode==0,f'{label} exit {r.returncode}; inspect {evidence/ (label+".txt")}')
        return out
    run('elan-version',[elan,'--version'])
    run('toolchain-install',[elan,'toolchain','install',toolchain])
    prefix=[elan,'run',toolchain]
    ver=run('lean-version',prefix+['lean','--version']); require('4.37.0-rc1' in ver and COMMIT in ver,'Compiler version or commit mismatch')
    run('lake-version',prefix+['lake','--version'])
    run('library-build',prefix+['lake','build']+['+CertificateAlgebra.'+m for m in MODULES])
    check_hashes()
    # Check each actual dependency checkout against the archived revision, not merely the manifest.
    for package in manifest['packages']:
        p=project/manifest['packagesDir']/package['name']
        git=shutil.which('git'); require(git is not None,'git unavailable for checking dependency checkout')
        rev=run('pin-'+package['name'],[git,'-C',str(p),'rev-parse','HEAD']).strip()
        require(rev==package['rev'],f'Dependency revision mismatch: {package["name"]}')
    all_audits=[]; all_outputs=[]
    for m in MODULES:
        actual=parse(run(m,prefix+['lake','env','lean',f'CertificateAlgebra/{m}.lean']))
        require(actual==expected[m],f'Fresh audit or executable output differs from recorded baseline: {m}')
        require(all('sorryAx' not in deps for _,deps in actual[0]),f'Incomplete proof dependency: {m}')
        all_audits.extend(actual[0]); all_outputs.extend(actual[1])
        print(f'{m}: PASS ({len(actual[0])} audit reports, {len(actual[1])} controls)',flush=True)
    check_hashes(); require(digest(archive)==EXPECTED,'Input archive changed')
    distribution=collections.Counter(', '.join(deps) or 'Axiom-free' for _,deps in all_audits)
    summary={'status':'PASS','archive_sha256':EXPECTED,'toolchain':toolchain,'compiler':ver.strip(),'platform':platform.platform(),'theorems':sum(MODULES.values()),'audit_reports':len(all_audits),'executable_controls':len(all_outputs),'dependency_distribution':dict(distribution),'pinned_dependency_checkouts':len(manifest['packages']),'source_hashes':len(records),'module_scope':list(MODULES),'notes':'Research modules only; separate Basic/MathlibTest not compiled explicitly. Audit and control comparison ignores line endings, blank lines, and axiom ordering.'}
    (evidence/'result.json').write_text(json.dumps(summary,indent=2)+'\n',encoding='utf-8')
    print(json.dumps(summary,indent=2)); print('Fresh verification evidence:',evidence)

if __name__=='__main__':
    try: main()
    except Exception as e: print('REPLAY NOT PASSED:',e,file=sys.stderr); sys.exit(1)
