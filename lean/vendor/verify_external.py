"""Check and compile just the vendored cube theorem and its dependencies.
Run in a Mathlib-equipped Lean 4.33.1 environment, e.g.
  lake env python -B vendor/verify_external.py --output build-vendor
The destination is a cache of checked .olean files for subsequent imports.
This script never downloads dependencies and never calls an upstream build script.
"""
from pathlib import Path
import argparse,hashlib,json,os,re,subprocess,sys,time
root=Path(__file__).resolve().parent
def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()
def verify(output,check_only=False):
    output=Path(output).resolve()
    spec=json.loads((root/'manifest.json').read_text(encoding='utf8'))
    order=spec['modules']
    known=set()
    for rec in order:
        rel=rec['source']
        if not re.fullmatch(r'[A-Za-z0-9_/]+\.lean',rel):raise RuntimeError(rel)
        src=root/rel
        if sha(src)!=rec['source_sha256']:raise RuntimeError('modified source '+rel)
        if not set(rec['internal_dependencies'])<=known:raise RuntimeError('out of order '+rel)
        known.add(rec['name'])
    if spec['target_module'] not in known: raise RuntimeError('missing target')
    print('Source hashes and dependency order verified for',len(order),'modules',flush=True)
    if check_only:return
    version=subprocess.check_output(['lean','--version'],text=True).strip()
    if 'version 4.33.1,' not in version:raise RuntimeError('expected Lean 4.33.1, received '+version)
    output.mkdir(exist_ok=True,parents=True)
    paths=[str(Path(x).resolve()) for x in os.environ.get('LEAN_PATH','').split(os.pathsep) if x]
    env=dict(os.environ,LEAN_PATH=os.pathsep.join([str(output)]+paths))
    log=output/'logs'
    log.mkdir(exist_ok=True)
    replay={'lean':version,'compiled':{}}
    for idx,rec in enumerate(order,1):
        src=Path(rec['source'])
        obj=(output/src).with_suffix('.olean')
        obj.parent.mkdir(exist_ok=True,parents=True)
        cmd=['lean',*spec['lean_flags'],'-o',str(obj),str(src)]
        started=time.monotonic()
        r=subprocess.run(cmd,env=env,cwd=root,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        (log/(rec['name']+'.log')).write_bytes(r.stdout)
        if r.returncode or not obj.exists() or b'declaration uses \x60sorry\x60' in r.stdout:
            sys.stderr.write(r.stdout.decode('utf8',errors='replace')[-2400:])
            raise RuntimeError('failed '+rec['name'])
        replay['compiled'][rec['name']]={'source_sha256':sha(root/src),'olean_sha256':sha(obj),'exit':r.returncode}
        print(idx,'/',len(order),rec['name'],round(time.monotonic()-started,1),'s',flush=True)
    audit=output/'CheckCube.lean'
    name=spec['target_declaration']
    audit.write_text('import '+spec['target_module']+'\n#print axioms '+name+'\n',encoding='utf8')
    q=subprocess.run(['lean',*spec['lean_flags'],audit.name],env=env,cwd=output,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    msg=q.stdout.decode('utf8',errors='replace')
    print(msg,flush=True)
    m=re.search(re.escape("'"+name+"'")+r' depends on axioms:\s*\[([^]]*)\]',msg)
    if q.returncode or not m:raise RuntimeError('missing target axiom report')
    ax=[x.strip() for x in m[1].split(',') if x.strip()]
    if not set(ax)<={'propext','Classical.choice','Quot.sound'}:raise RuntimeError(ax)
    replay['axioms']={name:ax}
    (output/'replay.json').write_text(json.dumps(replay,indent=2)+'\n',encoding='utf8')
if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('--output',type=Path,default=Path('build-vendor'))
    parser.add_argument('--check-only',action='store_true')
    a=parser.parse_args();verify(a.output,a.check_only)

