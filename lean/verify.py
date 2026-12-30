"""Verify the full project. Run from a Mathlib 4.33.1 Lean environment.
By default all 42 external modules and all local modules are rebuilt.
The optional --audited-vendor directory must match the published binaries'
SHA-256 metadata for the original Windows run. No binaries are shipped.
"""
from pathlib import Path
import argparse,hashlib,json,os,re,subprocess,sys,tempfile,time,shutil
from concurrent.futures import ThreadPoolExecutor,wait,FIRST_COMPLETED

root=Path(__file__).resolve().parent
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
axioms={'propext','Quot.sound','Classical.choice'}
def cmd(a):return subprocess.check_output(a,cwd=root,text=True).strip()
def check():
    ap=argparse.ArgumentParser()
    ap.add_argument('--audited-vendor',type=Path)
    ap.add_argument('--jobs',type=int,default=1,choices=range(1,5))
    opt=ap.parse_args()
    version=cmd(['lean','--version'])
    if 'version 4.33.1,' not in version:raise RuntimeError(version)
    vend=root/'vendor'
    m=json.loads((vend/'manifest.json').read_text(encoding='utf8'))
    audit=json.loads((vend/'audit.json').read_text(encoding='utf8'))
    if audit['manifest_sha256']!=sha(vend/'manifest.json'):raise RuntimeError('vendor manifest digest mismatch')
    src={p.stem:p for p in root.glob('*.lean')}
    deps={n:set() for n in src}
    for n,p in src.items():
        t=p.read_text(encoding='utf8')
        if re.search(r'\b(?:sorry|sorryAx|admit|native_decide|unsafe|implemented_by|run_tac|run_cmd)\b|^\s*axiom\s',t,flags=re.M):raise RuntimeError('unexpected source token in '+n)
        for dep in re.findall(r'^import\s+(\S+)',t,re.M):
            if dep in src:deps[n].add(dep)
            elif dep.split('.')[0] not in ('Mathlib','OptimalConvergenceRates','BGHPort'):raise RuntimeError('unknown import '+dep)
    envpath=[str(Path(p).resolve()) for p in os.environ.get('LEAN_PATH','').split(os.pathsep) if p and Path(p).resolve()!=root]
    report={'toolchain':version,'mathlib_manifest_pin':m['mathlib_revision'],'vendor_manifest':audit['manifest_sha256'],'vendor_count':len(m['modules']),'vendor_mode':'audited incremental build' if opt.audited_vendor else 'full replay','modules':{},'axioms':{}}
    with tempfile.TemporaryDirectory(dir=root,prefix='replay-') as tmp:
        w=Path(tmp); v=opt.audited_vendor.resolve() if opt.audited_vendor else w/'external'
        args=[sys.executable,'-B',str(vend/'verify_external.py'),'--output',str(v)]
        if opt.audited_vendor:args+=['--check-only']
        subprocess.run(args,check=True,cwd=root,env=dict(os.environ,TEMP=tmp,TMP=tmp,TMPDIR=tmp))
        if opt.audited_vendor:
            for d in m['modules']:
                obj=(v/d['source']).with_suffix('.olean')
                if sha(obj)!=audit['modules'][d['name']]['olean_sha256']:raise RuntimeError(d['name'])
        env=dict(os.environ,LEAN_PATH=os.pathsep.join([tmp,str(v),*envpath]),TEMP=tmp,TMP=tmp,TMPDIR=tmp)
        for p in src.values():shutil.copyfile(p,w/p.name)
        def one(n):
            a=['lean','-j1','-DElab.async=false','-DautoImplicit=false','-o',n+'.olean',n+'.lean']
            start=time.monotonic()
            r=subprocess.run(a,cwd=w,env=env,capture_output=True,timeout=1000)
            msg=(r.stdout+r.stderr).decode('utf8',errors='replace').replace(tmp,'<build>')
            if r.returncode or 'error:' in msg or 'sorryAx' in msg or 'declaration uses ' in msg or not (w/(n+'.olean')).is_file():
                raise RuntimeError(n+' '+str(r.returncode)+'\n'+msg[:2000])
            if sha(src[n])!=sha(w/src[n].name):raise RuntimeError('source changed during replay')
            return a,msg,round(time.monotonic()-start,2)
        logs=[]
        todo=set(src);done=set();running={}
        with ThreadPoolExecutor(max_workers=opt.jobs) as pool:
            while todo or running:
                for n in sorted(todo):
                    if len(running)>=opt.jobs:break
                    if deps[n]<=done:running[pool.submit(one,n)]=n;todo.remove(n)
                if not running:raise RuntimeError('cycle '+str(todo))
                for job in wait(running,return_when=FIRST_COMPLETED)[0]:
                    n=running.pop(job)
                    a,msg,dt=job.result()
                    record=dict(command=a,seconds=dt,exit=0,sha256=sha(src[n]))
                    report['modules'][n]=record
                    logs.append('$ '+' '.join(a)+'\n'+msg+'\nexit=0\n')
                    for name,raw in re.findall(r"'([^']+)' depends on axioms:\s*\[([^]]*)\]",msg):
                        ax=[s.strip() for s in raw.split(',') if s.strip()]
                        if not set(ax)<=axioms:raise RuntimeError(name+str(ax))
                        report['axioms'][name]=ax
                    done.add(n)
                    print(n,dt,len(done),'/',len(src),flush=True)
        required=['P13.problem13','HD.cornerDichotomy','HD.cubeRate','HD.generalObstruction',
            'HD.idealTransfer','HD.idealTransferRate','HD.higherOrder','HD.relaxationWindow',
            'HD.hornRate','HD.hornCubic','HD.horn_no_certificate','HD.grouped_iff',
            'HD.bounded_iff_ball',m['target_declaration']]
        if 'HDApplications' in src:required+=['HD.simplexPolynomial','HD.productDichotomy']
        for n in required:
            if n not in report['axioms']:raise RuntimeError('missing axiom check '+n)
        (root/'verification.log').write_bytes(('\n'.join(logs)).encode())
        (root/'verification.json').write_bytes((json.dumps(report,indent=2,ensure_ascii=False)+'\n').encode())
        print('PASS',len(done),'local modules',len(report['axioms']),'axiom reports',flush=True)
if __name__=='__main__':check()
