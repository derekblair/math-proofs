# Round 43 loop: compact (c6,e) pair LP (sharpened Mub, per-root kills excluded) -> per-root IP with R9/R10 (vmodel37 R43=1)
# on every support profile not yet tested -> repeat until no support profile dies. Kills here are IP-infeasibility at the
# tested node cap (CUTS=0); each one used in a claimed bound gets a verify37 certificate separately (r43/cert43.py).
import os, sys, json, pickle, subprocess, re
os.environ.setdefault('R43','2'); os.environ.setdefault('CUTS','0')
H=os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0,H)
import t43, prove37
from vmodel37 import anchor_reps
KF='/var/tmp/e934/r43_killfile.json'
KD=json.load(open(KF)) if os.path.exists(KF) else {}
PY='/var/tmp/e934/venv_opt/bin/python'
for it in range(int(os.environ.get('ITERS','30'))):
    env=dict(os.environ,OMP_NUM_THREADS='1',LABELS='c6,e',MUBPOS='/var/tmp/e934/r42_mubpos.pkl',KILLFILE=KF,TAG='loop43')
    out=subprocess.run(['prlimit','--as=8000000000',PY,os.path.join(H,'..','r41','lp41.py')],env=env,capture_output=True,text=True).stdout
    obj=re.search(r"max sum pi Mub = ([-0-9.]+)",out)
    d=pickle.load(open('/var/tmp/e934/r41_lp_loop43.pkl','rb')); x=d['x']; idx=d['idx']
    sup=[int(idx[j]) for j in range(len(x)) if x[j]>1e-9]
    new=[i for i in sup if str(i) not in KD]
    print('it',it,'obj',obj.group(1) if obj else None,'support',len(sup),'untested',len(new),flush=True)
    nk=0
    for i in new:
        p=t43.prof(i); reps,_=anchor_reps(p['cp2']); v='killed'
        for rep in reps:
            tr,inf=prove37.prove(p,rep,int(os.environ.get('CAP','3000')))
            if tr is None: v='alive:'+str(inf[0]); break
        KD[str(i)]=v; nk+=v=='killed'
        print('   ',i,(p['cp2'],p['cp3'],p['e']),v,flush=True)
    json.dump(KD,open(KF+'.tmp','w')); os.replace(KF+'.tmp',KF)
    if nk==0: break
print('killed total',sum(1 for v in KD.values() if v=='killed'))
