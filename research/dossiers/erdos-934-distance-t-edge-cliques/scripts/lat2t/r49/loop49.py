# Round 49 loop: pair LP -> for every support column whose Mub is 0 (stage2-killed default) compute a negative Mub with
# neg49.py -> repeat.  Env passed through: NEPS (old|new), HMUB, OUT (neg pickle).
import os,sys,subprocess,re,pickle
PY='/var/tmp/e934/venv_opt/bin/python'; H=os.path.dirname(os.path.abspath(__file__))
OUT=os.environ['OUT']; TAG=os.environ.get('TAG','loop49')
base=dict(os.environ,TYPEX='1',HSPLIT='1',KILLFILE='/var/tmp/e934/r43_killfile.json',MUBPOS='/var/tmp/e934/r42_mubpos.pkl',
          SPLIT='275989',SP44='1',TAG=TAG,OMP_NUM_THREADS='4')
for it in range(int(os.environ.get('ITERS','40'))):
    env=dict(base)
    if os.path.exists(OUT): env['MUBNEG']=OUT
    out=subprocess.run(['prlimit','--as=8000000000',PY,os.path.join(H,'..','r41','lp41.py')],env=env,capture_output=True,text=True).stdout
    obj=float(re.search(r"max sum pi Mub = ([-0-9.]+)",out).group(1))
    sup=[l for l in out.split('\n') if ' Mub ' in l and l.startswith('  ')]
    D=pickle.load(open(OUT,'rb')) if os.path.exists(OUT) else {}
    zero=[]
    for l in sup:
        t=l.split(); mub=float(t[2]); pid=int(t[3])
        if mub==0.0 and pid not in D: zero.append(pid)
    print('it',it,'obj %.4f'%obj,'support',len(sup),'new zero-Mub',zero,flush=True)
    if obj<=0: print('BOUND <= 0: STOP AND REPORT'); print(out[-3000:]); break
    if not zero: print(out[-2500:]); break
    subprocess.run([PY,os.path.join(H,'neg49.py'),','.join(map(str,sorted(set(zero))))],env=dict(os.environ,NP='6'),capture_output=True)
