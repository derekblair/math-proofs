# Round 50 support-chasing loop: LP with MUBNEG = (bulk snapshot, chase pickle); for support columns at Mub 0 that have no
# negative bound yet, run neg49 (NEPS=old) into the chase pickle; repeat.  Prints the exact objective (repr of res.fun).
import os,sys,subprocess,re,pickle,shutil
PY='/var/tmp/e934/venv_opt/bin/python'; H=os.path.dirname(os.path.abspath(__file__))
CH=os.environ.get('CH','/var/tmp/e934/r50_negsup.pkl'); SNAP='/var/tmp/e934/r50_bulksnap.pkl'
BULK=os.environ.get('BULK','/var/tmp/e934/r49_negA.pkl')
base=dict(os.environ,TYPEX='1',HSPLIT='1',KILLFILE='/var/tmp/e934/r43_killfile.json',MUBPOS='/var/tmp/e934/r42_mubpos.pkl',
          SPLIT='275989',SP44='1',TAG='loop50',OMP_NUM_THREADS='2',HMUB=os.environ.get('HMUB','/var/tmp/e934/r49_m1p0_482.pkl'))
for it in range(int(os.environ.get('ITERS','30'))):
    shutil.copy(BULK,SNAP)
    fa=pickle.load(open(SNAP,'rb')).get('__fp__'); fb=pickle.load(open(CH,'rb')).get('__fp__') if os.path.exists(CH) else fa
    if fa!=fb: sys.exit('REFUSED: fingerprint mismatch %s (bulk) vs %s (chase)'%(fa,fb))   # round 51
    env=dict(base,MUBNEG=SNAP+','+CH)
    out=subprocess.run(['prlimit','--as=8000000000',PY,os.path.join(H,'..','r41','lp41.py')],env=env,capture_output=True,text=True).stdout
    d=pickle.load(open('/var/tmp/e934/r41_lp_loop50.pkl','rb')); obj=d['obj']; x=d['x']; idx=d['idx']
    A=pickle.load(open(SNAP,'rb')); B=pickle.load(open(CH,'rb')) if os.path.exists(CH) else {}
    sup=[l for l in out.split('\n') if ' Mub ' in l and l.startswith('  ')]
    zero=[]
    for l in sup:
        t=l.split(); pid=int(t[3])
        if float(t[2])==0.0 and pid not in A and pid not in B: zero.append(pid)
    print('it',it,'obj',repr(obj),'support',len(sup),'unprocessed zero-Mub',zero,flush=True)
    for l in sup: print('   ',l.strip()[:110],flush=True)
    if not zero: break
    subprocess.run([PY,os.path.join(H,'neg49.py'),','.join(map(str,sorted(set(zero))))],
                   env=dict(os.environ,NEPS='old',OUT=CH,HI='3200',STEP='50',TL='60',NP='3'),capture_output=True)
