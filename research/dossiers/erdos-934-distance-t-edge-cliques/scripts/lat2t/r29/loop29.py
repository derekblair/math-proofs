# Round 29: column generation on lp28. Solve the LP, then test each support profile not yet tested with gen27.test_z
# (IP, HiGHS) and confirm every kill with CP-SAT (cpsat29.job). Exclude the doubly-confirmed kills and repeat.
# Kills are stored as keys in /var/tmp/e934/r29_cg.pkl.
import pickle,sys,os,subprocess,re
sys.path.insert(0,'../r21'); sys.path.insert(0,'../r27'); sys.path.insert(0,'../r28')
from g6_enum import key
import gen27, cpsat29
P=pickle.load(open('/var/tmp/e934/r21_prof4.pkl','rb'))
KP={key(p):p for p in P}
store='/var/tmp/e934/r29_cg.pkl'
cg=pickle.load(open(store,'rb')) if os.path.exists(store) else {}
cpsat29.L=KP
for it in range(int(sys.argv[1])):
    pickle.dump([(k,'killed') for k,v in cg.items() if v=='killed'],open('/var/tmp/e934/r28_gen28.pkl','wb'))   # lp28 reads this file
    out=subprocess.run(['/var/tmp/e934/venv_opt/bin/python','../r28/lp28.py','--keys'],capture_output=True,text=True,cwd='../r28').stdout
    m=re.search(r"max sum pi Mub = ([-\d.]+)",out); print("it",it,"LP max",m.group(1) if m else out[-500:],flush=True)
    if not m or float(m.group(1))<0: print("STOP",flush=True); break
    keys=[eval(l.split('KEY ',1)[1]) for l in out.splitlines() if l.startswith('KEY ')]
    new=[k for k in keys if k not in cg]
    if not new: print("support all tested; survivors:",[cg[k] for k in keys],flush=True); break
    for k in new:
        st=gen27.test_z(KP[k],lp=False,tl=240)[0]
        if st=='killed':
            st2=cpsat29.job(k)[1]
            cg[k]='killed' if st2=='infeasible' else 'disagree:'+st2
        else: cg[k]=st
        print("   ",cg[k],KP[k]['cp2'],KP[k]['cp3'],KP[k]['e'],KP[k]['n222'],KP[k]['types'],flush=True)
    pickle.dump(cg,open(store,'wb'))
