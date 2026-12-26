# Round 28: merge every verdict on the 508 duality-alive stage2e survivors/timeouts into one residual list.
# Kill kinds:
#   FARKAS  per-root, exact rational Farkas certificates (r26 core_farkas: P1, P2)
#   HAND    per-root, (★) corollary (r27 27.2)
#   LPKILL  per-root, LP-infeasible for every V2 placement (r26 gen_run, LP mode; certificates exist in principle, not exported)
#   IP      per-root, HiGHS MILP-infeasible (r27 zrun test_z; r28 gen28); single encoding unless noted
#   MARGIN  stage2f margin kill (summed inequality; valid for closure, not per-root)
import pickle,sys,os,random,json
sys.path.insert(0,'../r21')
from collections import Counter
from g6_enum import key
sys.path.insert(0,'../r29'); import thm29
P=pickle.load(open('/var/tmp/e934/r21_prof4.pkl','rb')); keep=pickle.load(open('/var/tmp/e934/r24_s2e_alive_keys.pkl','rb'))
M1=pickle.load(open('/var/tmp/e934/r27_M1.pkl','rb'))
surv1=[i for i in range(len(P)) if M1[i]>=0]; random.Random(2).shuffle(surv1)
L={key(p):p for p in P if key(p) in keep}
V={k:[] for k in L}
def starkill(p):
    n=p['n222']
    return p['cp2']==p['cp3']==p['e']==0 and p['n111']==0 and all(t==(4,4,4,0) for t,c in p['types']) and n>0 and not (n>=15 and n%5==0)
def isP12(p):
    E=p['E']; return p['cp2']==p['cp3']==p['e']==0 and ((p['n222'],p['n333'],E.get((3,3)),E.get((3,4)),E.get((2,4)))in[(6,222,327,12,24),(7,220,325,10,28)]) and all(t[:3]==(4,4,4) for t,n in p['types'])
for k,p in L.items():
    if isP12(p): V[k].append('FARKAS')
    if starkill(p): V[k].append('HAND')
    if thm29.thm1(p): V[k].append('HAND-T1')
    if thm29.thm2(p): V[k].append('HAND-T2')
src=[('/var/tmp/e934/r26_gen.pkl','LPKILL'),('/var/tmp/e934/r27_zrun.pkl','IP'),('/var/tmp/e934/r27_zrunB.pkl','IP'),('/var/tmp/e934/r28_gen28.pkl','IP28')]
for f,tag in src:
    if os.path.exists(f):
        for k,st in pickle.load(open(f,'rb')):
            if st=='killed' and k in V: V[k].append(tag)
    else: print("missing",f)
if os.path.exists('/var/tmp/e934/r24_s2f15.pkl'):
    s3=pickle.load(open('/var/tmp/e934/r24_s2f15.pkl','rb')); s3=s3[1] if isinstance(s3,tuple) else s3
    for j,st in s3:
        k=key(P[surv1[j]])
        if st=='killed' and k in V: V[k].append('MARGIN')
else: print("missing stage2f pickle")
res=[k for k in V if not V[k]]
print("profiles",len(V),"killed",len(V)-len(res),"residual",len(res))
print("by first kill kind:",Counter(V[k][0] if V[k] else 'ALIVE' for k in V))
print("per-root kills:",sum(1 for k in V if set(V[k])&{'FARKAS','HAND','LPKILL','IP','IP28'}))
out=[dict(cp=(L[k]['cp2'],L[k]['cp3'],L[k]['e'],L[k]['lam2']),n111=L[k]['n111'],n222=L[k]['n222'],n333=L[k]['n333'],types=[[list(t),c] for t,c in L[k]['types']],E={str(a):b for a,b in L[k]['E'].items() if b},verdicts=V[k]) for k in V]
json.dump(out,open('residual28.json','w'),indent=0)
pickle.dump(V,open('/var/tmp/e934/r28_verdicts.pkl','wb'))
print("residual by cp:",Counter((L[k]['cp2'],L[k]['cp3'],L[k]['e']) for k in res))
