# Classify the profiles that survive stage2f (or time out) at beta=15.
import pickle,sys,random
from collections import Counter
sys.path.insert(0,'../r21'); sys.path.insert(0,'../r22')
from stage1_beta import run_beta
from balance23 import bal_params
P=pickle.load(open('/var/tmp/e934/r21_prof4.pkl','rb'))
K6,N,S=run_beta(4,40,240,15,P); random.Random(2).shuffle(S)
out=pickle.load(open(sys.argv[1],'rb'))
if isinstance(out,tuple): out=out[1]
left=[i for i,st in out if st in ('surv','timeout')]; ST=dict(out)
def cls(p):
    nf=[(t,n) for t,n in p['types']]
    xov=sum(n*(t[2]-t[0]) for t,n in nf)
    n2=p['n222']+sum(n for t,n in nf if t[0]==2); n4=sum(n for t,n in nf if t[0]==4)
    kinds=tuple(sorted({t[:3] for t,n in nf}))
    return (p['cp2'],p['cp3'],p['e'],p['lam2']),xov,n2,n4,kinds
C=Counter(); Cc=Counter(); Cx=Counter(); Cs=Counter()
for i in left:
    p,x,lhs=S[i]; c=cls(p); C[c[0]]+=1; Cx[c[1]]+=1; Cs[ST[i]]+=1
    for k in c[4]: Cc[k]+=1
print("left",len(left),dict(Cs))
print("by (cp2,cp3,e,lam2):",dict(C.most_common()))
print("by Xov:",dict(sorted(Cx.items())))
print("type kinds present:",dict(Cc.most_common(20)))
n2s=Counter(cls(S[i][0])[2] for i in left); n4s=Counter(cls(S[i][0])[3] for i in left)
print("n2:",dict(sorted(n2s.items())),"n4:",dict(sorted(n4s.items())))
for i in sorted(left,key=lambda i:-float(S[i][2]))[:8]:
    p,x,lhs=S[i]; print(" lhs %.1f"%float(lhs),ST[i],cls(p)[:4],p['types'],{k:v for k,v in p['E'].items() if v and k!=(3,3)})
