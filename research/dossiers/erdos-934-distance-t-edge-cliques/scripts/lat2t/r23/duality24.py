import sys; sys.path.insert(0,'../r21')
# Type duality (round 24). For d(v,x) = 4 in a girth-6 graph: k_v(x) = m_x(v), m_v(x) = k_x(v), w_v(x) = w_x(v).
# (w counts the 4-paths v..x, all of them geodesics. k counts the neighbours of v at distance 3 from x. m counts the
#  neighbours of x at distance 3 from v.)
# So, summed over all roots, n_(k,m,w) = n_(m,k,w). If no profile in the complete list contains (m,k,w), then no root
# has any (k,m,w) vertex. Profiles containing it are impossible at every root. Iterate to a fixpoint.
import pickle,sys
from collections import Counter
P=pickle.load(open('/var/tmp/e934/r21_prof4.pkl','rb'))
def tc(p):
    c=Counter()
    if p['n111']: c[(1,1,1)]+=p['n111']
    if p['n222']: c[(2,2,2)]+=p['n222']
    if p['n333']: c[(3,3,3)]+=p['n333']
    for t,n in p['types']: c[t[:3]]+=n
    return c
alive=list(range(len(P))); TC=[tc(p) for p in P]; it=0
while True:
    present=set()
    for i in alive: present|=set(TC[i])
    bad={t for t in present if (t[1],t[0],t[2]) not in present}
    new=[i for i in alive if not (set(TC[i])&bad)]
    it+=1; print("iter",it,"alive",len(alive),"forbidden types",sorted(bad),flush=True)
    if len(new)==len(alive): break
    alive=new
pickle.dump(alive,open('/var/tmp/e934/r24_dual_alive.pkl','wb'))
from g6_enum import key
AK=set(key(P[i]) for i in alive)
pickle.dump(AK,open('/var/tmp/e934/r24_dual_alivekeys.pkl','wb'))
print("final alive",len(alive))
