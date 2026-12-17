# Round 31 item 2: local demand at y adjacent to a (2,3,3) vertex x0, Theorem-2 family extended by (2,3,3).
# Setting: cp=e=0 root; types in N4 are (2,2,2),(3,3,3),(4,4,4) clean, (3,4,4),(2,3,3) with one doubled branch.
# Facts used (all proved): (star') F_i(y)+D_i(x) >= m_x-1 for x in N(y)∩N4, i notin S(x) (beta=0 at cp=0);
# F_i(y)=sum_{x in N(y)∩N4} f_x(i); |N(y)∩N4|=5; sum_i D_i(x) <= #non-clean N4-nbrs of x <= 6-m_x;
# a (2,3,3) vertex has only (4,4,4) N4-neighbours (clique rule, |complement|=4), so D(x)=0 for it.
# Enumerates every multiset A of 4 vertex-classes containing branch j; returns min total demand on A.
import itertools,sys
B=range(6)
def classes(j):
    out=[]
    for k in (2,3,4):
        for S in itertools.combinations(B,k):
            if j in S: out.append(('c%d'%k,S,{i:1 for i in S},k,6-k))   # clean (k,k,k): m=k, cap 6-k
    for S in itertools.combinations(B,3):
        if j in S:
            for b in S: out.append(('344',S,{i:(2 if i==b else 1) for i in S},4,2))
    for S in itertools.combinations(B,2):
        if j in S:
            for b in S: out.append(('233',S,{i:(2 if i==b else 1) for i in S},3,0))
    return out
def demand(xs,j):
    F=[sum(x[2].get(i,0) for x in xs) for i in B]
    tot=0; per=[]
    for x in xs:
        d=sum(max(0,x[3]-1-F[i]) for i in B if i not in x[1])
        if d>x[4]: return None,None
        per.append(d)
    return per,F
def run(x0,j,allowed):
    cl=[c for c in classes(j) if c[0] in allowed]
    best=None; arg=[]
    for A in itertools.combinations_with_replacement(range(len(cl)),4):
        xs=[x0]+[cl[t] for t in A]
        per,F=demand(xs,j)
        if per is None: continue
        d=sum(per[1:])
        if best is None or d<best: best=d; arg=[(xs,per,F)]
        elif d==best and len(arg)<5: arg.append((xs,per,F))
    return best,arg
if __name__=='__main__':
    allowed=set(sys.argv[1].split(',')) if len(sys.argv)>1 else {'c2','c3','c4','344','233'}
    x0=('233',(0,1),{0:2,1:1},3,0)
    for j in (0,1):
        best,arg=run(x0,j,allowed)
        print('y in branch',j,'(f_x0=%d)'%x0[2][j],'min demand on A:',best)
        for xs,per,F in arg[:3]: print('   ',[(x[0],x[1],[x[2][i] for i in x[1]]) for x in xs[1:]],per,F)
