# Round 21 (my own code, written from my own derivation; it shares no code with neon28's verify_r10.py):
# exhaustive profile enumeration for a root v of a 6-regular H = G with girth >= 6 that is a 4-clique in L(H)^4
# (Delta = 6, t = 4), with |E| = 1311 - delta, delta = 3k, n = 437 - k.
#
# Derivation (see notes/G6_ROUND21.md):
#  N_3 data: c_p2, c_p3 (N_3 vertices with 2 or 3 parents), e lateral edges, lam2 = sum of lat over p=2 vertices.
#    L3 = 9/2 c_p2 + 45/4 c_p3 + 2e + 9/8 lam2 <= delta.
#  N_4 vertex x has type (k, m, w, mode): k = #branches at distance 3, m = #N_3-neighbours, w = #geodesics from v.
#    mode 0: w = m. mode 1: one parent of x has p = 2 (w = m+1). mode 2: x is adjacent to both p=2 vertices
#    (w = m+2). mode 3: a parent has p = 3 (w = m+2). Every f_x(i) <= fmax (2 if delta <= 9, else 3), so
#    k <= w <= k*fmax. X_ov = sum (w - k) <= 6*Cmax.
#  Mode counts: (c_p2, c_p3) = (0,0): none. (1,0): exactly 4 - lam2 vertices of mode 1. (2,0) [lam2 = 0]: 8 of mode 1,
#    or 6 of mode 1 and 1 of mode 2. (0,1): exactly 3 of mode 3.
#  Counts: |N_4| = 250 - k + C3 and sum m = 750 - 6 C3 - 2e, with C3 = c_p2 + 2 c_p3.
#  Edges inside N_4: q(x) = 6 - m(x). An edge xx' needs S(x) u S(x') = [6], hence k + k' >= 6. It costs
#    y_k + y_k' - 1 >= 0. The identity is: sum over x of c(k,m,w) + sum over edges of cost = delta - L3, with
#    c(k,m,w) = w/2 + (5/8)(w - m) - y_k (6 - m).
from fractions import Fraction as F
import itertools
Y=[F(0),F(1,10),F(1,4),F(1,2),F(3,4),F(9,10),F(1)]
def cost(k,m,w): return F(w,2)+F(5,8)*(w-m)-Y[k]*(6-m)
FREE={(1,1,1),(2,2,2),(3,3,3)}
EPAIRS=[(a,b) for a in range(1,7) for b in range(a,7) if a+b>=6]
def n3configs(delta):
    for cp3 in (0,1):
        for cp2 in range(0,3):
            if cp2 and cp3: continue
            for e in range(0,delta//2+1):
                for lam2 in range(0,2*e+1):
                    if cp2==0 and lam2: continue
                    if cp2==1 and lam2>e: continue
                    if cp3 and e: continue
                    L3=F(9,2)*cp2+F(45,4)*cp3+2*e+F(9,8)*lam2
                    if L3<=delta and (cp2<=1 or lam2<=2*e): yield cp2,cp3,e,lam2,L3
def modecounts(cp2,cp3,lam2):
    if cp3: return [{3:3}]
    if cp2==0: return [{}]
    if cp2==1: return [{1:4-lam2}]
    assert lam2==0
    return [{1:8},{1:6,2:1}]
def types(mode,fmax,maxX):
    out=[]
    for k in range(1,7):
        for m in range(1,7):
            w=m+{0:0,1:1,2:2,3:2}[mode]
            if mode in (1,2) and k<2: continue
            if mode==3 and k<3: continue
            if not (k<=w<=k*fmax) or w-k>maxX: continue
            if mode==0 and (k,m,w) in FREE: continue
            out.append((k,m,w,mode))
    return out
def edge_solutions(Q,budget):
    """All e_ab (a+b >= 6) with sum_b e_ab (2*e_aa) = Q_a exactly and total cost == budget (e33 is free)."""
    order=sorted(EPAIRS,key=lambda p:-(Y[p[0]]+Y[p[1]]-1))
    res=[]
    def rec(i,Qr,b,cur):
        if i==len(order):
            if b==0 and all(x==0 for x in Qr[1:]): res.append(dict(cur))
            return
        a,c=order[i]; cst=Y[a]+Y[c]-1
        if cst==0:
            # The remaining pairs are the zero-cost ones (1,5), (2,4), (3,3). They are forced: e15 = Q1, e24 = Q2,
            # 2 e33 = Q3, and then Q4 = Q5 = Q6 = 0 must remain.
            if b!=0: return
            rest=order[i:]; assert all(Y[p]+Y[q]==1 for p,q in rest)
            Qr2=list(Qr); cur2=dict(cur)
            x15=Qr2[1]; x24=Qr2[2]
            if Qr2[3]%2: return
            Qr2[5]-=x15; Qr2[4]-=x24
            if Qr2[4]!=0 or Qr2[5]!=0 or Qr2[6]!=0: return
            cur2[(1,5)]=x15; cur2[(2,4)]=x24; cur2[(3,3)]=Qr2[3]//2
            res.append(cur2); return
        mult=2 if a==c else 1
        hi=Qr[a]//2 if a==c else min(Qr[a],Qr[c])
        if cst>0: hi=min(hi,int(b/cst))
        for x in range(hi,-1,-1):
            Qr2=list(Qr); Qr2[a]-=mult*x if a==c else x
            if a!=c: Qr2[c]-=x
            cur[(a,c)]=x
            rec(i+1,Qr2,b-cst*x,cur)
        del cur[(a,c)]
    # Prune: once only zero-cost pairs remain, the residuals must be matchable; the exact check is at the leaf.
    rec(0,list(Q),budget,{})
    return res
def profiles(kp):
    delta=3*kp; fmax=2 if delta<=9 else 3; Cmax=1 if delta<=6 else 2; maxX=6*Cmax
    out=[]
    for cp2,cp3,e,lam2,L3 in n3configs(delta):
        C3=cp2+2*cp3; R=delta-L3
        for mc in modecounts(cp2,cp3,lam2):
            # Choose the multiset of mode-1/2/3 vertices with the exact counts, then the mode-0 non-free ones within budget.
            fixed=[]
            for md,cnt in sorted(mc.items()):
                fixed.append((types(md,fmax,maxX),cnt))
            t0=[t for t in types(0,fmax,maxX)]
            def multisets(tl,cnt,start=0):
                if cnt==0: yield (); return
                for i in range(start,len(tl)):
                    for r in multisets(tl,cnt-1,i): yield (tl[i],)+r
            def choose_fixed(j,acc):
                if j==len(fixed): yield acc; return
                tl,cnt=fixed[j]
                for ms in multisets(tl,cnt): yield from choose_fixed(j+1,acc+ms)
            for fx in choose_fixed(0,()):
                b0=R-sum(cost(t[0],t[1],t[2]) for t in fx); x0=maxX-sum(t[2]-t[0] for t in fx)
                if b0<0 or x0<0: continue
                def free0(i,b,x,acc):
                    if i==len(t0): yield acc,b; return
                    t=t0[i]; c=cost(t[0],t[1],t[2]); xo=t[2]-t[0]; n=0
                    while n*c<=b and n*xo<=x:
                        yield from free0(i+1,b-n*c,x-n*xo,acc+((t,n),) if n else acc)
                        n+=1
                        if c==0 and xo==0: raise RuntimeError("zero-cost nonfree type")
                for nf0,b1 in free0(0,b0,x0,()):
                    from collections import Counter
                    cnt=Counter()
                    for t in fx: cnt[t]+=1
                    for t,n in nf0: cnt[t]+=n
                    nf=sum(cnt.values()); sm3=sum((t[1]-3)*n for t,n in cnt.items())
                    # Free types: n111 (m=1), n222 (m=2), n333 (m=3).  -2 n111 - n222 + sm3 = 3kp - 9C3 - 2e.
                    r=sm3-3*kp+9*C3+2*e
                    if r<0: continue
                    Qb=[0]*7
                    for t,n in cnt.items(): Qb[t[0]]+=(6-t[1])*n
                    for n111 in range(0,r//2+1):
                        n222=r-2*n111; n333=250-kp+C3-nf-n111-n222
                        if n333<0: continue
                        Q=list(Qb); Q[1]+=5*n111; Q[2]+=4*n222; Q[3]+=3*n333
                        if Q[1]>Q[5]+Q[6]: continue
                        for es in edge_solutions(Q,b1):
                            out.append(dict(k=kp,cp2=cp2,cp3=cp3,e=e,lam2=lam2,n111=n111,n222=n222,n333=n333,
                                            types=tuple(sorted(cnt.items())),E=es))
    return out
def key(p):
    E=p['E']; ed=tuple(E.get(pq,0) for pq in [(1,5),(1,6),(2,4),(2,5),(2,6),(3,4),(3,5),(3,6),(4,4),(4,5),(4,6),(5,5),(5,6),(6,6)])
    return (p['cp2'],p['cp3'],p['e'],p['lam2'],p['n111'],p['n222'],p['n333'],tuple((t,n) for t,n in p['types']),ed)
if __name__=="__main__":
    import sys,time
    for kp in map(int,sys.argv[1:] or ['2','3']):
        t=time.time(); P=profiles(kp); print("k",kp,"profiles",len(P),"distinct",len(set(map(key,P))),"%.1fs"%(time.time()-t)); sys.stdout.flush()
