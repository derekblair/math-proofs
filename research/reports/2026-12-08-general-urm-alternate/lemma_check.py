# Independent check (Quagmire) of _360 Lemma 2 (exterior-first introduce normalization) and join fork monotonicity.
import random, sys
def anc_path(par, x):
    out=[]; 
    while par.get(x) is not None: x=par[x]; out.append(x)
    return out
def restrict(par, bit, K):
    K=set(K); P={}; Bt={}
    for k in K:
        prev=k; y=par.get(k)
        while y is not None and y not in K: prev=y; y=par.get(y)
        P[k]=y
        if y is not None:
            # first edge out of y toward k is edge (y, prev)
            Bt[k]=bit[prev]
    return P,Bt
def children(P):
    ch={k:[] for k in P}
    for k,p in P.items():
        if p is not None: ch[p].append(k)
    return ch
def compress_set(P, marks):
    clo=set()
    for m in marks:
        x=m
        while x is not None and x not in clo: clo.add(x); x=P[x]
    ch=children(P)
    ret=set(marks)|{x for x in clo if sum(1 for c in ch[x] if c in clo)>=2}
    return ret, clo
def R(par,bit,x,y):
    prev=y; z=par.get(y)
    while z is not None and z!=x: prev=z; z=par.get(z)
    return bit[prev] if z==x else None
def rebuild(FX, H, order):
    # FX: dict name->(P,Bt,ret,clo) ; H:(P,Bt)
    HP,HB=H; NP=dict(HP); NB=dict(HB)
    for X,(P,Bt,ret,clo) in FX.items():
        for y in P:
            if y not in clo:   # off-closure: keep FX parent/bit
                NP[y]=P[y]
                if P[y] is not None: NB[y]=Bt[y]
    for q in HP:
        chain=[]
        for X in order:
            if X not in FX: continue
            P,Bt,ret,clo=FX[X]
            if q not in ret: continue
            c=[]; y=P[q]
            while y is not None and y not in ret: c.append(y); y=P[y]
            chain+= [(X,n) for n in reversed(c)]  # top..bottom
        if not chain: continue
        seq=[n for _,n in chain]+[q]
        top=seq[0]; NP[top]=HP[q]
        if HP[q] is not None: NB[top]=HB[q]
        else: NB.pop(top,None)
        for (X,n),nxt in zip(chain,seq[1:]):
            P,Bt,_,_=FX[X]
            NP[nxt]=n; NB[nxt]=R(P,Bt,n,q)
    return NP,NB
def eqF(F1,F2):
    return F1[0]==F2[0] and all(F1[1].get(k)==F2[1].get(k) for k in F1[0])
def trial(rng, n, order):
    par={0:None}; bit={}
    for i in range(1,n):
        par[i]=rng.choice([None]+list(range(i))) if rng.random()<0.15 else rng.randrange(i)
        if par[i] is not None: bit[i]=rng.randrange(2)
    lab={i:rng.choice('ABC') for i in range(n)}
    A=[i for i in range(n) if lab[i]=='A']; B=[i for i in range(n) if lab[i]=='B']; C=[i for i in range(n) if lab[i]=='C']
    if not C: return None
    FA=restrict(par,bit,A+B); FC=restrict(par,bit,C+B)
    rA,cA=compress_set(FA[0],B); rC,cC=compress_set(FC[0],B)
    H=restrict(par,bit,rA|rC)
    NP,NB=rebuild({'A':(*FA,rA,cA),'C':(*FC,rC,cC)},H,order)
    # validity: acyclic
    for x in NP:
        seen=set(); y=x
        while y is not None:
            if y in seen: return 'cycle'
            seen.add(y); y=NP.get(y)
    if not eqF(restrict(NP,NB,A+B),FA) or not eqF(restrict(NP,NB,C+B),FC): return 'relation'
    v=rng.choice(C)
    G=restrict(NP,NB,A+B+[v]); rv,_=compress_set(G[0],B+[v])
    if (rv & set(A)) - rA: return 'hidden_fork'
    # DP insertion form: restriction to rA∪B∪{v} minus v == compressed FA
    G2=restrict(NP,NB,list(rA|set(B))+[v])
    cmpA=restrict(*FA, rA)
    if not eqF(restrict(*G2, rA), cmpA): return 'insert_form'
    p=G2[0][v]; kids=[k for k,pp in G2[0].items() if pp==v]
    if p is not None and kids and len({cmpA[1][k] for k in kids})>1: return 'bit_rule'
    if p is not None and kids and cmpA[1][kids[0]]!=G2[1][v]: return 'bit_rule2'
    # compress commutes
    r2,_=compress_set(G2[0],B+[v])
    if r2!=rv or not eqF(restrict(*G,rv),restrict(*G2,rv)): return 'compress'
    return 'ok'
def jtrial(rng,n):
    par={0:None}; bit={}
    for i in range(1,n):
        par[i]=rng.choice([None]+list(range(i))) if rng.random()<0.15 else rng.randrange(i)
        if par[i] is not None: bit[i]=rng.randrange(2)
    lab={i:rng.choice(['A1','A2','B','E']) for i in range(n)}
    S=lambda t:[i for i in range(n) if lab[i]==t]
    A1,A2,B=S('A1'),S('A2'),S('B')
    F1=restrict(par,bit,A1+B); F2=restrict(par,bit,A2+B); r1,_=compress_set(F1[0],B); r2,_=compress_set(F2[0],B)
    FU=restrict(par,bit,A1+A2+B); rU,_=compress_set(FU[0],B)
    if not rU <= (r1|r2): return 'newfork'
    H=restrict(par,bit,r1|r2); rH,_=compress_set(H[0],B)
    if rH!=rU or not eqF(restrict(*FU,rU),restrict(*H,rU)): return 'compress'
    return 'ok'
from collections import Counter
rng=random.Random(int(sys.argv[1]) if len(sys.argv)>1 else 1)
N=int(sys.argv[2]) if len(sys.argv)>2 else 50000
for order in (['C','A'],['A','C']):
    c=Counter(trial(rng,rng.randint(2,22),order) for _ in range(N)); print('introduce order',order,dict(c))
print('join',dict(Counter(jtrial(rng,rng.randint(2,22)) for _ in range(N))))
