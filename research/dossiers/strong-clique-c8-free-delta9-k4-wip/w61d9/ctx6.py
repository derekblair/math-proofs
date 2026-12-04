# NU=6 port (ctx6.py, sed of ctx3.py, generated from ctx.py; mirrors K4D9U3/K4D9C3.Check) of the Python mirror of K4D9P.Check (Δ=9 port of K4D10C.Check43b) (mkCtx, r1, bmask, adm, wcheck, recL, orderQ) for certificate generation
# (native, Neon review pending). Lean re-checks everything: the Ctx literal is proved equal to mkCtx by the kernel.
import itertools
def mem(S,i): return (S>>i)&1==1
NU=6
def popc(S,n=NU): return sum(1 for i in range(n) if mem(S,i))
def adjQ(cq,a,b): return any((e[0]==a and e[1]==b) or (e[0]==b and e[1]==a) for e in cq)
def pjRaw(q,cq,a,b,j):
    if j==0: return False
    if j==1: return a==b
    if a==b: return False
    def ex(cur,vis,ln):
        if ln==0: return cur==b
        return any(adjQ(cq,cur,w) and not mem(vis,w) and (w!=b or ln==1) and ex(w,vis|(1<<w),ln-1) for w in range(q))
    return ex(a,1<<a,j-1)
def isF(F,x,y): return any((e[0]==x and e[1]==y) or (e[0]==y and e[1]==x) for e in F)
def dF(F,x): return sum(1 for e in F if e[0]==x or e[1]==x)
def capU(F,x): return 9-(NU-1-dF(F,x))
def nsub(a,b): return a-b if a>b else 0
def cSL(F,m,x,y): return nsub(min(m[x],m[y]),2) if isF(F,x,y) else 0
def rB(F,m,x,y):
    best=cSL(F,m,x,y)
    for v in range(NU):
        if v!=x and v!=y and isF(F,x,v) and isF(F,y,v): best=max(best,nsub(cSL(F,m,x,v)+cSL(F,m,y,v),capU(F,v)))
    return best
def slack1(rs):
    acc=100
    for i,r in enumerate(rs):
        if r<i+1: return 0
        acc=min(acc,r-(i+1)+1)
    return acc
def upTab(F,m):
    t=[[[0]*9 for _ in range(NU)] for _ in range(NU)]
    for L in range(1,NU+1):
        for sq in itertools.permutations(range(NU),L):
            for st in itertools.product([False,True],repeat=L-1):
                pairs=list(zip(zip(sq,sq[1:]),st))
                if any((not s) and isF(F,p[0],p[1]) for p,s in pairs): continue
                rs=sorted(rB(F,m,p[0],p[1]) for p,s in pairs if s)
                s1=slack1(rs)
                if s1==0: continue
                k=L+len(rs)
                if k<9: t[sq[0]][sq[-1]][k]=max(t[sq[0]][sq[-1]][k],s1)
    return t
class Ctx:
    def __init__(s,q,cq,F,m):
        s.q,s.cq,s.F,s.m=q,cq,F,m
        up=upTab(F,m)
        pj=lambda a,b,j: pjRaw(q,cq,a,b,j)
        badUp=lambda u,v,k,sl: k>=1 and up[u][v][k]>=sl+1
        maskOf=lambda p: sum(2**b for b in range(q) if p(b))
        s.degQ=[sum(1 for b in range(q) if adjQ(cq,a,b)) for a in range(q)]
        s.r1forb=[[sum(2**uv for uv in range(NU*NU) if any(j!=0 and pj(a,b,j) and (uv//NU!=uv%NU or j==7) and badUp(uv%NU,uv//NU,8-j,j) for j in range(8))) for b in range(q)] for a in range(q)]
        s.r2bad=[[[maskOf(lambda a: any(j!=0 and pj(a,b,j) and (u!=v or j==6) and badUp(v,u,7-j,j+1) for j in range(7))) for v in range(NU)] for b in range(q)] for u in range(NU)]
        s.h7=[maskOf(lambda b: a!=b and pj(a,b,7)) for a in range(q)]
        s.conf=[[[maskOf(lambda b: any(j!=0 and pj(a,b,j) and (u!=v or j==5) and badUp(v,u,6-j,j+2) for j in range(6))) for a in range(q)] for v in range(NU)] for u in range(NU)]
    def r1(s,a,la,b,lb):
        f=s.r1forb[a][b]
        return f==0 or all(not(mem(f,uv) and mem(la,uv//NU) and mem(lb,uv%NU)) for uv in range(NU*NU))
    def lookup(s,asg,a):
        for p in asg:
            if p[0]==a: return p[1]
        return 0
    def bmask(s,asg,u):
        acc=0
        for b in range(s.q):
            for v in range(NU):
                if mem(s.lookup(asg,b),v): acc|=s.r2bad[u][b][v]
        return acc
    def coverOK(s,asg,u,S): return all(mem(s.lookup(asg,e[0]),u) or mem(s.lookup(asg,e[1]),u) or mem(S,e[0]) or mem(S,e[1]) for e in s.cq)
    def hamfree(s,S): return all(not mem(S,a) or (s.h7[a]&S)==0 for a in range(s.q))
    def adm(s,asg,u):
        B=s.bmask(asg,u)
        return [S for S in range(2**s.q) if (S&B)==0 and s.hamfree(S) and s.coverOK(asg,u,S) and all(not mem(S,i) or not s.coverOK(asg,u,S-2**i) for i in range(s.q))]
    def cnt(s,asg,u): return sum(1 for a in range(s.q) if mem(s.lookup(asg,a),u))
    def wcheck(s,asg):
        if any(s.cnt(asg,u)>capU(s.F,u) for u in range(NU)): return False
        free=sum(nsub(nsub(9,popc(s.lookup(asg,b))),s.degQ[b]) for b in range(s.q))
        nW=lambda u: nsub(s.m[u],s.cnt(asg,u))
        A={u:s.adm(asg,u) for u in range(NU)}
        for u in range(NU):
            if nW(u)>0 and (not A[u] or nW(u)*min(popc(S,s.q) for S in A[u])>free): return False
        for u in range(NU):
            for v in range(NU):
                if v<u or nW(u)==0 or nW(v)==0: continue
                if u==v and nW(u)<2: continue
                if u!=v and max(nW(u),nW(v))<2: continue
                if not any(s.compat(u,S,v,T) for S in A[u] for T in A[v]): return False
        return True
    def compat(s,u,S,v,T): return all(not mem(S,a) or (s.conf[u][v][a]&T)==0 for a in range(s.q))
    def cond(s,a,la,asg): return popc(la)+s.degQ[a]<=9 and s.r1(a,la,a,la) and all(s.r1(a,la,p[0],p[1]) for p in asg)
    def order(s):
        acc=[]
        for a in reversed(range(s.q)):
            # insD a acc
            out=[];placed=False
            for y in acc:
                if not placed and s.degQ[a]>s.degQ[y]: out.append(a);placed=True
                out.append(y)
            if not placed: out.append(a)
            acc=out
        return acc
    def cheap(s,asg):
        """cheap leaf reason: ('cap',u) or ('r2',u,a,b) or None"""
        for u in range(NU):
            if s.cnt(asg,u)>capU(s.F,u): return ('cap',u)
        for u in range(NU):
            if nsub(s.m[u],s.cnt(asg,u))==0: continue
            B=s.bmask(asg,u)
            for (a,b) in s.cq:
                if not mem(s.lookup(asg,a),u) and not mem(s.lookup(asg,b),u) and mem(B,a) and mem(B,b): return ('r2',u,a,b)
        return None
