# Round 53: STANDALONE verifier for stage2e/2f kill certificates (rec53.py output). Plain python3 (json, fractions, math).
# Shares NO code with r21/r22/r23: its own outer enumerator (parts, placements, L-tuples, spots, weights, t), its own
# balance/contrast/window logic, its own max-sum-of-squares DP, R^2 water-filling, degree-vector b-search and Moon-Moser tau.
# Trusted inputs (cited, stage 1): the profile, LB0, resid, other, Neps, ell. sqlo(LB0) is checked (s^2 <= LB0); the upper
# square roots are recomputed here (finer grid, checked s^2 >= v), which only makes theta larger (still a valid lower bound).
# Verdict PASS iff every outer tuple is killed: at its root (absent from the certificate) or along its recorded B-tree.
import sys,json,gzip,itertools
from fractions import Fraction as Fr
from math import isqrt
PR=[(i,j) for i in range(6) for j in range(i+1,6)]
INCV=[[q for q,(i,j) in enumerate(PR) if k in (i,j)] for k in range(6)]
def sq_up(v):
    v=Fr(v)
    if v<=0: return Fr(0)
    SC=10**9; num=-(-v.numerator*SC*SC//v.denominator); r=isqrt(num)
    if r*r<num: r+=1
    s=Fr(r,SC); assert s*s>=v; return s
def cdiv(a,b): return -((-a)//b)
# ---------- profile-derived constants ----------
def consts(p,fmax,Cmax):
    E=p['E']; cp2,cp3,e,lam2=p['cp2'],p['cp3'],p['e'],p['lam2']; C3=cp2+2*cp3
    W=[[(1,1)] for _ in range(p['n222'])]; Q=[4]*p['n222']; n4=0; Dl4=0
    cnt=dict(k1=p['n111'],k5=0,k6=0,b3=0,Xov=0,R=0,Q3b=0,n2=p['n222'])
    for (k,m,w,md),n in p['types']:
        cnt['Xov']+=n*(w-k)
        if k==1: cnt['k1']+=n
        elif k==2:
            opts=sorted({(f,w-f) for f in range(1,fmax+1) if 1<=w-f<=fmax}); W+=[opts]*n; Q+=[6-m]*n; cnt['n2']+=n
        elif k==3:
            if w==3: cnt['R']+=n*(3-m)
            else: cnt['b3']+=n; cnt['Q3b']+=n*(6-m)
        elif k==4: n4+=n; Dl4+=n*max(0,4-m)
        elif k==5: cnt['k5']+=n
        else: cnt['k6']+=n
    G4=E.get((3,4),0)+E.get((3,5),0)+E.get((3,6),0)
    D3=(G4+cnt['Q3b']+cnt['R'])//3
    Ls=2*cp2+6*cp3+2*e+lam2
    capX=Cmax+C3+e+cnt['b3']+cnt['k1']+cnt['k5']+cnt['k6']
    Xt=cnt['Xov']+Ls+3*cnt['b3']+cnt['k1']+5*cnt['k5']+6*cnt['k6']
    Vt=E.get((2,5),0)+E.get((2,6),0)+sum(4-q for q in Q)
    return dict(W=W,n4=n4,Dl4=Dl4,Vt=Vt,D3=D3,capX=capX,Xt=Xt,n2=cnt['n2'],Ls=Ls,Lc=C3+e,G4=G4,R=cnt['R'],Xov=cnt['Xov'],
                k1=cnt['k1'],k5=cnt['k5'],C=Cmax,types=p['types'])
def Mvals(c):
    s=2*c['n4']-2*c['n2']-c['Xt']; return list(range(cdiv(s-6*c['D3'],6),s//6+1))
def xint(z,c,M): return max(0,z-M-c['D3']),min(c['capX'],z-M)
def pref_ok(zs,c,M):
    iv=[xint(z,c,M) for z in zs]
    if any(a>b for a,b in iv): return False
    return sum(a for a,_ in iv)<=c['Xt']<=sum(b for _,b in iv)+c['capX']*(6-len(zs))
def full_ok(zs,c,M):
    iv=[xint(z,c,M) for z in zs]
    return all(a<=b for a,b in iv) and sum(a for a,_ in iv)<=c['Xt']<=sum(b for _,b in iv)
def extreme(wv,cap,tot,up):
    # max (up) or min of sum w_i x_i over 0 <= x_i <= cap, sum x = tot (fills the best coordinates first)
    v=0; rem=tot
    for wi in sorted(wv,reverse=up):
        x=min(cap,rem); v+=wi*x; rem-=x
    assert rem==0 or 6*cap<tot
    return v
def contrasts(c):
    out=[]
    for wv in [tuple(2 if k in pq else -1 for k in range(6)) for pq in PR]+[tuple(5 if k==i else -1 for k in range(6)) for i in range(6)]:
        tri=[sum(wv[k] for k in S) for S in itertools.combinations(range(6),3)]
        mx=max(abs(x) for x in tri); lo=-Fr(mx*(c['G4']+c['R']),3); hi=-lo
        lo+=extreme(wv,c['Lc'],c['Ls'],False); hi+=extreme(wv,c['Lc'],c['Ls'],True)
        ec=min(c['C'],c['Xov']); lo+=extreme(wv,ec,c['Xov'],False); hi+=extreme(wv,ec,c['Xov'],True)
        lo+=c['k1']*min(wv); hi+=c['k1']*max(wv); lo+=c['k5']*min(-x for x in wv); hi+=c['k5']*max(-x for x in wv)
        for (k,m,w,md),n in c['types']:
            if k==3 and w!=3:
                vals=[Fr(x)*(1-Fr(g,3)) for x in tri for g in range(6-m+1)]; lo+=n*min(vals); hi+=n*max(vals)
        out.append((wv,lo,hi))
    return out
def contr_ok(z,CR): return all(lo<=sum(w*zz for w,zz in zip(wv,z))<=hi for wv,lo,hi in CR)
# ---------- enumerators ----------
def partitions(n):
    out=[]; st=[(n,n,())]
    while st:
        r,mx,cur=st.pop()
        if r==0: out.append(cur); continue
        for x in range(1,min(r,mx)+1): st.append((r-x,x,cur+(x,)))
    return out
def placements_v(part):
    # largest part on pair 0; the remaining multiset placed on distinct pairs 1..14 (each distinct placement once)
    if not part: return [{}]
    first=max(part); rest=list(part); rest.remove(first)
    from collections import Counter
    res=[]
    def go(q,left,cur):
        if not +left: res.append(dict(cur)); return
        if q==15: return
        if 15-q<sum(left.values()): return
        go(q+1,left,cur)
        for v in list(left):
            if left[v]>0:
                left[v]-=1; cur[q]=v; go(q+1,left,cur); del cur[q]; left[v]+=1
    go(1,Counter(rest),{})
    out=[]
    for d in res:
        d=dict(d); d[0]=first; out.append(d)
    return out
def mch(nv,e):
    if nv<=0: return 0 if e==0 else None
    q,r=divmod(e,nv); return r*(q+1)*q//2+(nv-r)*q*(q-1)//2
def kmin(a,e,D):
    if e<=0: return 0
    b=0
    while True:
        m1=mch(b,e)
        if m1 is not None and m1<=a*(a-1)//2 and mch(a,e)<=b*(b-1)//2 and e<=a*b and e<=2*b+D: return b
        b+=1
def Lvecs(avals,Vt,D):
    opts=[]
    for a in avals:
        d={}
        for v in range(0,min(Vt,4*a)+1):
            l=kmin(a,4*a-v,D)
            if l not in d: d[l]=v          # smallest budget achieving lower bound l
        opts.append(sorted(d.items()))
    vecs=set()
    def go(i,rem,cur):
        if i==len(opts): vecs.add(tuple(cur)); return
        for l,v in opts[i]:
            if v<=rem: go(i+1,rem-v,cur+[l])
    go(0,Vt,[])
    mins=[t for t in vecs if not any(o!=t and all(x<=y for x,y in zip(o,t)) for o in vecs)]
    return mins
# ---------- bounds ----------
def max_c2(al,L,cap,n4):
    best=[None]*(n4+1); best[0]=0
    for q in range(15):
        nb=[None]*(n4+1)
        for s0 in range(n4+1):
            if best[s0] is None: continue
            for b in range(L[q],min(cap[q],n4-s0)+1):
                v=best[s0]+(al[q]+b)**2
                if nb[s0+b] is None or v>nb[s0+b]: nb[s0+b]=v
        best=nb
    return best[n4]
def min_R2(Aw,lo,hi,tot):
    if sum(lo)>tot or sum(hi)<tot: return None
    B=list(lo)
    for _ in range(tot-sum(lo)):
        k=min((i for i in range(len(B)) if B[i]<hi[i]),key=lambda i:(Aw[i]+B[i],i))
        B[k]+=1
    return sum((Aw[i]+B[i])**2 for i in range(len(B)))
def tau_one(a,e,b,D):
    m=min(max(0,e-b-D),a*(a-1)//2)
    return max(0,cdiv(m*(4*m-a*a),3*a)) if m>0 else 0
def tau_joint(av,bv,Vt,D):
    INF=None; dp={0:0}
    for a,b in zip(av,bv):
        nd={}
        for u,t0 in dp.items():
            for v in range(0,min(Vt-u,4*a)+1):
                e=4*a-v
                if kmin(a,e,D)>b: continue
                t=t0+tau_one(a,e,b,D)
                if nd.get(u+v) is None or t<nd[u+v]: nd[u+v]=t
        dp=nd
    return min(dp.values()) if dp else None
def tau_e(av,bv,Vt,D): return sum(tau_one(a,max(0,4*a-Vt),b,D) for a,b in zip(av,bv))
# ---------- verification ----------
def verify(C):
    p=C['profile']; p=dict(p,types=[(tuple(t),n) for t,n in p['types']],E={tuple(k):v for k,v in p['E']})
    fmax,Cmax,beta=C['fmax'],C['Cmax'],C['beta']; ell=Fr(C['ell']); kind=C['kind']
    LB0=Fr(C['LB0']); slo=Fr(C['sqlo_LB0']); assert slo>=0 and slo*slo<=LB0
    K=slo-Fr(C['resid'])-Fr(C['other'])-Fr(C['Neps'])
    if ell<0: return dict(ok=True,why='ell<0 (killed-s1)')
    th=K-sq_up(ell); assert th>0, 'theta<=0: no kill'
    th2=th*th; c=consts(p,fmax,Cmax); n4=c['n4']; CR=contrasts(c)
    special=[w for w in c['W'] if w!=[(1,1)]]; T=C['trees']; used=set(); stat=dict(tuples=0,root=0,tree=0,leafsearch=0)
    for part in partitions(len(c['W'])):
        part=tuple(sorted(part,reverse=True))
        if len(part)>15: continue
        for pl in placements_v(part):
            a=[pl.get(q,0) for q in range(15)]; occ=[q for q in range(15) if a[q]]
            A=[sum(a[q] for q in INCV[i]) for i in range(6)]
            for Lt in Lvecs([a[q] for q in occ],c['Vt'],c['Dl4']):
                L=[0]*15
                for q,l in zip(occ,Lt): L[q]=l
                if sum(L)>n4: continue
                BL=[sum(L[q] for q in INCV[i]) for i in range(6)]
                for spots in itertools.product(occ,repeat=len(special)):
                    if any(spots.count(q)>a[q] for q in occ): continue
                    for wch in itertools.product(*special):
                        al=list(a)
                        for q,(fa,fb) in zip(spots,wch): al[q]+=fa*fb-1
                        Aw=[sum(al[q] for q in INCV[i]) for i in range(6)]; S=sum(al)+n4
                        for M in Mvals(c):
                            lo=[max(BL[i],A[i]+M,0) for i in range(6)]; hi=[min(A[i]+M+c['D3']+c['capX'],n4) for i in range(6)]
                            if any(l>h for l,h in zip(lo,hi)) or sum(lo)>2*n4 or sum(hi)<2*n4: continue
                            stat['tuples']+=1
                            def ub(fx):
                                cap=[fx[i] if i<len(fx) else hi[i] for i in range(6)]; cq=[min(cap[i],cap[j]) for i,j in PR]
                                if any(L[q]>cq[q] for q in range(15)): return None
                                c2=max_c2(al,L,cq,n4)
                                if c2 is None: return None
                                j=len(fx); rem=2*n4-sum(fx); fr=sum((Aw[i]+fx[i])**2 for i in range(j))
                                if j<6:
                                    r=min_R2(Aw[j:],lo[j:],hi[j:],rem)
                                    if r is None: return None
                                    fr+=r
                                elif rem: return None
                                return 2*c2-Fr(fr,2)+Fr(S*S,5)
                            def dead_ub(fx):
                                u=ub(fx); return u is None or u<th2
                            def leafdead(fx):
                                fr6=sum((Aw[i]+fx[i])**2 for i in range(6)); need=(th2+Fr(fr6,2)-Fr(S*S,5))/2
                                r=list(fx); b=[0]*15; stat['leafsearch']+=1
                                def alive(cur):
                                    av=[a[q] for q in occ]; bv=[b[q] for q in occ]
                                    tau=tau_joint(av,bv,c['Vt'],c['Dl4']) if kind=='s2f' else tau_e(av,bv,c['Vt'],c['Dl4'])
                                    if tau is None: return False
                                    l2=ell-beta*tau
                                    if l2<0: return False
                                    t2=K-sq_up(l2)
                                    if t2<=0: return True
                                    return 2*cur-Fr(fr6,2)+Fr(S*S,5)>=t2*t2
                                def go(q,cur):
                                    if q==15: return all(x==0 for x in r) and alive(cur)
                                    if cur+sum((al[t]+min(r[i],r[j]))**2 for t,(i,j) in enumerate(PR) if t>=q)<need: return False
                                    i,j=PR[q]; top=min(r[i],r[j]); bot=L[q]
                                    if all(t<q or i not in PR[t] for t in range(q+1,15)): bot=max(bot,r[i])
                                    if all(t<q or j not in PR[t] for t in range(q+1,15)): bot=max(bot,r[j])
                                    for v in range(bot,top+1):
                                        r[i]-=v; r[j]-=v; b[q]=v
                                        ok=go(q+1,cur+(al[q]+v)**2)
                                        r[i]+=v; r[j]+=v
                                        if ok: return True
                                    b[q]=0; return False
                                return not go(0,0)
                            def check(fx,code):
                                j=len(fx)
                                if code=='p': return j>0 and not pref_ok([fx[i]-A[i] for i in range(j)],c,M)
                                if code=='u': return dead_ub(fx)
                                if code=='c':
                                    z=[fx[i]-A[i] for i in range(6)]; return j==6 and (not contr_ok(z,CR) or not full_ok(z,c,M))
                                if code=='x': return j==6 and leafdead(fx)
                                assert isinstance(code,list) and j<6 and len(code)==hi[j]-lo[j]+1, 'bad branch'
                                return all(check(fx+[lo[j]+k],ch) for k,ch in enumerate(code))
                            key=json.dumps([list(part),sorted([int(k),v] for k,v in pl.items()),list(Lt),list(spots),[list(w) for w in wch],M])
                            if key in T:
                                used.add(key); stat['tree']+=1
                                if not check([],T[key]): return dict(ok=False,why='tree node not dead',key=key)
                            else:
                                stat['root']+=1
                                if not dead_ub([]): return dict(ok=False,why='unrecorded tuple not dead at root',key=key)
    extra=set(T)-used
    return dict(ok=not extra,why='PASS' if not extra else 'unused trees %d'%len(extra),stat=stat)
if __name__=="__main__":
    for f in sys.argv[1:]:
        op=gzip.open if f.endswith('.gz') else open
        for C in json.load(op(f,'rt'))['certs']:
            r=verify(C); print(C['profile_id'],C['kind'],'s=%s'%C['s'],r['why'],r.get('stat'),flush=True)
