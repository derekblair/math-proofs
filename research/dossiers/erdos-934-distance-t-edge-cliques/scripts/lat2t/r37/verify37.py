# Round 37 STANDALONE VERIFIER (pure Python: fractions, gzip, json; no solver, no numpy).
# Usage: python3 verify37.py profiles37.json CERTDIR ip   (group 'ip' = the 191 IP-only kills; exit code 0 iff ALL verified)
# Hardened after agy's round-37 review (ANSWER_37 Q4/Q5): integer split points enforced, row indices range-checked,
# multipliers must be strings, missing certificate files count as failures, NaN/Infinity rejected.
# For profile p and every anchor tuple (15^cp2 of them, S6-reduced via an explicit permutation to a certified rep),
# rebuild the model with vmodel37 and walk the certificate tree:
#   branch node  {"v": j, "s": s, "L": left, "R": right}: left subtree has x_j <= s, right has x_j >= s+1 (x integer).
#   leaf         {"y": {row_index: "p/q"}}: multipliers w_r (w_r >= 0 on <= rows). With c = sum_r w_r A_r,
#                every feasible x has c.x <= U := sum_r w_r hi_r; and on the leaf box c.x >= Lmin := sum_j min(c_j L_j, c_j U_j).
#                The leaf is infeasible if Lmin > U, or (c integral) Lmin > floor(U).  Empty boxes (L_j > U_j) are infeasible.
# The leaves of a binary integer split cover the root box, so all leaves infeasible => model infeasible => no root has p.
import sys, json, gzip, os, math
from fractions import Fraction as Fr
from vmodel37 import model, anchor_reps, G1_REPS, avec_reps, bvec_reps, n3nf
def leaf_ok(rows,L,U,y):
    c={}; Ub=Fr(0)
    for r,s in y.items():
        if not (isinstance(r,str) and r.isdigit() and int(r)<len(rows)) or not isinstance(s,str): return False
        w=Fr(s); name,co,lo,hi=rows[int(r)]
        if w==0: continue
        if w>0:
            if hi is None: return False
            Ub+=w*hi
        else:
            if lo is None: return False
            Ub+=w*lo
        for j,a in co.items(): c[j]=c.get(j,0)+w*a
    Lm=Fr(0)
    for j,cj in c.items():
        if cj>0: Lm+=cj*L[j]
        elif cj<0: Lm+=cj*U[j]
    if Lm>Ub: return True
    if all(cj.denominator==1 for cj in c.values()) and Lm>math.floor(Ub): return True
    return False
def walk(rows,L,U,node,st):
    stack=[(L,U,node)]
    while stack:
        L,U,nd=stack.pop()
        if any(L[j]>U[j] for j in range(len(L))): st['empty']+=1; continue
        if not isinstance(nd,dict): return False
        if 'y' in nd:
            if set(nd)!={'y'} or not isinstance(nd['y'],dict) or not leaf_ok(rows,L,U,nd['y']): return False
            st['leaves']+=1; continue
        if set(nd)!={'v','s','L','R'}: return False
        j,s=nd['v'],nd['s']
        if type(j) is not int or not (0<=j<len(L)) or type(s) is not int: return False
        U1=list(U); U1[j]=min(U[j],s); L2=list(L); L2[j]=max(L[j],s+1)
        stack.append((L,U1,nd['L'])); stack.append((L2,U,nd['R']))
    return True
def derive_cut(rows,w,ub=None):
    # Chvatal-Gomory cut (round 39): multipliers w_r (w_r >= 0 on <= rows; any sign on equality rows). Every feasible x has
    # sum_r w_r A_r x <= U(w); with x >= 0 integer, floor(c) . x <= floor(U(w)). Returns the new <= row or None if invalid.
    c={}; Ub=Fr(0)
    # keys 'u<j>' (weight >= 0) use the variable bound x_j <= ub[j] (ub[j] a finite integer from the model).
    for r,s in w.items():
        if not isinstance(s,str): return None
        if isinstance(r,str) and r[:1]=='u' and r[1:].isdigit():
            j=int(r[1:]); v=Fr(s)
            if ub is None or j>=len(ub) or v<0 or ub[j] is None or ub[j]!=ub[j] or ub[j]==float('inf') or int(ub[j])!=ub[j]: return None
            Ub+=v*int(ub[j]); c[j]=c.get(j,0)+v; continue
        if not (isinstance(r,str) and r.isdigit() and int(r)<len(rows)): return None
        v=Fr(s); name,co,lo,hi=rows[int(r)]
        if v==0: continue
        if v>0:
            if hi is None: return None
            Ub+=v*hi
        else:
            if lo is None: return None
            Ub+=v*lo
        for j,a in co.items(): c[j]=c.get(j,0)+v*a
    cf={j:math.floor(a) for j,a in c.items() if math.floor(a)!=0}
    return (('CG',),cf,None,math.floor(Ub))
def indep_ub(p,keys,cls):
    # Round 40 (parent/Brian step 4): every variable bound a CG cut ('u<j>') or a B&B node may use, re-derived from p and the
    # class list: n_c <= count(type of c) [R1 + nonnegativity]; e_{c,c'} <= min over ends of (6-m)*count [R4 + R1];
    # z <= 1 [R8z]; l_i <= cp2 + 2cp3 + e [trusted per-root fact, agy ANSWER_37 Q2; the only bound not implied by rows].
    T=[((1,1,1,0),p['n111']),((2,2,2,0),p['n222']),((3,3,3,0),p['n333'])]+[(tuple(t),c) for t,c in p['types']]
    T=[(t,c) for t,c in T if c]; out=[]
    for k in keys:
        if k[0]=='n': out.append(T[cls[k[1]][0]][1])
        elif k[0]=='e':
            a,b=cls[k[1]],cls[k[2]]; out.append(min((6-a[1][1])*T[a[0]][1],(6-b[1][1])*T[b[0]][1]))
        elif k[0]=='l': out.append(p['cp2']+2*p['cp3']+p['e'])
        elif k[0]=='z': out.append(1)
        elif k[0]=='g': out.append(2*T[cls[k[1]][0]][1])   # round 44 R13: sum_i g_{c,i} <= 2 n_c <= 2 count
        else: return None
    return out
def check_profile(p,cert,sb=False):
    reps,cover=anchor_reps(p['cp2'])
    st=dict(leaves=0,empty=0)
    def subs(rep):   # round 40: mode 'g1' splits each anchor rep into one subproblem per k=2-support orbit rep q0
        rk=list(map(list,rep))
        if sb=='g1': return [(json.dumps([rk,list(q0)]),('g1',q0)) for q0 in G1_REPS[p['cp2']]]
        if sb=='gb': return [(json.dumps([rk,list(b0)]),('gb',b0)) for b0 in bvec_reps(n3nf(p),p['cp2'])]
        if sb=='ga':
            n2=p['n222']+sum(c for t,c in p['types'] if t[0]==2)
            return [(json.dumps([rk,list(a0)]),('ga',a0)) for a0 in avec_reps(n2,p['cp2'])]
        return [(json.dumps(rk),sb)]
    for anc in cover:                      # every anchor tuple must map to a certified representative (all its subproblems)
        for kk,_ in subs(cover[anc][0]):
            if kk not in cert: return False,'missing rep/subproblem for %s'%(anc,),st
    for rep,(kk,sbarg) in [(r,x) for r in reps for x in subs(r)]:
        keys,rows,ub,cls=model(p,rep,sb=sbarg)
        iub=indep_ub(p,keys,cls)            # round 40: bounds re-derived here, independently of vmodel37's ub list
        if iub is None or list(iub)!=list(ub): return False,'model ub disagrees with independent ub',st
        ub=iub
        tree=cert[kk]
        if isinstance(tree,dict) and set(tree)=={'cuts','tree'}:     # optional root CG cuts, appended in order
            rows=list(rows)
            for w in tree['cuts']:
                if not isinstance(w,dict): return False,'bad cut',st
                cut=derive_cut(rows,w,list(ub))
                if cut is None: return False,'invalid cut',st
                rows.append(cut)
            tree=tree['tree']
        if not walk(rows,[0]*len(keys),list(ub),tree,st): return False,'leaf fails at rep %s'%(rep,),st
    return True,'ok',st
if __name__=="__main__":
    D=json.load(open(sys.argv[1])); cd=sys.argv[2]; grp=sys.argv[3] if len(sys.argv)>3 else 'ip'
    def bad_const(c): raise ValueError('non-finite constant '+c)
    ok=0; tot=len(D[grp]); missing=[]
    for i,p in enumerate(D[grp]):
        f=os.path.join(cd,'%s_%03d.json.gz'%(grp,i))
        if not os.path.exists(f): missing.append(i); print(i,'FAIL missing certificate'); continue
        try: cert=json.load(gzip.open(f,'rt'),parse_constant=bad_const)
        except Exception as ex: print(i,'FAIL unreadable certificate',type(ex).__name__); continue
        if cert.get('profile')!=p: print(i,'FAIL profile mismatch'); continue
        import vmodel37; r=cert.get('r43'); vmodel37.R43=(1 if r is True else (r if isinstance(r,int) and not isinstance(r,bool) and r in (1,2,3) else 0))   # round 43: rows by declared version (True = 1)
        r,msg,st=check_profile(p,cert['trees'],sb=(cert.get('sb') if cert.get('sb') in ('g','g1','ga','gb') else bool(cert.get('sb',False))))
        ok+=r; print(i,'OK' if r else 'FAIL',msg,st,flush=True)
    print('VERIFIED',ok,'of',tot,'profiles in group',grp,'; missing',missing)
    sys.exit(0 if ok==tot else 1)
