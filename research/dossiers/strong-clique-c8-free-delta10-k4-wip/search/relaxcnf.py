# CP-SAT proto (bool + small-domain int) -> CNF (order encoding + pindakaas PB encodings). native, Neon review pending.
import sys
from ortools.sat import cp_model_pb2
from pysat.pb import PBEnc, EncType
p=cp_model_pb2.CpModelProto(); p.ParseFromString(open(sys.argv[1],'rb').read())
nv=0; lit={}; bits={}; lo={}
def new():
    global nv; nv+=1; return nv
cls=[]
for i,v in enumerate(p.variables):
    d=list(v.domain); a,b=d[0],d[-1]
    if (a,b)==(0,1): lit[i]=new()
    elif a==b: lo[i]=a; bits[i]=[]
    else:
        lo[i]=a; bits[i]=[new() for _ in range(b-a)]
        for k in range(len(bits[i])-1): cls.append([-bits[i][k+1],bits[i][k]])
def L(r):  # proto literal ref
    return lit[r] if r>=0 else -lit[-r-1]
def linexpr(ct):
    terms=[];const=0
    for v,c in zip(ct.linear.vars,ct.linear.coeffs):
        neg=v<0; vi=v if v>=0 else -v-1; c=c if not neg else -c
        if vi in lit:
            terms.append((lit[vi],c))
        else:
            const+=c*lo[vi]; terms+=[(b,c) for b in bits[vi]]
    return terms,const
BIG=9223372036854775807
for ct in p.constraints:
    enf=[-L(e) for e in ct.enforcement_literal]
    k=ct.WhichOneof('constraint')
    if k=='bool_or': cls.append(enf+[L(x) for x in ct.bool_or.literals])
    elif k=='bool_and':
        for x in ct.bool_and.literals: cls.append(enf+[L(x)])
    elif k=='linear':
        terms,const=linexpr(ct); d=list(ct.linear.domain); lb,ub=d[0],d[-1]
        assert len(d)==2, d
        terms=[(l,c) for l,c in terms if c!=0]
        for kind,bound in (('atleast',lb),('atmost',ub)):
            if abs(bound)>=BIG//2: continue
            bnd=bound-const
            ls=[l for l,c in terms]; ws=[c for l,c in terms]
            if kind=='atmost':
                if sum(w for w in ws if w>0)<=bnd: continue
                enc=PBEnc.atmost(lits=ls,weights=ws,bound=bnd,top_id=nv)
            else:
                if sum(w for w in ws if w<0)>=bnd: continue
                enc=PBEnc.atleast(lits=ls,weights=ws,bound=bnd,top_id=nv)
            nv=max(nv,enc.nv)
            for c in enc.clauses: cls.append(enf+list(c))
    else: raise SystemExit('unsupported '+k)
with open(sys.argv[2],'w') as f:
    f.write(f'p cnf {nv} {len(cls)}\n')
    for c in cls: f.write(' '.join(map(str,c))+' 0\n')
print('vars',nv,'clauses',len(cls),'lits',sum(map(len,cls)))
