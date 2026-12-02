# Estimate a sequential-counter CNF size for a captured proto (no encoding is written). native.
import sys
from ortools.sat import cp_model_pb2
p=cp_model_pb2.CpModelProto(); p.ParseFromString(open(sys.argv[1],'rb').read())
width={i:(list(v.domain)[-1]-list(v.domain)[0]) for i,v in enumerate(p.variables)}
lo={i:list(v.domain)[0] for i,v in enumerate(p.variables)}
BIG=2**62; tot=0; nb=0; ncl=0; big=[]
for ct in p.constraints:
    k=ct.WhichOneof('constraint')
    if k!='linear': ncl+= len(ct.bool_and.literals) if k=='bool_and' else 1; continue
    W=[];const=0
    for v,c in zip(ct.linear.vars,ct.linear.coeffs):
        vi=v if v>=0 else -v-1; W+= [abs(c)]*max(width[vi],0); const+=c*lo[vi]
    S=sum(W); d=list(ct.linear.domain); lb,ub=d[0],d[-1]
    best=None
    for bound,kind in ((ub,'le'),(lb,'ge')):
        if abs(bound)>=BIG: continue
        b=bound-const
        K = b if kind=='le' else b   # counter saturates at the bound either way
        K=max(0,min(K,S)); est=2*len(W)*(K+1)
        if kind=='le' and S<=b: est=0
        if kind=='ge' and b<=0: est=0
        best=(best or 0)+est
    tot+=best or 0
    if (best or 0)>200000: big.append((len(W),lb,ub,best))
print('bool clauses',ncl,'linear-encoding clauses ~',tot,'n_big',len(big),big[:5])
