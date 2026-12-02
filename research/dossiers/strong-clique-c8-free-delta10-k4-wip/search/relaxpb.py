# CP-SAT proto -> Exact (cutting-planes PB solver) with VeriPB proof logging; measures proof size. native.
import sys, os, time, json
import exact, relaxlp
p=relaxlp.load(sys.argv[1]); out=sys.argv[2]; tl=float(sys.argv[3]) if len(sys.argv)>3 else 600
opts=[('proof-log',out)] if out!='-' else []
S=exact.Exact(opts)
n=len(p.variables); lb=[list(v.domain)[0] for v in p.variables]; ub=[list(v.domain)[-1] for v in p.variables]
for i in range(n): S.addVariable(f'x{i}',lb[i],ub[i],'order' if ub[i]-lb[i]<=16 else 'log')
BIG=2**62
def ge(terms,const,L):  # sum c*x + const >= L
    agg={}
    for i,c in terms: agg[i]=agg.get(i,0)+c
    T=[(c,f'x{i}') for i,c in agg.items() if c!=0]
    S.addConstraint(T,True,L-const,False,0)
def lit(r): return (r,1,0) if r>=0 else (-r-1,-1,1)
for ct in p.constraints:
    k=ct.WhichOneof('constraint'); enf=[lit(e) for e in ct.enforcement_literal]
    def emit(terms,const,L,M):
        t=list(terms); c0=const
        for (i,c,cn) in enf:   # + M*(1 - (cn + c x))
            t.append((i,-M*c)); c0+=M*(1-cn)
        ge(t,c0,L)
    if k in ('bool_or','bool_and'):
        ls=[lit(r) for r in (ct.bool_or.literals if k=='bool_or' else ct.bool_and.literals)]
        if k=='bool_or': emit([(i,c) for i,c,_ in ls],sum(cn for *_,cn in ls),1,1)
        else:
            for i,c,cn in ls: emit([(i,c)],cn,1,1)
    else:
        terms=[(v,c) if v>=0 else (-v-1,-c) for v,c in zip(ct.linear.vars,ct.linear.coeffs)]
        d=list(ct.linear.domain); L,U=d[0],d[-1]
        mx=sum(c*(ub[i] if c>0 else lb[i]) for i,c in terms); mn=sum(c*(lb[i] if c>0 else ub[i]) for i,c in terms)
        if L>-BIG and mn<L: emit(terms,0,L,L-mn)
        if U<BIG and mx>U: emit([(i,-c) for i,c in terms],0,-U,mx-U)
t0=time.time(); r=S.runFull(False,tl); dt=time.time()-t0
st=dict(S.getStats())
sz={f:os.path.getsize(f) for f in [out+'.proof',out+'.formula',out] if out!='-' and os.path.exists(f)}
print(json.dumps({'result':r,'time':round(dt,1),'conflicts':st.get('conflicts'),'files':sz}))
