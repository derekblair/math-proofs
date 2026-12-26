from itertools import combinations, product
from math import prod

def prep(classes):
    k=len(classes)
    pairs=list(combinations(range(k),2))
    N=max(max(C) for C in classes)
    B=1+k*N*N
    a=lambda x:B*x+x*x
    L=[k-1-i for i in range(k)]
    H=list(range(k))
    # This bound is conservative even when considering all apparent option subsets.
    C=1+((4*k+4)*N*N)*a(N)
    return pairs,a,L,H,C

def counts(classes,edges):
    pairs,a,L,H,C=prep(classes)
    k=len(classes)
    source_choices=[tuple((x,y) for x,y in product(classes[i],classes[j])
                          if (x,y) in edges) for i,j in pairs]
    U=sum(max([0]+[a(x)+C*a(y) for x,y in s]) for s in source_choices)
    # The low-payload sum includes every slack payload as a distinct option.
    W=1+len(pairs)*U*(U+1)//2+U+(8*k+8)*sum(a(N)+C*a(N) for Q in classes for N in Q)
    M=len(pairs)
    J=3+2*M+2*sum(map(len,source_choices))
    T=W*(J+2*M)+U
    for i,E in enumerate(source_choices):
        incoming=J+2*(M-i)
        carry_out=incoming-2
        assert [(h,q) for h in range(incoming//carry_out+1)
                for q in range(len(E)+1) if h*carry_out+2*q==incoming]==([(1,1)] if E else [])
    w=lambda t,z:W*t+z
    # Model chooses exactly one source option per bundle (tag+IE), then
    # independently tries both output vertex labels and every color selector.
    pair_options=[]
    for (i,j), E in zip(pairs,source_choices):
        opts=[]
        for left,right in product(classes[i],classes[j]):
            outL=w(1,a(left))
            outR=w(1,C*a(right))
            for x,y in E:
                src=w(2,a(x)+C*a(y))
                if src==outL+outR:
                    opts.append((src,outL,outR))
        pair_options.append(opts)
    ans=0
    for chosen in product(*pair_options):
        carry=T
        for i,(s,_,_) in enumerate(chosen):
            carry-=s
            assert W*(J+2*(M-i-1))<=carry<=W*(J+2*(M-i-1))+U
        assert W*J<=carry<=W*J+U
        inflow=[0]*k
        for (i,j),(_,v,g) in zip(pairs,chosen):
            inflow[i]+=v
            inflow[j]+=g
        ans+=prod(sum(w(L[i]+H[i],(L[i]+C*H[i])*a(v))==inflow[i]
                      for v in classes[i]) for i in range(k))
    target=sum(all((x[i],x[j]) in edges for i,j in pairs) for x in product(*classes))
    assert ans==target
    return ans

if __name__=='__main__':
    classes=[(1,2),(3,4),(5,6)]
    edges=[e for i,j in combinations(range(3),2) for e in product(classes[i],classes[j])]
    hist={}
    for mask in range(1<<len(edges)):
        c=counts(classes,{e for i,e in enumerate(edges) if mask>>i&1})
        hist[c]=hist.get(c,0)+1
    print('all',1<<len(edges),'tripartite graphs passed; clique-count histogram',hist)
