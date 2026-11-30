"""Exact flag-conditioned cardinalities and strict literal examples."""
from collections import Counter
from functools import reduce
from itertools import product,combinations
from transfer import census,eval_word,FULL,HUES
from controls import independent,tree
from mask_gate import gate
from guided import guided

def crit():
    S=census()
    hist=Counter()
    D=[]
    for (R,P),w in S.items():
        lvl={int(a!=b):set() for a,b in product(range(3),repeat=2)}
        for a,b in product(range(3),repeat=2):
            lvl[int(a!=b)].add(R[3*a+b].bit_count())
        assert all(len(C)==1 for C in lvl.values())
        u=max(max(C) for C in lvl.values())
        hist[u]+=1
        if u==2:
            D.append(w)
            assert tuple(R[i*4] for i in range(3))==(12,10,6)
        if u==1:assert len(w)<=2 and set(w)!={'0','1'}
        if u==2:assert len(w)<=3 and set(w)=={'0','1'}
        if u==3:assert len(w)<=4
    assert hist==Counter({1:5,2:6,3:6,4:25})
    assert set(D)=={'01','10','001','011','100','110'}
    run_hist=[]
    for k in (2,3,4):
        T=Counter()
        for x,L in product((0,1),product((1,2),repeat=k)):
            w=''.join(str(x^(i&1))*a for i,a in enumerate(L))
            R,P=eval_word(w)
            T[max(m.bit_count() for m in R)]+=1
        run_hist.append(T)
    assert run_hist==[Counter({2:6,3:2}),Counter({3:8,4:8}),Counter({4:32})]
    print('exact max-cell histogram',sorted(hist.items()),'two- through four-run',run_hist)

def witnesses():
    E=tree(271,10);i=next(i for i,(a,b) in enumerate(E) if a>=10 and b>=10)
    P=list(combinations(range(5),2))
    for word,rare in [('0101',None),('010',9)]:
        W=['']*17;W[i]=word
        T=[(*e,w) for e,w in zip(E,W)]
        G=dict(enumerate(P if rare is None else P[1:]))
        if rare is None:assert not gate(10,T)
        assert max(eval_word(word)[0])<=15
        d=reduce(int.__or__,independent(10,T,rare,G),0)
        assert guided(10,T,G,rare)==d==15
    print('two independent literal rank-guided checks: strict isolated single 4-run; degree-one 3-run')

if __name__=='__main__':
    crit();witnesses()
