from collections import Counter
from itertools import product,pairwise

def norm(u,v): return (min(u,v),max(u,v))
def edge(f): return {norm(u,v) for u,v in pairwise(f+f[:1])}
def intersection(f,g):
    c=sorted(set(f)&set(g))
    return not c or len(c)==2 and tuple(c) in edge(f) and tuple(c) in edge(g)
def extend(fs,head,k):
    old=sorted(set().union(*map(set,fs))-set(head))
    for w in product(*[old+[100+i] for i in range(k)]):
        f=head+w
        if len(set(f))==len(f) and all(intersection(f,g) for g in fs):
            yield f
def good(fs):
    nbr={i:set() for f in fs for i in f}
    for f in fs:
        for u,v in edge(f):
            nbr[u].add(v); nbr[v].add(u)
    if any(len(s)>3 for s in nbr.values()): return False
    for target in (3,4,8,16):
        for u in nbr:
            stack=[(u,)]
            while stack:
                w=stack.pop()
                if len(w)==target:
                    if u in nbr[w[-1]]: return False
                else:
                    stack.extend(w+(v,) for v in nbr[w[-1]] if v>u and v not in w)
    return True
A=(0,1,2,3,4,5); B=(1,0,6,7,8,9)
def relabel(fs):
    label={}
    return tuple(tuple(label.setdefault(v,len(label)) for v in f) for f in fs)
S=Counter()
for C in extend((A,B),(2,3),4):
    if not good((A,B,C)):continue
    S['C']+=1
    abc=relabel((A,B,C))
    for P in extend(abc,(5,0,6),2):
        if not good(abc+(P,)):continue
        S['P']+=1
        abcp=relabel(abc+(P,))
        for Q in extend(abcp,(4,3,abcp[2][2]),2):
            if set(Q)&set(abcp[3]):continue
            S['Gate']+=1
            if good(abcp+(Q,)):S['Q']+=1
print(S)
assert S==Counter(C=9,P=2,Gate=6)
