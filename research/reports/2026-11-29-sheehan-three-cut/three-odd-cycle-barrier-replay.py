"""Independent literal matching/edge-cut check for the three-cycle obstruction."""
from itertools import combinations
from collections import Counter
R=(7,14,11,1,3,8,5,13,10,0,12,4,2,6,9)
A=(0,1,2,3,4,12,11,14,7,6,9,8,5,13,10)
B5=(tuple(range(0,5)),tuple(range(5,10)),tuple(range(10,15)))

def E(c):return {frozenset((x,y)) for x,y in zip(c,c[1:]+c[:1])}

def components(V,edges):
    adj={x:set() for x in V}
    for edge in edges:
        a,b=edge
        if a in adj and b in adj:adj[a].add(b);adj[b].add(a)
    unseen=set(V)
    out=[]
    while unseen:
        x=next(iter(unseen));U={x};todo=[x]
        while todo:
            for y in adj[todo.pop()]-U:U.add(y);todo.append(y)
        unseen-=U;out.append(U)
    return out

def main():
    V=set(range(15))
    red=E(R);blue=set().union(*(E(c) for c in B5))
    assert len(red)==len(blue)==15 and not red&blue
    assert set(R)==set(A)==V and len(A)==15 and E(A)<=red|blue and E(A)!=red
    cnt=Counter()
    for x in range(15):
        for h in range(1,16):
            P=set((R+R)[x:x+h])
            K=components(P,blue)
            assert len(P)==h and any(len(C)%2 for C in K)
            cnt[h]+=1
    for e,f in combinations(red|blue,2):
        assert len(components(V,(red|blue)-{e,f}))==1
    print(sum(cnt.values()),'cyclic intervals;',435,'edge pairs; explicit second Hamilton cycle')
if __name__=='__main__':main()
