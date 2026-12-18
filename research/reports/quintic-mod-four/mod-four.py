"""Literal exact checks for the 14-vertex mod-four obstruction."""
from collections import Counter
from itertools import combinations

P=set(range(5))
E={(i,j)for i in range(3)for j in range(3,7)}|{(3,6),(4,5),(5,6)}
SEAM=(0,1,3,2,4)
G=E|{(a+7,b+7)for a,b in E}|{(i,7+SEAM[i])for i in P}

def adj(n,edges):
    N=[set()for _ in range(n)]
    for a,b in edges:N[a].add(b);N[b].add(a)
    return N

def signatures():
    A=adj(7,E);t=Counter();q=Counter()
    for k in (1,2):
        for es in combinations(sorted(E),7-k):
            F=adj(7,es);ends={v for v in range(7)if len(F[v])==1}
            if len(ends)!=2*k or not ends<=P or any(len(F[v]) not in (1,2)for v in range(7)):continue
            remain=set(range(7));matching=[]
            while remain:
                h=min(remain);seen={h};todo=[h];remain.remove(h)
                for v in todo:
                    for w in F[v]&remain:
                        seen.add(w);todo.append(w);remain.remove(w)
                pair=tuple(sorted(seen&ends))
                if len(pair)!=2:break
                matching.append(pair)
            else:
                match=tuple(sorted(matching))
                if k==1:t[match[0]]+=1
                else:q[(P-ends).pop(),match]+=1
    ts=[t[i,j]for i,j in combinations(range(5),2)]
    qs=[]
    for j in range(5):
        a,*rest=sorted(P-{j});row=[]
        for b in rest:
            x,y=sorted(set(rest)-{b});row.append(q[j,((a,b),(x,y))])
        qs.append(row)
    return ts,qs,t,q

def literal_cycles(N):
    C=Counter();L=set(range(1,len(N)))
    def traverse(v,remaining,first,cross,omitted):
        if not remaining:
            if 0 in N[v] and first<v:
                if v>=7:cross+=1;omitted|=1
                C[cross,omitted]+=1
            return
        for w in N[v]&remaining:
            seam=(v<7)!=(w<7)
            traverse(w,remaining-{w},first,cross+seam,omitted|(
                (1<<min(v,w))if seam else 0))
    for w in N[0]:traverse(w,L-{w},w,int(w>=7),int(w>=7))
    return C

def main():
    ts,qs,t,q=signatures()
    assert ts==[16,16,20,20,16,20,20,20,20,12]
    assert qs==[[4,8,8]]*3+[[5,5,5]]*2
    N=adj(14,G);assert all(len(row)==5 for row in N)
    C=literal_cycles(N);assert sum(C.values())==4310
    counts={k:sum(z for (x,_),z in C.items() if x==k)for k in (2,4)}
    assert sum(counts.values())==4310
    checked=0
    for k in range(5):
        for deleted in combinations(range(14),k):
            R=set(range(14))-set(deleted);todo=[min(R)];R.remove(todo[0])
            for v in todo:
                for w in N[v]&R:todo.append(w);R.remove(w)
            assert not R
            checked+=1
    deletion=set(range(5))
    assert all(w in deletion or w<7 for v in (5,6)for w in N[v])
    a=[row[0]%2 for row in qs]
    assert sum(C.values())%4==2*(sum(a[i]*a[SEAM[i]]for i in P)%2)
    print("two-cross and four-cross literal counts:",counts)
    print("literal undirected Hamilton cycles:",sum(C.values()),
          "; connected under",checked,"vertex-deletion sets of size ≤4")
if __name__=='__main__':main()
