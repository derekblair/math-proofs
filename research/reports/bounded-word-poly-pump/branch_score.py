"""A max-plus log-ambiguity surrogate, checked against literal accepting runs."""
from collections import defaultdict
from itertools import product
from math import comb
from random import Random

def literal_edges(A,w,s,F):
    d=len(A[0])
    def walks(p,word):
        if not word:yield (p,);return
        for q in range(d):
            if A[word[0]][p][q]:
                for path in walks(q,word[1:]):yield (p,)+path
    return [P for P in walks(s,w)if P[-1]in F]

def exact_segments(A,w):
    d=len(A[0]); n=len(w)
    M=[[[[0]*d for _ in range(d)]for _ in range(n+1)]for _ in range(n+1)]
    for i in range(n+1):
        for p in range(d):M[i][i][p][p]=1
        for j in range(i,n):
            for p in range(d):
                for q in range(d):
                    for t in range(d):
                        M[i][j+1][p][t]+=M[i][j][p][q]*A[w[j]][q][t]
    return M

def literal_score(paths,M):
    v=-1
    for P in paths:
        h=[0]*len(P)
        for j in range(1,len(P)):
            h[j]=max([h[j-1]]+[h[i]+1 for i in range(j)if M[i][j][P[i]][P[j]]>=2])
        v=max(v,h[-1])
    return v

def transitions(A):
    d=len(A[0]);N=[]
    # mode 0: current single run. mode 1: paired interval, flag remembers divergence.
    st=[(0,p)for p in range(d)]+[(1,p,q,e)for p in range(d)for q in range(d)for e in (0,1)]
    for U in A:
        adj=[list(i for i,b in enumerate(row)if b)for row in U];T={}
        for z in st:
            step=set()
            if z[0]==0:
                p=z[1]
                for u in adj[p]:
                    step.add(((0,u),0))
                    for v in adj[p]:step.add(((1,u,v,int(u!=v)),0))
            else:
                _,p,q,e=z
                for u,v in product(adj[p],adj[q]):
                    bit=int(e or u!=v)
                    step.add(((1,u,v,bit),0))
                    if u==v and bit:step.add(((0,u),1))
            T[z]=tuple(step)
        N.append(T)
    return N

def max_plus(E,w,s,F):
    scores={(0,s):0}
    for a in w:
        B={}
        for p,z in scores.items():
            for q,k in E[a][p]:B[q]=max(B.get(q,-1),z+k)
        scores=B
    return max((x for p,x in scores.items()if p[0]==0 and p[1]in F),default=-1)

def records(paths,M,d,n,q):
    tallies=defaultdict(int)
    for P in paths:
        cuts=[];i=0
        for j in range(1,n+1):
            if M[i][j][P[i]][P[j]]>=2:cuts.append((j,P[j]));i=j
        assert len(cuts)<=q
        tallies[tuple(cuts),P[-1]]+=1
    for (cuts,_),z in tallies.items():assert z<=d**len(cuts)
    assert len(paths)<=d*sum(comb(n,j)*d**(2*j)for j in range(q+1))

def main():
    rng=Random(9123);checked=accepted=0
    for k in range(250):
        d=rng.randrange(1,5)
        A=tuple(tuple(tuple(rng.choice((0,0,1))for _ in range(d))for _ in range(d))
                for _ in range(2));s=rng.randrange(d);F={i for i in range(d)if rng.randrange(2)}
        E=transitions(A)
        for n in range(7):
            for w in product(range(2),repeat=n):
                paths=literal_edges(A,w,s,F);M=exact_segments(A,w)
                q=literal_score(paths,M)
                assert max_plus(E,w,s,F)==q
                if paths:
                    assert 2**q<=len(paths)
                    records(paths,M,d,n,q);accepted+=1
                checked+=1
    print(checked,"literal words, max-plus scores and exact runs;",accepted,
          "accepted words with a greedy-record multiplicity audit")
if __name__=="__main__":main()
