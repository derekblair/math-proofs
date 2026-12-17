#!/usr/bin/env python3
import itertools,sys
from collections import Counter
P=251
W=((0,)*7,(1,)*7,(3,5,11,17,37,67,101))
def decode(word,d):
    c=word>>(d-1)
    assert 0<=c<3
    r=[c]
    for j in range(d-2,-1,-1):
        c=(c+1+((word>>j)&1))%3
        r.append(c)
    return r
def coeff(word,d):
    x=[[int(i==j) for j in range(8)] for i in range(8)]
    a=[0]*8
    b=[0]*8
    for k,c in enumerate(decode(word,d)):
        if c==0: continue
        if k%2==0:
            dest=a if c==1 else b
            for i in range(8):
                dest[i]=(dest[i]+x[i][7])%P
            for j in range(7,0,-1):
                v=W[c][j-1]
                for i in range(j): x[i][j]=(x[i][j]+v*x[i][j-1])%P
        else:
            for j in range(1,8):
                v=W[c][j-1]
                for i in range(j): x[i][j]=(x[i][j]-v*x[i][j-1])%P
            dest=a if c==1 else b
            for i in range(8):
                dest[i]=(dest[i]-x[i][7])%P
    return tuple(tuple(r) for r in x),a,b
def main(d,path):
    counts=Counter(); forced=[]; pairs=0; groups=0
    for line in open(path):
        ids=list(map(int,line.split()))
        assert len(ids)>1 and sorted(set(ids))==ids
        rows=[coeff(i,d) for i in ids]; groups+=1
        for i,j in itertools.combinations(range(len(ids)),2):
            x,a,b=rows[i]; z,c,f=rows[j]
            assert x==z
            C=[(u-v)%P for u,v in zip(a,c)]
            D=[(u-v)%P for u,v in zip(b,f)]
            k=next((k for k,v in enumerate(D) if v),None)
            pairs+=1
            if k is None:
                if not any(C): forced.append((ids[i],ids[j]))
            else:
                r=(-C[k]*pow(D[k],-1,P))%P
                if all((u+r*v)%P==0 for u,v in zip(C,D)): counts[r]+=1
    print('depth',d,'groups',groups,'pairs',pairs,'forced',len(forced),'bad parameters',sorted(counts.items()))
    print('best',min(counts[r] for r in range(P)),[r for r in range(P) if counts[r]==0][:20])
    print('first forced',forced[:15])
    return groups,pairs,forced,counts
if __name__=='__main__':
    d=int(sys.argv[1]); g,p,f,b=main(d,sys.argv[2]); r=int(sys.argv[3]) if len(sys.argv)>3 else 21
    assert g==p==828 and b=={176:276,232:276,248:276}, (g,p,b)
    assert d==26 and 0<=r<P and not f and b[r]==0, (r,len(f),b[r])
    print('selected',r,'no lifted endpoint collisions')
