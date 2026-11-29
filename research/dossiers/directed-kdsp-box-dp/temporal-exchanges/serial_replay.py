from itertools import combinations
from sys import argv

def construction(k):
    steps=[]
    L=k**4+2
    for i,j in combinations(range(k),2):
        price=L**(k-i)*j
        steps.append((i,j,price,-price-1))
    return steps

def replay(k):
    S=construction(k)
    assert len(S)==k*(k-1)//2
    A=max(abs(x) for i,j,a,b in S for x in [a,b])
    huge=A*(len(S)+1)
    X=[[0 if i==h else huge for h in range(k)] for i in range(k)]
    for i,j,a,b in S:
        Y=[row[:] for row in X]
        for h in range(k):
            Y[i][h]=min(Y[i][h],X[j][h]+b)
            Y[j][h]=min(Y[j][h],X[i][h]+a)
        assert all(Y[h][h]==0 for h in range(k))
        assert all(Y[x][h]<=X[x][h] for x in range(k) for h in range(k))
        assert max(Y[j][h]-X[i][h] for h in range(k))+max(Y[i][h]-X[j][h] for h in range(k))<=-1
        X=Y
    return len(S)

if __name__=='__main__':
    for k in map(int,argv[1:] or ('2','3','4','8','16','32','50')):
        print(k,replay(k),'geometric transpositions, exact')
