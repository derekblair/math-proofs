from itertools import combinations, permutations
from random import Random

def mul(A,B):
    return [[sum(x*y for x,y in zip(row,col)) for col in zip(*B)] for row in A]
def tr(A): return sum(row[i] for i,row in enumerate(A))
def tp(A): return list(map(list,zip(*A)))
def add(A,B): return [[x+y for x,y in zip(a,b)] for a,b in zip(A,B)]
def dot(A,B): return sum(x*y for a,b in zip(A,B) for x,y in zip(a,b))
def one(B,C,labels):
    k,n=len(C),len(C[0]); E=[[x-y for x,y in zip(b,C[i])] for b,i in zip(B,labels)]
    d=list(map(sum,B))
    def pieces(w,diag=None):
        group=[sum(q for i,q in zip(labels,w) if i==j) for j in range(k)]
        def eweighted(i,j):
            return sum(q*row[j] for a,q,row in zip(labels,w,E) if a==i)
        F=[[C[i][j] for i in range(k)]+[eweighted(i,j) for i in range(k)] for j in range(n)]
        M=[[int(i==j and i<k)*group[i%k]+int((i<k)!=(j<k) and i%k==j%k) for j in range(2*k)] for i in range(2*k)]
        S=mul(tp(E),[[q*x for x in row] for q,row in zip(w,E)])
        if diag is not None:
            for j,x in enumerate(diag): S[j][j]-=x
        return F,M,S
    F,M,H=pieces([1]*len(B),list(map(sum,tp(B))))
    G,N,J=pieces([x-2 for x in d])
    HF=mul(H,F); FM=mul(F,M)
    small=mul(tp(F),FM)
    diag=sum(H[i][i]**3 for i in range(n))+3*sum(H[i][i]*(H[i][j]**2) for i in range(n) for j in range(n) if i!=j)
    off=6*sum(H[i][j]*H[i][h]*H[j][h] for i,j,h in combinations(range(n),3))
    T=diag+off+3*tr(mul(M,mul(tp(HF),HF)))+3*tr(mul(mul(M,small),mul(tp(F),HF)))+tr(mul(mul(small,small),small))
    Q=dot(H,J)+tr(mul(M,mul(tp(F),mul(J,F))))+tr(mul(N,mul(tp(G),mul(H,G))))
    Z=mul(tp(F),G); Q+=tr(mul(mul(mul(M,Z),N),tp(Z)))
    K=mul(tp(B),B); K0=[[x if i!=j else 0 for j,x in enumerate(row)] for i,row in enumerate(K)]
    KW=mul(tp(B),[[(q-2)*x for x in row] for q,row in zip(d,B)])
    assert K0==add(H,mul(FM,tp(F)))
    assert KW==add(J,mul(mul(G,N),tp(G)))
    assert T==tr(mul(mul(K0,K0),K0)) and Q==dot(K0,KW)
    val=T-3*Q+2*sum(q*(q-1)*(q-2) for q in d)
    assert val%6==0
    return val//6

def literal(B):
    result=0
    for a,b,c in combinations(range(len(B[0])),3):
        X=[{u for u,row in enumerate(B) if row[i] and row[j]} for i,j in [(a,b),(b,c),(c,a)]]
        result+=sum(len({i,j,k})==3 for i in X[0] for j in X[1] for k in X[2])
    return result

def main():
    rng=Random(155181); count=0
    for mask in range(1<<12):
        B=[[(mask>>(4*i+j))&1 for j in range(4)] for i in range(3)]
        C=[[1,0,1,0],[0,1,1,1]]
        assert one(B,C,[0,1,0])==literal(B); count+=1
    for _ in range(200):
        p,n,k=(rng.randrange(2,10),rng.randrange(3,10),rng.randrange(1,5))
        C=[[rng.randrange(2) for j in range(n)] for i in range(k)]
        labels=[rng.randrange(k) for i in range(p)]
        B=[C[i][:] for i in labels]
        for row in B:
            for j in rng.sample(range(n),rng.randrange(min(n,4)+1)): row[j]^=1
        assert one(B,C,labels)==literal(B); count+=1
    reductions=0
    for _ in range(150):
        n,t=rng.randrange(2,10),rng.randrange(1,5)
        edges=[(i,j) for i,j in combinations(range(n),2) if rng.randrange(2)]
        if not edges: continue
        B=[[1]*t+[int(i in e) for i in range(n)] for e in edges]
        M=len(edges); deg=[sum(i in e for e in edges) for i in range(n)]
        exceptional=(t*(t-1)*(t-2)//6)*M*(M-1)*(M-2)
        exceptional+=(t*(t-1)//2)*sum(d*(d-1)*(M-2) for d in deg)
        exceptional+=t*sum((deg[i]-1)*(deg[j]-1) for i,j in edges)
        X=set(edges)
        triangles=sum({(i,j),(i,k),(j,k)}<=X for i,j,k in combinations(range(n),3))
        assert one(B,[[1]*t+[0]*n],[0]*M)-exceptional==triangles
        reductions+=1
    print('PASS radius-two triangle reduction:',reductions)
    print('PASS exact decomposed trace and collision terms versus full Gram and literal distinct C6:',count)
if __name__=='__main__': main()
