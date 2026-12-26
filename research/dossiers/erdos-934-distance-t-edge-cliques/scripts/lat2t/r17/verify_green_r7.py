import numpy as np, itertools, random
def nbw(adj,n,k):
    # brute force NB walk counts of length k
    W=np.zeros((n,n),dtype=np.int64)
    def rec(path):
        if len(path)==k+1: W[path[0],path[-1]]+=1; return
        for y in adj[path[-1]]:
            if len(path)>=2 and y==path[-2]: continue
            rec(path+[y])
    for s in range(n): rec([s])
    return W
fails=0;checks=0
random.seed(1)
for trial in range(40):
    n=random.randint(6,11); Dl=random.randint(3,5)
    adj=[set() for _ in range(n)]
    for _ in range(3*n):
        a,b=random.sample(range(n),2)
        if len(adj[a])<Dl and len(adj[b])<Dl: adj[a].add(b);adj[b].add(a)
    A=np.zeros((n,n),dtype=np.int64)
    for a in range(n):
        for b in adj[a]: A[a,b]=1
    D=np.diag(A.sum(1)); I=np.eye(n,dtype=np.int64); Lam=Dl*I-D
    K=7
    W=[I,A,A@A-D]
    for k in range(3,K+1): W.append(A@W[-1]-(D-I)@W[-2])
    q=[I,A,A@A-Dl*I]
    for k in range(3,K+1): q.append(A@q[-1]-(Dl-1)*q[-2])
    U=[I,A]
    for k in range(2,K+1): U.append(A@U[-1]-(Dl-1)*U[-2])
    for k in range(0,K+1):
        if k<=5:
            checks+=1; fails+= not np.array_equal(W[k],nbw(adj,n,k))
        if k>=2:
            G=-sum(U[j]@Lam@W[k-2-j] for j in range(k-1))
            checks+=1; fails+= not np.array_equal(q[k]-W[k],G)
print("checks",checks,"fails",fails)
# tree spectral bound for U_j
import networkx as nx
mx=0
for trial in range(200):
    Dl=random.randint(3,6); T=nx.random_labeled_tree(random.randint(5,60),seed=trial)
    if max(d for _,d in T.degree())>Dl: continue
    A=nx.to_numpy_array(T); n=len(A); I=np.eye(n)
    U=[I,A]
    for k in range(2,9): U.append(A@U[-1]-(Dl-1)*U[-2])
    for j in range(9):
        r=np.linalg.norm(U[j],2)/((j+1)*(Dl-1)**(j/2)); mx=max(mx,r)
print("max ratio ||U_j(A_T)||/((j+1)(D-1)^{j/2}) =",mx)
