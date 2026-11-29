from itertools import combinations

def rank(M,q):
    if not M: return 0
    M=[list(row) for row in M]
    k=0
    for i in range(len(M[0])):
        r=next((j for j in range(k,len(M)) if M[j][i]%q),None)
        if r is None: continue
        M[k],M[r]=M[r],M[k]
        z=pow(M[k][i],-1,q)
        M[k]=[(a*z)%q for a in M[k]]
        for j in range(k+1,len(M)):
            z=M[j][i]
            M[j]=[(a-z*b)%q for a,b in zip(M[j],M[k])]
        k+=1
    return k

q=17
profiles=views=0
for n in range(1,8):
  for b in range(n):
    m=n-b
    for t in range(b+1,n+1):
      d=t-b
      K=[tuple(pow(a,i,q) for i in range(t))+(0,)*d for a in range(n)]
      S=[(0,)*t+tuple(int(j==i) for j in range(d)) for i in range(d)]
      X=[tuple(int(j==b+i) for j in range(t))+S[i][t:] for i in range(d)]
      assert rank(K,q)==t
      for C in combinations(range(n),b):
        P=[K[i] for i in C]
        cond=[rank(P+[K[i]],q)-rank(P,q) for i in range(n) if i not in C]
        assert sum(cond)-(rank(K,q)-rank(P,q))==m-d
        assert rank(X+P+S,q)==rank(X+P,q)+d # privacy
        assert rank(X+P,q)-rank(P,q)==d # exact public conditional cost
        views+=1
      for R in combinations(range(n),t):
        P=[K[i] for i in R]
        assert rank(X+P+S,q)==rank(X+P,q) # full recovery
      for independent in range(4):
        for correlated in range(4):
          L=d*(independent+correlated)
          R=independent+correlated
          gamma=correlated*(m-d)
          public=independent*m+correlated*d
          joint=independent*n+correlated*t
          assert public==max(L,m*R-gamma)
          assert joint==b*R+public
          profiles+=1
print(f"{profiles} mixed endpoint resource profiles; {views} exact conditional privacy views")
