from itertools import combinations
p=(14,7,16,9,4,13,2,5,12,1,6,11,0,15,8,3,10)
n=len(p)
assert sorted(p)==list(range(n)) and all((a-b)%2==0 for a,b in enumerate(p))
assert all(max(p[i:j])-min(p[i:j])!=j-i-1 for i in range(n) for j in range(i+2,n+1) if j-i<n)
def deletes(S):
    R=[]
    S=sorted(S)
    for i in range(0,len(S),2):
        if S[i]+1!=S[i+1]: return None
        R.append(S[i])
    return R
def components(S):
    A=deletes(S); B=deletes(p[i] for i in S)
    if A is None or B is None:return None
    E=[[] for _ in range(2*n)]
    for i,j in ([(i,i+1) for i in range(n-1) if i not in A] +
                [(n+i,n+i+1) for i in range(n-1) if i not in B] +
                [(i,n+p[i]) for i in S]):
        E[i].append(j); E[j].append(i)
    rem=set(range(2*n)); ans=[]
    while rem:
        q=[rem.pop()]
        for x in q:
            for y in E[x]:
                if y in rem: q.append(y);rem.remove(y)
        ans.append(tuple(sorted(x for x in q if len(E[x])==1)))
    return ans
for h in range(0,n,2):
    ans=components(set(range(n))-{h})
    assert () in ans
    print(h,ans)
for k in range(2,n,2):
    for S in combinations(range(n),k):
        ans=components(S)
        if ans and () not in ans:
            print('actual alternate:',S,deletes(S),deletes(p[i] for i in S),ans)
            raise SystemExit
assert False
