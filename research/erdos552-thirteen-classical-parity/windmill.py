from itertools import combinations
E=list(combinations(range(5),2))
n=0
for F in combinations(E,6):
    N=[set()for i in range(5)]
    for u,v in F:N[u].add(v);N[v].add(u)
    if all(len(N[u]&N[v])<=1 for u,v in E):
        assert sorted(map(len,N))==[2,2,2,2,4]
        n+=1
assert n==15
print('five-point six-edge windmills',n)
