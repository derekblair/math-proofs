from pathlib import Path
expected = [1,24,341,2236,8308,18789,27881,28389,20688,11053,4433,1345,314,56,8,1]
def key(A,u,p=-1):
    return '('+''.join(sorted(key(A,w,u) for w in A[u] if w!=p))+')'
def center_key(A):
    left=set(range(18))
    while len(left)>2:
        left={u for u in left if sum(w in left for w in A[u])>1}
    return min(key(A,u) for u in left)
for L,n in enumerate(expected,2):
    seen=set()
    for row in Path(f'SK{L}.txt').read_text().splitlines():
        e=list(map(int,row.split()))
        assert len(e)==34
        A=[[] for _ in range(18)]
        for u,v in zip(e[::2],e[1::2]):
            assert 0<=u<v<18 and v not in A[u]
            A[u].append(v); A[v].append(u)
        q=[0]; visited={0}
        for u in q:
            for v in A[u]:
                if v not in visited: visited.add(v);q.append(v)
        assert len(visited)==18 and sum(len(a)==1 for a in A)==L
        k=center_key(A);assert k not in seen
        seen.add(k)
    assert len(seen)==n
    print(L,n,flush=True)
