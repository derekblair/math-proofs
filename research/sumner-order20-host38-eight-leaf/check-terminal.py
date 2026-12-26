import json, pathlib, sys
rows = pathlib.Path(sys.argv[1]).read_text().splitlines()
base, w7, w8, last = list(map(json.loads, rows[:4]))
assert base == dict(all=22416,direct=16415,hist={"4":4541,"5":60,"6":1356},checks=165632,remaining=44)
assert w7 == dict(width=7,closed=19,successfulChecks=25517,remaining=25)
assert w8 == dict(width=8,closed=24,successfulChecks=602304,remaining=1)
A, = last["unresolvedTrees"]
assert len(A) == 20
for i, nr in enumerate(A):
    assert len(set(j for j,s in nr)) == len(nr)
    for j,s in nr:
        assert i != j and s in (-1,1) and [i,-s] in A[j]
    assert len(set(s for j,s in nr)) == 1
core = {i for i,nr in enumerate(A) if len(nr)>1}
assert len(core) == 12 and sum(map(len,A)) == 38
adj = {i:[j for j,s in A[i] if j in core] for i in core}
x, = [i for i in core if len(adj[i])==1 and A[i][0][1]==1]
path=[x]
while len(path)<12:
    n, = [j for j in adj[path[-1]] if j not in path]
    path.append(n)
assert set(path)==core and sorted(map(len,adj.values()))==[1,1]+[2]*10
assert all(A[v][0][1] == (-1)**i for i,v in enumerate(path))
assert len(A[path[0]]) == len(A[path[-1]]) == 5
assert all(len(A[i])==2 for i in path[1:-1])
def job(root, banned):
    vertices={root}
    stack=[root]
    while stack:
        u=stack.pop()
        for v,_ in A[u]:
            if v!=banned and v not in vertices:
                vertices.add(v); stack.append(v)
    n=len(vertices)
    leaves=sum(sum(v in vertices for v,_ in A[u])==1 for u in vertices)
    if n==12:
        assert leaves<=5
        return n,20,leaves
    return n,{6:10,7:12,13:24}[n],leaves
hot=[]
for i in [2,3,8,9]:
    p=path[i]
    jobs=sorted((job(path[i-1],p),job(path[i+1],p)),key=lambda j:j[1]-j[0],reverse=True)
    needed=max(jobs[0][1],jobs[0][0]+jobs[1][1])
    assert needed==24
    hot.append(A[p][0][1])
    print(i,jobs,needed)
assert set(hot)=={-1,1}
print("Independent terminal and 24-seat stake matched",path)
