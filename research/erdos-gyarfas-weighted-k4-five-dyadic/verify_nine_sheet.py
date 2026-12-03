"""Independently verify the nine-sheet counterexample by bounded-length DFS."""
from itertools import combinations

E=list(combinations(range(4),2))
W=(1,8,3,119,4,5)
H=((0,0),(0,0),(0,0),(0,1),(1,0),(2,0))
def fib(x,y): return 3*x+y
adj=[[] for _ in range(36)]
for (a,b),w,(u,v) in zip(E,W,H):
    for x in range(3):
        for y in range(3):
            s=9*a+fib(x,y); t=9*b+fib((x+u)%3,(y+v)%3)
            adj[s].append((t,w)); adj[t].append((s,w))
assert all(len(e)==3 for e in adj)
def length(c):
    return sum(W[E.index(tuple(sorted((a,b))))] for a,b in zip(c,c[1:]+c[:1]))
assert tuple(map(length,[(0,1,2),(0,1,3),(0,2,3),(1,2,3),(0,1,2,3),(0,1,3,2),(0,2,1,3)])) == (128,8,16,128,128,18,134)

def exists(target):
    calls=0
    def dfs(v,left,mask,depth):
        nonlocal calls
        calls+=1
        for u,w in adj[v]:
            if u==root:
                if depth>=3 and left==w:return True
            elif left>w and u//9>=root//9 and not mask>>u&1:
                if dfs(u,left-w,mask|(1<<u),depth+1):return True
        return False
    # A deck translation moves a vertex of minimal base index to its zero fiber.
    for root in range(0,36,9):
        if dfs(root,target,1<<root,1):return True,calls
    return False,calls

# Each simple lifted circuit has at most 36 edges, each of weight at most 119.
bound=36*max(W)
tested=[]
target=4
while target<=bound:
    possible,n=exists(target)
    assert not possible,target
    tested.append((target,n))
    target*=2
assert [t for t,_ in tested]==[4,8,16,32,64,128,256,512,1024,2048,4096]
print("Nine-sheet counterexample: no dyadic cycle; search calls by target:",tested)
