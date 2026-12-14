from itertools import combinations
baseE=((0,1),(0,2),(1,2),(3,4),(3,5),(4,5),(0,3),(1,6),(4,6))
# supermark ports, 2 and 5 marked, 6 ordinary. The internal exceptional
# triangle joins marked ports 2--9, 5--14, 12--14.
D=baseE+tuple((a+7,b+7) for a,b in baseE)+((2,9),(5,14),(12,14))
V=range(15)
T=(6,13,14)
G={v:{b for a,b in D if a==v}|{a for a,b in D if b==v} for v in V}
def L(u,v,used=()):
  if u==v:return {0}
  return {k+1 for w in G[u] if w not in (*used,u) for k in L(w,v,(*used,u))}
for a,b in combinations(T,2):print(a,b,sorted(L(a,b)))
cycles=set()
for a,b in D:
 G[a].remove(b);G[b].remove(a)
 cycles|={l+1 for l in L(a,b)}
 G[a].add(b);G[b].add(a)
print('internal cycles',sorted(cycles))

assert {p:L(*p) for p in combinations(T,2)} == {
 (6,13):set(range(5,15)), (6,14):set(range(3,15)), (13,14):set(range(3,15))}
assert cycles=={3,5,6,7,*range(9,16)}

from itertools import combinations_with_replacement
types=((0,0),(1,2),(2,6),(3,6),(3,14),(5,14))
six_exceptions=[]
short_by_size=[]
for d in range(3,11):
  checked=0
  counts=[0,0,0]
  for labels in combinations_with_replacement(range(6),d):
    if labels[-1]<4:continue
    checked+=1
    lo=d+sum(types[x][0] for x in labels)
    hi=d+sum(types[x][1] for x in labels)
    low=any(lo<=p<=hi for p in (16,32))
    if d<=5:assert low
    if d==6 and not low:six_exceptions.append(''.join(map(str,labels)))
    terminal=low or lo<=64<=hi
    if d<=6 or 4 in labels:assert terminal,(d,labels,lo,hi)
    if low:counts[0]+=1
    elif terminal:counts[1]+=1
    else:counts[2]+=1
  print('length',d,'count by needed power (<=32,64,none)',checked,*counts)
assert six_exceptions==['255555','355555','455555','555555']
print('length-six multisets needing 64',six_exceptions)
# Exact ring bounds from disjoint routes and the six external edges.
assert (6+6*5,6+6*14)==(36,90)
print('six-gadget ring external interval',36,90)
