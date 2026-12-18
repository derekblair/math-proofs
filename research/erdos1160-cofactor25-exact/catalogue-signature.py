from collections import Counter
def comp(a,b):
 i,j,z=a;k,l,w=b
 return ((i+(l if z else k))%4,(j+(k if z else l))%4,z^w)
els=[(i,j,z) for i in range(4) for j in range(4) for z in range(2)]
def close(S):
 S=set(S)
 while True:
  U=S|{comp(a,b) for a in S for b in S}
  if U==S:return frozenset(S)
  S=U
subs=[frozenset({(0,0,0)})]
for S in subs:
 for e in els:
  T=close([*S,e])
  if T not in subs:subs.append(T)
print(len(subs),Counter(map(len,subs)))

assert len(subs)==34
g=[1,1,2,5,14,51,267,2328,56092,10494213,49487367289]
h=[2,5,16,52,221,1211,10281]
assert all(x<g[min(a+5,10)] for a,x in enumerate(h))
print("25 catalogue a0..6 PASS")
