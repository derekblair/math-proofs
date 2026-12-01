from weld_crossing import cut_crossing
def graph(E):
 g={}
 for a,b in E:g.setdefault(a,set()).add(b);g.setdefault(b,set()).add(a)
 return g
g=graph(((15,30),(30,17),(16,31),(31,18)))
cross=(15,16,17,18)
near=(15,17,16,18)
x=cut_crossing(g,cross);assert x is not None and set(x)=={15,16,17,18,30,31}
assert cut_crossing(g,near) is None
h=graph(((15,30),(30,17),(16,31),(31,17)))
assert cut_crossing(h,cross) is None
print('crossing',cross,x)
print('noncrossing',near,None)
print('shared endpoint control',None)
