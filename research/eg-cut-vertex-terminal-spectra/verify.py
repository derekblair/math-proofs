from collections import defaultdict
P=(('a','c','d','b'),('a','x','y','z','b'))
def graph(paths):
    G=defaultdict(set)
    for P in paths:
        for x,y in zip(P,P[1:]):
            G[x].add(y);G[y].add(x)
    return G
def cycles(G):
    C=set()
    def visit(p,s,x):
        for y in G[x]:
            if y==s and len(p)>=3:C.add((len(p),frozenset(frozenset(e) for e in zip(p,p[1:]+[s]))))
            elif y not in p:visit(p+[y],s,y)
    for x in G:visit([x],x,x)
    return sorted({n for n,_ in C})
def tagged(k,ident):
    def name(x):
        if x in ident:return x
        return '%d%s'%(k,x)
    return [list(map(name,p)) for p in P]
A=tagged(0,'')+[["0a","w","0b"]]
B=tagged(1,'')+[["1a","w","1b"]]
assert cycles(graph(A+B))==[5,6,7]
for t,spec in [(0,[6,7,8]),(1,[7,8,9]),(2,[7,8,9,10])]:
    ident=['ab','a',''][t]
    paths=tagged(0,ident)+tagged(1,ident)
    for x in 'ab':
        if x not in ident:paths.append(['0'+x,'1'+x])
    C=cycles(graph(paths))
    assert C==spec
    print('terminal glue offset',t,'exact skeleton cycle spectrum',C)
