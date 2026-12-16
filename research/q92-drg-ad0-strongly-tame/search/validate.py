import networkx as nx, itertools
from tame import check_graph
def kneser(n,k):
    V=list(itertools.combinations(range(n),k)); G=nx.Graph(); G.add_nodes_from(V)
    for a,b in itertools.combinations(V,2):
        if not set(a)&set(b): G.add_edge(a,b)
    return G
def circ(n,S): 
    G=nx.Graph(); G.add_nodes_from(range(n))
    for i in range(n):
        for s in S: G.add_edge(i,(i+s)%n)
    return G
def pancake(n):
    V=list(itertools.permutations(range(n))); G=nx.Graph(); G.add_nodes_from(V)
    for p in V:
        for i in range(2,n+1): G.add_edge(p, p[:i][::-1]+p[i:])
    return G
print('Petersen', check_graph(nx.petersen_graph())[:3])
b=check_graph(circ(12,[1,5])); print('C12(1,5) bad', len(b), b[:3])
b=check_graph(pancake(5)); print('pancake5 bad', len(b), b[:2])
for (n,k) in [(10,4),(12,5),(13,5)]:
    b=check_graph(kneser(n,k)); print(f'K({n},{k}) bad',len(b), b[:2])
print('dodecahedron', check_graph(nx.dodecahedral_graph())[:2])
