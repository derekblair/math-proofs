import sys, networkx as nx, itertools, collections
exec(open('rules.py').read().split('pots=')[0])
ng=0; bad=0; tot=0; noinc=0
for line in sys.stdin:
    if not line.startswith('K23FREE'): continue
    G=nx.from_graph6_bytes(line.split()[1].encode()); d=dist(G); V=list(G); ng+=1
    Qs=q3m(G,d); tot+=len(Qs); b=[q for q in Qs if not q[3]]; bad+=len(b); noinc+=(len(Qs)==0)
    if b and bad<=3: print('NONCONV',line.split()[1],b[0])
print(ng,tot,bad,noinc)
