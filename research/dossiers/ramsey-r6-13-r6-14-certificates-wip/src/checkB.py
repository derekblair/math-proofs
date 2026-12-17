# [HP] independent checker B: networkx Bron-Kerbosch (find_cliques) max clique of red and blue graphs.
# usage: checkB.py redfile s t   -> PASS iff omega(red)<s and omega(blue)<t, with blue = complement.
import sys, networkx as nx, time
f=open(sys.argv[1]); n=int(f.readline()); rows=[f.readline().strip() for _ in range(n)]
s,t=int(sys.argv[2]),int(sys.argv[3])
assert all(len(r)==n for r in rows) and all(rows[i][i]=='0' for i in range(n))
assert all(rows[i][j]==rows[j][i] for i in range(n) for j in range(n))
R=nx.Graph(); R.add_nodes_from(range(n)); R.add_edges_from((i,j) for i in range(n) for j in range(i+1,n) if rows[i][j]=='1')
B=nx.complement(R)
t0=time.time(); wr=max(len(c) for c in nx.find_cliques(R)); wb=max(len(c) for c in nx.find_cliques(B))
print(f"n={n} omega_red={wr} omega_blue={wb} ({time.time()-t0:.0f}s):", "PASS" if wr<s and wb<t else "FAIL")
