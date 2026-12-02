"""Emit unchanged canonical type and exact witness data for the Lean value checker."""
from itertools import combinations
from vi5_one_anchor_balance_replay import T, adj, count, robust, assemble, getcl
from pathlib import Path
import sys
def emit(W,X):
    if any(len(T[i][1])>T[i][0] for i in W):
        V,E=assemble([T[i] for i in W])
        if not robust(V,E,0,marked=True):
            z=count(len(V),E)
            C=getcl(V,E)
            for i,j in combinations(V,2):
                if (i,j) in C or (j,i) in C:continue
                c=count(len(V),E+[(i,j)])
                if z<=3*c<=2*z:
                    yield W,i,j,z,c
                    break
            else:raise ValueError(W)
    for j,i in enumerate(X):
        yield from emit(W+[i],[k for k in X[j+1:] if k not in adj[i]])
rows=list(emit([],list(range(len(T)))))
assert len(rows)==799
def ls(s):return "["+", ".join(map(str,s))+"]"
types=",\n".join("  ⟨"+str(k)+", "+ls("("+str(a)+", "+str(b)+")" for a,b in H)+"⟩" for k,H in T)
out=(
"""import VI5BalanceCounts
namespace VI5Balance

def types : Array CType := #[
"""+types+"""
]

""")
for i in range(0,len(rows),32):
    out+="def rows"+str(i//32)+" : List Row := [\n"+",\n".join(
      "  ⟨"+ls(W)+", "+", ".join(map(str,(a,b,z,c)))+"⟩" for W,a,b,z,c in rows[i:i+32])+"\n]\n\n"
out+="def allRows : List Row := "+" ++ ".join("rows"+str(i//32) for i in range(0,len(rows),32))+"\nend VI5Balance\n"
target = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).with_name("VI5BalanceData.lean")
target.write_text(out)
