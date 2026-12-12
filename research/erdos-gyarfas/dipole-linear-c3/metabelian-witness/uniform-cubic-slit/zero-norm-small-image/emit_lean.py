import ast
import sys

log=sys.argv[1] if len(sys.argv)>1 else "VERIFY.log"
header="""import SlitGeometry
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Fin

open OrderTwoRecover
namespace OrderTwoSlit.SmallCubicModels

abbrev M2 := Fin 3 × Fin 3
abbrev M3 := Fin 3 × Fin 3 × Fin 3

def forward2 (a x : M2) : M2 := (x.1+a.1,x.2+x.1+a.2)
def reverse2 (a x : M2) : M2 := (x.1-a.1,x.2-a.2-(x.1-a.1))
def forward3 (s : Fin 3) (a x : M3) : M3 :=
 (x.1+a.1,x.2.1+a.2.1,x.2.2+s*x.1+(s+1)*x.2.1+a.2.2)
def reverse3 (s : Fin 3) (a x : M3) : M3 :=
 let u := x.1-a.1
 let v := x.2.1-a.2.1
 (u,v,x.2.2-a.2.2-s*u-(s+1)*v)

set_option maxHeartbeats 0
set_option maxRecDepth 4096
"""
print(header)
def point(x):
    return '('+', '.join(map(str,x))+')'
def node(v):
    return ('L ' if v[0]==0 else 'R ')+('false ' if v[1]==0 else 'true ')+point(v[2])
def edge(v,w,T,a,b):
    if v[0]==1:return f"(Edge.inv {edge(w,v,T,a,b)})"
    r=bool(v[1]); x=v[2]; y=w[2]
    if r!=bool(w[1]):
        assert not r and x==y
        return f"(Edge.cross0 {point(x)})"
    if x==y:return f"(Edge.idEdge {'true' if r else 'false'} {point(x)})"
    assert tuple((p+q)%3 for p,q in zip(T(x),(b if r else a)))==y
    return f"(Edge.marked{'1' if r else '0'} {point(x)})"

for line in open(log):
    fam,k,l,trace=line.strip().split(' ',3)
    k=int(k);vs=ast.literal_eval(trace)
    d=2 if fam=='line' else 3
    name=f"{fam}{k}"
    if d==2:
        a,b=(1,0),(2,k)
        T=lambda x:(x[0],(x[1]+x[0])%3)
    else:
        a,b=(1,0,0),(0,1,0)
        T=lambda x:(x[0],x[1],(x[2]+k*x[0]+(k+1)*x[1])%3)
    for m,t in (("a",a),("b",b)):
        how=f"{d} "+(f"{k} " if d==3 else "")+point(t)
        print(f"def {name}{m} : Rev M{d} :=")
        print(f" ⟨forward{how}, reverse{how}, by decide, by decide⟩")
    print(f"theorem {name}Cycle : HasCycle {name}a {name}b {l} := by")
    print("  refine ⟨"+node(vs[0])+", [")
    print("    "+",\n    ".join(node(v) for v in vs[1:])+"], rfl, ?_, ?_⟩")
    print("  · simp [Distinct, DistinctFrom, L, R]")
    E=[edge(x,y,T,a,b) for x,y in zip(vs,vs[1:]+vs[:1])]
    # Avoid inference of unknown affine Rev at the edge arguments.
    print(f"  · exact "+' '.join('(Walk.step '+e for e in E[:-1])+f' (Walk.edge {E[-1]})'+')'*(len(E)-1))
    print(f"#print axioms {name}Cycle\n")
print("end OrderTwoSlit.SmallCubicModels")
