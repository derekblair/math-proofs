import contextlib,io
with contextlib.redirect_stdout(io.StringIO()):exec(open('literal.py').read())
from ast import literal_eval
T=[literal_eval(x) for x in open("CENSUS.log").read().splitlines()[-2:]]
def eid(i,j):return edges.index(tuple(sorted((i,j))))
n=4; ss={}; flux=[[] for _ in range(4)]
def compiletree(t,here,parent):
 global n
 if type(t)==int:
  e=eid(here,parent);flux[t].append(e)
  return f'(port {t} (f {e}))',f'(Flows.leaf {t} (f {e}))'
 assert here==n;n+=1
 z=[];c=[]
 for q in t:
  dest=q if type(q)==int else n
  c.append(eid(here,dest)); z.append(compiletree(q,dest,here))
 p=eid(here,parent)
 ss[here]=(p,c[0],c[1])
 return f'({z[0][0]} ^^^ {z[1][0]})',f'(Flows.fork {z[0][1]} {z[1][1]} (h {here}).1 (h {here}).2.1 (h {here}).2.2)'
x=compiletree(T[0],4,10);y=compiletree(T[1],10,4)
for k,j in enumerate(flux):ss[k]=tuple(j)
print('''import LiteralFour
namespace LiteralFour

abbrev E := Fin 21
abbrev V := Fin 14

def graphEdges : Array (V × V) := #[%s]
def stars : Array (E × E × E) := #[%s]

def proper (f : E → Color) : Prop := ∀ i : V,
  let (p,a,b) := stars[i.val]!
  f a ≠ f p ∧ f b ≠ f p ∧ f a ≠ f b

theorem port_three : ∀ (m : Fin 4) (p a b : Color),
    a ≠ p → b ≠ p → a ≠ b → (port m p ^^^ port m a ^^^ port m b) = 0 := by decide +kernel

theorem literal_graph_uncolorable : ¬ ∃ f : E → Color, proper f := by
  rintro ⟨f,h⟩
  let x := %s
  let y := %s
  have ha : Flows a (f 13) x := %s
  have hb : Flows b (f 13) y := %s
''' % (','.join(str(e) for e in edges),','.join(str(ss[i]) for i in range(14)),x[0],y[0],x[1],y[1]))
for i,j in enumerate(flux):print(f'  have z{i} := port_three {i} (f {j[0]}) (f {j[1]}) (f {j[2]}) (h {i}).1 (h {i}).2.1 (h {i}).2.2')
print('  have eq : x ^^^ y = 0 := calc')
print('    _ = '+' ^^^ '.join('('+' ^^^ '.join(f'port {i} (f {e})' for e in j)+')' for i,j in enumerate(flux))+' := by dsimp [x,y]; ac_rfl')
print('    _ = 0 := by rw [z0,z1,z2,z3]; decide')
print('  exact literal_no_flow ⟨f 13,x,ha,((BitVec.xor_eq_zero_iff.mp eq).symm ▸ hb)⟩')
print('#print axioms literal_graph_uncolorable\nend LiteralFour')
