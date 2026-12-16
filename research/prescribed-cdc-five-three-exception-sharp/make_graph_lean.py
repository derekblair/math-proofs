import contextlib,io
with contextlib.redirect_stdout(io.StringIO()):exec(open('literal.py').read().split('# Gray-code')[0])
def eid(i,j):return edges.index(tuple(sorted((i,j))))
n=5; ss={}; flux=[[] for _ in range(5)]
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
stemA,stemB=5,14
stem=eid(stemA,stemB)
x=compiletree(T[0],stemA,stemB);y=compiletree(T[1],stemB,stemA)
for k,j in enumerate(flux):ss[k]=tuple(j)
def leanlist(seq):return '['+','.join(map(str,seq))+']'
print('''import LiteralThree
namespace LiteralThree

abbrev E := Fin 33
abbrev V := Fin 21

def graphEdges : Array (V × V) := #[%s]
def stars : Array (List E) := #[%s]

def encode (c : Color) : BitVec 2 := BitVec.ofNat 2 (c.val+1)

def scalar : List Color → BitVec 2
  | [] => 0
  | c::cs => encode c ^^^ scalar cs

def liftPort (m : Fin 5) (x : BitVec 2) : BitVec 10 :=
  x.setWidth 10 <<< (2*m.val)

def packed (m : Fin 5) : List Color → BitVec 10
  | [] => 0
  | c::cs => port m c ^^^ packed m cs

theorem port_eq_lift : ∀ (m : Fin 5) (c : Color), port m c = liftPort m (encode c) := by decide +kernel

theorem packed_eq (m : Fin 5) (cs : List Color) : packed m cs = liftPort m (scalar cs) := by
  induction cs with
  | nil => simp [packed, scalar, liftPort]
  | cons c cs ih =>
    rw [packed, port_eq_lift, ih, scalar]
    simp [liftPort, BitVec.shiftLeft_xor_distrib]

theorem packed_zero (m : Fin 5) {cs : List Color} (h : scalar cs = 0) : packed m cs = 0 := by
  simp [packed_eq,h,liftPort]

def balanced (f : E → Color) : Prop := ∀ i : V, scalar ((stars[i.val]!).map f) = 0

theorem three_distinct : ∀ (p a b : Color), scalar [p,a,b] = 0 → a ≠ p ∧ b ≠ p ∧ a ≠ b := by
  decide +kernel

theorem literal_graph_noflow : ¬ ∃ f : E → Color, balanced f := by
  rintro ⟨f,hf⟩
''' % (','.join(str(e) for e in edges),','.join(leanlist(ss[i]) for i in range(nxt))))
for v in range(5,nxt):
 p,a,b=ss[v]
 print(f'  have h{v} := three_distinct (f {p}) (f {a}) (f {b}) (hf {v})')
X=x[1];Y=y[1]
import re
for v in range(5,nxt):
 X=X.replace(f'(h {v})',f'h{v}')
 Y=Y.replace(f'(h {v})',f'h{v}')
print(f'  let x := {x[0]}\n  let y := {y[0]}')
print(f'  have ha : Flows a (f {stem}) x := {X}')
print(f'  have hb : Flows b (f {stem}) y := {Y}')
for i,j in enumerate(flux):
 print(f'  have z{i} := packed_zero {i} (cs := '+leanlist([f'f {e}' for e in j])+f') (hf {i})')
print('  have eq : x ^^^ y = 0 := calc')
print('    _ = '+' ^^^ '.join(f'(packed {i} '+leanlist([f'f {e}' for e in j])+')' for i,j in enumerate(flux))+' := by dsimp [x,y,packed]; simp only [BitVec.xor_zero]; ac_rfl')
print('    _ = 0 := by rw [z0,z1,z2,z3,z4]; decide')
print(f'  exact literal_no_flow ⟨f {stem},x,ha,((BitVec.xor_eq_zero_iff.mp eq).symm ▸ hb)⟩')
print('#print axioms literal_graph_noflow\nend LiteralThree')
