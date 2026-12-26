import URMSequentialProbe

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential
open Routing
variable {m : ℕ}

/-- One full probe is charged per position, including positions
whose branch was already fixed by an earlier mask. -/
def down (p : Test m) : List (Fin m) → Bus m → Bus m → Bus (m+1) → Measured (Bus m)
  | [], q, _, _ => ⟨⟨q,0⟩,0,0⟩
  | i::es, q, d, x =>
    let a := p q (patchBit i false d)
    let b := balance x a.out.value
    let s := turn i b.value.2 q d
    let z := down p es s.value.1 s.value.2 b.value.1
    ⟨⟨z.out.value,a.out.gates+b.gates+s.gates+z.out.gates⟩,
      a.reads+z.reads,a.writes+z.writes⟩

def up (p : Test m) : List (Fin m) → Bus m → Bus m → Bus m → Measured (Bus (m+1))
  | [], _, _, _ => ⟨⟨zero (m+1),0⟩,0,0⟩
  | i::es, q, d, x =>
    let a := p q (patchBit i false d)
    let s := turn i (x i) q d
    let b := up p es s.value.1 s.value.2 x
    let z := offset (x i) a.out.value b.out.value
    ⟨⟨z.value,a.out.gates+s.gates+b.out.gates+z.gates⟩,
      a.reads+b.reads,a.writes+b.writes⟩

variable {p : Test m} {f : Probe m} {a b : ℕ}

theorem down_spec (h : Prices p f a b) (es : List (Fin m)) (q d : Bus m) (x : Bus (m+1)) :
    down p es q d x = ⟨descend f es q d x,es.length*a,es.length*b⟩ := by
  unfold Prices at h
  induction es generalizing q d x with
  | nil => simp only [down,descend,List.length_nil,zero_mul]
  | cons i es ih =>
    simp only [down,descend,h,ih,List.length_cons,Nat.succ_mul,
      add_comm a (es.length*a),add_comm b (es.length*b)]

theorem up_spec (h : Prices p f a b) (es : List (Fin m)) (q d x : Bus m) :
    up p es q d x = ⟨ascend f es q d x,es.length*a,es.length*b⟩ := by
  unfold Prices at h
  induction es generalizing q d with
  | nil => simp only [up,ascend,List.length_nil,zero_mul]
  | cons i es ih =>
    simp only [up,ascend,h,ih,List.length_cons,Nat.succ_mul,
      add_comm a (es.length*a),add_comm b (es.length*b)]

structure Maps (m : ℕ) where
  unrank : Bus (m+1) → Measured (Bus m)
  rank : Bus m → Measured (Bus (m+1))

def Maps.project (u : Maps m) : Indexer m :=
  ⟨fun i => (u.unrank i).out,fun x => (u.rank x).out⟩

def start {α : Type} {n : ℕ} (y : Result n m) (v : Measured α) : Measured α :=
  ⟨⟨v.out.value,y.out.gates+v.out.gates⟩,y.reads+v.reads,y.writes+v.writes⟩

def maps (n m r : ℕ) (t b : List Bool) (k : Bus (m+1)) (es : List (Fin m))
    (q d : Bus m) : Maps m :=
  let y := evaluate n m r t b
  let test := query n m r t b y.out.value.data.objective k
  ⟨fun i => start y (down test es q d i),fun x => start y (up test es q d x)⟩

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.down_spec
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.up_spec
