import URMSequentialBits

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential
open Routing
variable {α : Type} {n m j d : ℕ}

structure Scan (n m : ℕ) where
  out : Output (Cell n m)
  reads : ℕ

/-- Visit every record from the head, applying its switch on return.
The recursive argument is the unread suffix, never an address. -/
def sweep (p : Layout α d) (offer : α → Cell n m) (base : Cell n m) :
    (k : ℕ) → Bus k → List Bool → Scan n m
  | 0, _, _ => ⟨⟨base,0⟩,0⟩
  | k+1, a, s =>
    let x := fetch p s
    let z := sweep p offer base k (fun i => a i.succ) x.rest
    let y := blend (a 0) (offer x.value) z.out.value
    ⟨⟨y.value,z.out.gates+y.gates⟩,x.reads+z.reads⟩

theorem sweep_spec (p : Layout α d) (offer : α → Cell n m) (base : Cell n m)
    (k : ℕ) (a : Bus k) (xs : Fin k → α) :
    sweep p offer base k a (frames p xs) =
      ⟨route base k a (fun i => offer (xs i)),k*d⟩ := by
  induction k with
  | zero => simp only [sweep,route,zero_mul]
  | succ k ih =>
    rw [frames_cons,sweep,fetch_record]
    simp only [ih,route,Nat.succ_mul,add_comm d (k*d)]

def bankSize (n m : ℕ) := m * (2+(n+1))

def plug (b s : List Bool) (x : PinWord n m j) : Scan n m :=
  let e := sweep (socketLayout n)
    (fun u => ⟨u.allowed,⟨u.weight,x.base.data.residue⟩⟩) x.base m x.edges b
  let z := sweep (cellLayout n m) id e.out.value j x.regs s
  ⟨⟨z.out.value,e.out.gates+z.out.gates⟩,e.reads+z.reads⟩

theorem plug_spec (b : Bank n m) (s : Store n m j) (x : PinWord n m j) :
    plug (frames (socketLayout n) b) (frames (cellLayout n m) s) x =
      ⟨connect b s x,bankSize n m + j*cellBits n m⟩ := by
  simp only [plug,sweep_spec,connect,bankSize,id]

def bypassScan (b : List Bool) (x : PinWord n m j) : Scan n m :=
  let z := sweep (socketLayout n) (fun u => ⟨u.required,x.base.data⟩) x.base m x.edges b
  ⟨⟨⟨Bool.xor z.out.value.live true,z.out.value.data⟩,z.out.gates+1⟩,z.reads⟩

theorem bypassScan_spec (b : Bank n m) (x : PinWord n m j) :
    bypassScan (frames (socketLayout n) b) x = ⟨bypass b x,bankSize n m⟩ := by
  simp only [bypassScan,sweep_spec,bypass,bankSize]

/-- The third bank pass reuses the left selectors with the required
bits. Both arithmetic alternatives run even for a skip. -/
def issueBlock (b s : List Bool) (w : Block n m j) : Scan n m :=
  let x := plug b s w.left
  let y := plug b s w.right
  let p := product x.out.value y.out.value
  let q := compete x.out.value y.out.value
  let u := blend w.alt q.value p.value
  let v := bypassScan b w.left
  let z := blend w.skip v.out.value u.value
  ⟨⟨z.value,x.out.gates+y.out.gates+p.gates+q.gates+u.gates+v.out.gates+z.gates⟩,
    x.reads+y.reads+v.reads⟩

theorem issueBlock_spec (b : Bank n m) (s : Store n m j) (w : Block n m j) :
    issueBlock (frames (socketLayout n) b) (frames (cellLayout n m) s) w =
      ⟨dispatch b s w,3*bankSize n m + 2*j*cellBits n m⟩ := by
  have eq (a c : ℕ) : a+j*c+(a+j*c)+a = 3*a+2*j*c := by ring
  simp only [issueBlock,plug_spec,bypassScan_spec,dispatch,eq]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.sweep_spec
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.plug_spec
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.bypassScan_spec
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.issueBlock_spec
