import MathProofs.DyadicRank.CachedStrip

/-! Serialize one integer board per directed cut. The builder threads
a single prime list through every merge. Its counters cover selection,
the final overlap rectangle and the working array payloads. -/
noncomputable section
namespace DyadicRank.Cache
open Arena Route
variable {n : ℕ}

def Forest : ℕ → List (Fin n) → Type
  | 0, _ => Unit
  | d+1, vs => Forest d (left vs) × Forest d (right vs) ×
      Board n (left vs).toFinset × Board n (right vs).toFinset

structure Trace (n : ℕ) (d : ℕ) (vs : List (Fin n)) where
  saved : Forest d vs
  bill : Bill
  slots : ℕ

def prepare (ps : List ℕ) (h : Heap n) : (d : ℕ) → (vs : List (Fin n)) → ℕ → Trace n d vs
  | 0, _, _ => ⟨(),⟨0,0,0⟩,0⟩
  | d+1, vs, p =>
    let a := h.read (p-1)
    let b := h.read p
    let l := prepare ps h d (left vs) a.1
    let r := prepare ps h d (right vs) a.2
    let x := grab ps h b.1 (left vs)
    let y := grab ps h b.2 (right vs)
    ⟨(l.saved,r.saved,project n x,project n y),
      ⟨l.bill.reads+r.bill.reads+x.bill.reads+y.bill.reads+2,
       l.bill.adder+r.bill.adder+x.bill.adder+y.bill.adder,
       l.bill.algebra+r.bill.algebra+x.bill.algebra+y.bill.algebra⟩,
      l.slots+r.slots+x.slots+y.slots⟩

variable {N : Input n} {h : Heap n} {p d : ℕ} {vs : List (Fin n)}

theorem grab_bill (xs ys : List (Fin n)) (t : Index h p (panel N xs ys).1) :
    (grab (shared n) h p xs).bill =
      let z := directed h p xs
      Bill.mk z.reads z.adder z.algebra := by
  rw [← grab_eq t]
  rfl

theorem prepare_bill (t : Represents h d p (route N d vs).1) :
    (prepare (shared n) h d vs p).bill = visit h d vs p := by
  induction d generalizing vs p with
  | zero => rfl
  | succ d ih =>
    simp only [Represents,route] at t
    simp only [prepare,visit,ih t.2.1,ih t.2.2.1,
      grab_bill _ _ t.2.2.2.1,grab_bill _ _ t.2.2.2.2]

theorem prepare_slots (t : Represents h d p (route N d vs).1) (ps : List ℕ) :
    let a := prepare ps h d vs p
    a.slots ≤ 3*a.bill.reads := by
  induction d generalizing vs p with
  | zero => exact le_rfl
  | succ d ih =>
    simp only [Represents,route] at t
    have hl := ih t.2.1
    have hr := ih t.2.2.1
    have hx := grab_slots t.2.2.2.1 ps
    have hy := grab_slots t.2.2.2.2 ps
    simp only [prepare]
    omega

end DyadicRank.Cache
