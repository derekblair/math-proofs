import MathProofs.ATSPCore.StepReader

/-! Materialize a finite table in a single pass, retaining each
completed word while the remaining cells are produced. -/
noncomputable section
namespace ATSPCore.Meter
open Finset Circuit
open scoped Classical
variable {V I X Y : Type} {b L k m n a t u p q w : ℕ}

variable {f : X → Run (Scalar b)}

def tabulate (f : X → Run (Scalar b)) : List X → Run (X → Scalar b)
  | [] => ⟨fun _ => packed _ none,b+2,b+2⟩
  | i::l => (f i).seq (b+2) fun x =>
    let r := tabulate f l
    ⟨fun j => if j = i then x else r.value j,r.ticks+1,r.peak+1⟩

def tableCap (m b t : ℕ) := b+2+m*(t+(b+2)+1)

lemma table_cost (h : ∀ i, (f i).ticks ≤ t ∧ (f i).peak ≤ t) (l : List X) :
    (∀ i ∈ l, (tabulate f l).value i = (f i).value) ∧
    (tabulate f l).ticks ≤ tableCap l.length b t ∧
    (tabulate f l).peak ≤ tableCap l.length b t := by
  induction l with
  | nil => simp [tabulate,tableCap]
  | cons x l ih =>
    obtain ⟨v,c,p⟩ := ih
    obtain ⟨s,r⟩ := h x
    have eq : tableCap (x::l).length b t = tableCap l.length b t + (t+(b+2)+1) := by
      rw [tableCap,List.length_cons,Nat.succ_mul,← add_assoc]; rfl
    rw [eq]
    simp only [tabulate,Run.seq]
    refine ⟨?_,by omega,by omega⟩
    intro i hi
    split
    next he => rw [he]
    next he => exact v i ((List.mem_cons.mp hi).resolve_left he)

open Packing
variable [Fintype V]
local notation "n₀" => Fintype.card V

theorem read_ok (d : Roads V I b) (P : Parts V) (w : ℕ) (x : Place P) (y : V) (z : Place P) :
    let r := readStep w (roadInput d) P.sinks x.val y z.val
    r.value = encodeStep w (step d.N P.sinks d.pins) x y z ∧
    r.ticks ≤ readCost n₀ w ∧ r.peak ≤ readCost n₀ w := by
  simp only [encodeStep,step]
  cases x.val with
  | nil => simp only [readStep,literal,readCost]; exact ⟨trivial,by omega,by omega⟩
  | cons e l =>
    obtain ⟨s,i⟩ := e
    obtain ⟨test,ct,sp⟩ := permit_step d P.sinks s i y l _ (keyLength P z)
    simp only [readStep,Run.seq,Run.pre,readCost,test,fetch_value,literal]
    split <;> simp only <;> exact ⟨trivial,by omega,by omega⟩

end ATSPCore.Meter
