import MathProofs.ATSPCore.Scalar
import MathProofs.ATSPCore.History

/-! Break ties by the enumeration `Enum` of the index type. The order
is independent of the costs and later of the circuit inputs. -/
namespace ATSPCore.Circuit
open Finset Emit
open scoped Classical
variable {J X : Type} [Fintype J] [Enum J] [DecidableEq J]

/-- Position in the enumeration. -/
def rank (i : J) := (Enum.items J).idxOf i

def Wins (P : J → Prop) (f : J → ℤ) (i : J) :=
  P i ∧ ∀ j, P j → f i ≤ f j ∧ (f j ≤ f i → rank i ≤ rank j)

lemma winner {P : J → Prop} (h : ∃ i, P i) (f : J → ℤ) : ∃ i, Wins P f i := by
  let A := univ.filter P
  obtain ⟨u,hu⟩ := h
  obtain ⟨v,hv,le⟩ := exists_min_image A f ⟨u,mem_filter.mpr ⟨mem_univ _,hu⟩⟩
  let T := A.filter fun i => f i = f v
  obtain ⟨w,hw,lt⟩ := exists_min_image T rank ⟨v,mem_filter.mpr ⟨hv,rfl⟩⟩
  obtain ⟨a,e⟩ := mem_filter.mp hw
  refine ⟨w,(mem_filter.mp a).2,fun j hj => ?_⟩
  have b : j ∈ A := mem_filter.mpr ⟨mem_univ _,hj⟩
  rw [e]
  exact ⟨le j b,fun r => lt j (mem_filter.mpr ⟨b,le_antisymm r (le j b)⟩)⟩

lemma Wins.unique {P : J → Prop} {f : J → ℤ} {i j : J}
    (a : Wins P f i) (b : Wins P f j) : i = j := by
  have p := a.2 j b.1
  have q := b.2 i a.1
  exact (List.idxOf_inj (Enum.full i)).mp (le_antisymm (p.2 q.1) (q.2 p.1))

noncomputable def elect (P : J → Prop) (f : J → ℤ) :=
  if h : ∃ i, P i then some (winner h f).choose else none

lemma elected (P : J → Prop) (f : J → ℤ) (i : J) :
    elect P f = some i ↔ Wins P f i := by
  unfold elect
  split
  next h =>
    have a := (winner h f).choose_spec
    exact ⟨fun e => Option.some.inj e ▸ a,fun g => congrArg some (a.unique g)⟩
  next h => exact iff_of_false (by simp) (fun a => h ⟨i,a.1⟩)

lemma vacant (P : J → Prop) (f : J → ℤ) : elect P f = none ↔ ¬∃ i, P i := by
  unfold elect
  split <;> simp_all

variable {G : Bank X} {k t : ℕ}

@[macro_inline] def dispatch_bit (p : X → J) (f : J → X → Prop)
    (test : ∀ i, Has G k (fun x => p x = i)) (data : ∀ i, Has G t (f i)) :
    Has G (Fintype.card J*(k+t+2)+1) (fun x => f (p x) x) :=
  (any _ (fun i => (test i).bin (data i) And)).convert (by simp)

def electionCost (n k t : ℕ) := k + (n*(k+2*t+8)+2) + 1

@[macro_inline] def election (P : X → J → Prop) (f : X → J → ℤ)
    (enabled : ∀ i, Has G k (fun x => P x i))
    (lt : ∀ i j, Has G t (fun x => f x i < f x j)) (a : Option J) :
    Has G (electionCost (Fintype.card J) k t) (fun x => elect (P x) (f x) = a) := by
  cases a with
  | none =>
    have g := (any _ enabled).neg
    exact (g.convert (q := fun x => elect (P x) (f x) = none)
      (fun x => (vacant ..).symm)).mono (by unfold electionCost; nlinarith)
  | some i =>
    have cmp (j : J) := (enabled j).bin (((lt j i).neg).bin
      ((lt i j).bin (Has.lit G (rank i ≤ rank j)) Or) And) (fun p q => p → q)
    have g := (enabled i).bin (every _ cmp) And
    refine (g.convert (q := fun x => elect (P x) (f x) = some i) ?_).mono (by
      unfold electionCost
      nlinarith)
    intro x
    rw [elected,Wins]
    simp only [not_lt,imp_iff_not_or,not_le]

end ATSPCore.Circuit
