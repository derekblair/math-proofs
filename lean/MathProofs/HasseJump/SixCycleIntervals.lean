import MathProofs.HasseJump.Intervals
import MathProofs.HasseJump.SixCycle

/-! # Placing the private vertices along a path

Expand each source time into a block. An arc gets its own point in the
first block common to its endpoints. The four private labels can therefore
be reused across all arcs, regardless of their degrees.
-/

namespace HasseJump.SixCycle
open URMTreewidth HasseTreedepth

abbrev Keys (K : Type) := (K × Bool) ⊕ (Bool × Bool)

theorem card_keys (K : Type) [Fintype K] :
    Fintype.card (Keys K) = 2 * Fintype.card K + 4 := by
  simp only [Keys,Fintype.card_sum,Fintype.card_prod,Fintype.card_bool]
  omega

private theorem block_le (n : ℕ) {i j : ℕ} :
    i * (n+1) ≤ j * (n+1) + n ↔ i ≤ j := by
  constructor
  · intro h
    by_contra! lt
    have le := Nat.mul_le_mul_right (n+1) (show j+1 ≤ i from lt)
    rw [Nat.succ_mul] at le
    omega
  · exact fun h => (Nat.mul_le_mul_right (n+1) h).trans (Nat.le_add_right _ _)

variable {V K : Type} [DecidableEq V] (D : Digraph V) (A : Intervals V K)
    {n : ℕ} (num : ↥D.arcs ↪ Fin n)

def first (e : ↥D.arcs) := max (A.lo e.val.1) (A.lo e.val.2)

def stamp (e : ↥D.arcs) := first D A e * (n+1) + (num e).val

theorem stamp_inj : Function.Injective (stamp D A num) := by
  intro e f eq
  unfold stamp at eq
  have he := (num e).isLt
  have hf := (num f).isLt
  have same : first D A e = first D A f :=
    le_antisymm ((block_le n).mp (by omega)) ((block_le n).mp (by omega))
  rw [same] at eq
  exact num.injective (Fin.ext (Nat.add_left_cancel eq))

def beginTime : Index D → ℕ
  | .inl v => A.lo v * (n+1)
  | .inr (e,_) => stamp D A num e

def endTime : Index D → ℕ
  | .inl v => A.hi v * (n+1) + n
  | .inr (e,_) => stamp D A num e

def tag : Vertex D → Keys K
  | (.inl v,b) => .inl (A.key v,b)
  | (.inr (_,a),b) => .inr (a,b)

def layout : Intervals (Vertex D) (Keys K) where
  lo x := beginTime D A num x.1
  hi x := endTime D A num x.1
  key := tag D A
  nonempty := by
    rintro ⟨i,b⟩
    rcases i with v | ⟨e,a⟩
    · exact (block_le n).mpr (A.nonempty v)
    · exact le_rfl
  separate := by
    rintro ⟨i,b⟩ ⟨j,c⟩ h k eq
    rcases i with u | ⟨e,a⟩ <;> rcases j with v | ⟨f,d⟩
    · simp only [tag,Sum.inl.injEq,Prod.mk.injEq] at eq
      obtain ⟨same,rfl⟩ := eq
      rw [A.separate u v ((block_le n).mp h) ((block_le n).mp k) same]
    · simp [tag] at eq
    · simp [tag] at eq
    · simp only [tag,Sum.inr.injEq,Prod.mk.injEq] at eq
      obtain ⟨rfl,rfl⟩ := eq
      have ef : e = f := stamp_inj D A num (le_antisymm h k)
      rw [ef]

private theorem inside (e : ↥D.arcs) (v : V)
    (lo : A.lo v ≤ first D A e) (hi : first D A e ≤ A.hi v) :
    A.lo v * (n+1) ≤ stamp D A num e ∧ stamp D A num e ≤ A.hi v * (n+1) + n := by
  unfold stamp
  exact ⟨(Nat.mul_le_mul_right _ lo).trans (Nat.le_add_right _ _),
    Nat.add_le_add (Nat.mul_le_mul_right _ hi) (num e).isLt.le⟩

theorem layout_rel (h : A.Supports D.underlying.Adj) :
    (layout D A num).Supports (rel D) := by
  rintro ⟨i,b⟩ ⟨j,c⟩ edge
  change b = false ∧ c = true ∧ (i = j ∨ cross D i j) at edge
  obtain ⟨rfl,rfl,hij⟩ := edge
  rcases hij with eq | ⟨e,via⟩
  · subst j
    have le := (layout D A num).nonempty (i,false)
    exact ⟨le,le⟩
  · have meet := h e.val.1 e.val.2 (Or.inl e.property)
    rcases via with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨(block_le n).mpr meet.1,(block_le n).mpr meet.2⟩
    · exact inside D A num e _ (le_max_left _ _) (max_le (A.nonempty _) meet.2)
    · exact ⟨le_rfl,le_rfl⟩
    · exact (inside D A num e _ (le_max_right _ _) (max_le meet.1 (A.nonempty _))).symm

theorem layout_hasse (h : A.Supports D.underlying.Adj) :
    (layout D A num).Supports (HasseAdj (rel D)) := by
  rintro x y (e|e)
  · exact layout_rel D A num h x y e.1
  · exact (layout D A num).swap (layout_rel D A num h y x e.1)

end HasseJump.SixCycle
