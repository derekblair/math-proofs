import MathProofs.DyadicRank.MomentTwinGate
import MathProofs.DyadicRank.MomentTwinSweep

/-! Optional diagonal entries merge true twins. For example, on the
complete loopless graph every augmented row and column can be full. -/
noncomputable section
namespace DyadicRank.MomentTwin
open Finset Route Sieve.Pinned
variable {n : ℕ}

def augment (N : Input n) (D : Fin n → Bool) : Input n :=
  fun x => if D x then x :: N x else N x

theorem off_diag (N : Input n) (D : Fin n → Bool) {x y : Fin n} (h : y ≠ x) :
    y ∈ augment N D x ↔ y ∈ N x := by
  unfold augment
  split <;> simp [h]

theorem augmented_length (N : Input n) (D : Fin n → Bool) :
    Arena.entries (augment N D) ≤ Arena.entries N + n := by
  have he (x : Fin n) : (augment N D x).length ≤ (N x).length + 1 := by
    unfold augment
    split <;> simp
  refine (sum_le_sum (s := univ) (fun x _ => he x)).trans_eq ?_
  simp [sum_add_distrib,Arena.entries]

def Maps.plan (C : Maps n) (B : Input n) : Plan n :=
  ⟨C.left,C.right,probe (Discovery.prepare B).1⟩

theorem Maps.sound {C : Maps n} {N : Input n} {D : Fin n → Bool}
    (h : C.Valid (augment N D)) : (C.plan (augment N D)).Sound N := by
  constructor
  · intro x a ha
    change probe (Discovery.prepare (augment N D)).1 (C.left x) a = true ↔ _
    rw [probe_iff,← List.mem_toFinset,← h.1 x,List.mem_toFinset,off_diag N D ha]
  · intro y a ha
    change probe (Discovery.prepare (augment N D)).1 a (C.right y) = true ↔ _
    have hs (z : Fin n) : z ∈ augment N D a ↔ a ∈ sources (augment N D) z := by
      simp [sources]
    rw [probe_iff,hs (C.right y),← h.2 y,← hs y,off_diag N D (Ne.symm ha)]

def Maps.volume (C : Maps n) :=
  ((univ.image C.left).card * (univ.image C.right).card)*(n+1)

theorem Maps.volume_eq (C : Maps n) (B : Input n) : (C.plan B).volume = C.volume := by
  rw [Plan.volume,Plan.jobs,card_product]
  rfl

end DyadicRank.MomentTwin
