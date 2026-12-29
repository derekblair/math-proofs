import MathProofs.DyadicRank.MomentDomain
import MathProofs.DyadicRank.MomentTicket

/-! Each two-step walk places all three of its vertices at its key.
One middle image suffices to witness both endpoints. -/
noncomputable section
namespace DyadicRank.MomentDomain
open Finset Tape.Formula Sieve.Pinned
open MomentTwin (Plan Pair)
open MomentTicket (jobs support witness)
open Route (Input)
open scoped Classical
variable {n p : ℕ} {R : Type} [CommRing R] {P : Plan n} {N : Input n}

def part (P : Plan n) (N : Input n) (p : ℕ) (t : Pair n) :=
  inject (support P N t) (p+2) (MomentTwin.rows (P.first p t) (P.last p t) (P.mid p t))

def piece (P : Plan n) (N : Input n) (z : Role p × Fin n → R) (t : Pair n)
    (x y : Fin n) (f : Fin p → Fin n) :=
  let S := support P N t
  if x ∈ S ∧ y ∈ S ∧ ∀ i, f i ∈ S then P.piece z t x y f else 0

theorem present (P : Plan n) (hp : 0 < p) {z : Role p × Fin n → R}
    {x y : Fin n} {f : Fin p → Fin n} (ht : term N z x y f ≠ 0) :
    P.key x y ∈ jobs P N ∧
      (x ∈ support P N (P.key x y) ∧ y ∈ support P N (P.key x y) ∧
        ∀ i, f i ∈ support P N (P.key x y)) := by
  have ha : ∀ i, f i ∈ allowed N x y := by
    unfold term at ht
    split at ht
    · split at ht
      next h => exact h.2
      next => exact (ht rfl).elim
    · exact (ht rfl).elim
  have hw (i : Fin p) :=
    witness P N ((mem_allowed N x y _).mp (ha i)).2.2.1 ((mem_allowed N x y _).mp (ha i)).2.2.2
  obtain ⟨hj,hx,hy,_⟩ := hw ⟨0,hp⟩
  exact ⟨hj,hx,hy,fun i => (hw i).2.2.2⟩

theorem sum_piece (h : P.Sound N) (hp : 0 < p) (z : Role p × Fin n → R)
    (x y : Fin n) (f : Fin p → Fin n) :
    ∑ t ∈ jobs P N, piece P N z t x y f = term N z x y f := by
  have ho (t : Pair n) (ht : t ≠ P.key x y) : piece P N z t x y f = 0 := by
    simp [piece,P.off_key z t x y f ht]
  by_cases hz : term N z x y f = 0
  · rw [hz]
    refine sum_eq_zero fun t _ => ?_
    by_cases ht : t = P.key x y
    · rw [ht]
      simp [piece,h.on_key,hz]
    · exact ho t ht
  · obtain ⟨hj,hs⟩ := present P hp hz
    rw [sum_eq_single_of_mem _ hj (fun t _ ht => ho t ht)]
    dsimp only [piece]
    rw [ite_eq_left hs,h.on_key]

theorem value_eq (h : P.Sound N) (hp : 0 < p) (z : Role p × Fin n → R) :
    value z (gather (jobs P N) (part P N p)) = value z (circuit N p) := by
  rw [value_gather,value_circuit]
  have hv (t : Pair n) : value z (part P N p t) =
      ∑ x, ∑ y, ∑ f : Fin p → Fin n, piece P N z t x y f :=
    restricted z (support P N t) (P.first p t) (P.last p t) (P.mid p t)
  simp_rw [hv]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun f _ => sum_piece h hp z x y f

theorem adjoints (h : P.Sound N) (hp : 0 < p) (z : Role p × Fin n → R) :
    ((gather (jobs P N) (part P N p)).all z).1 = ((circuit N p).all z).1 := by
  funext i
  rw [Tape.Formula.all_eq,Tape.Formula.all_eq,value_eq h hp]

end DyadicRank.MomentDomain
