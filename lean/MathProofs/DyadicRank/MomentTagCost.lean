import MathProofs.DyadicRank.MomentTag
import MathProofs.DyadicRank.Routing

/-! From supplied transposed supports, charge the sparse plan and one
membership probe per selected column per row. Only the proof uses the
projection table. Grouping equal tags and realizing the probes are separate. -/
noncomputable section
namespace DyadicRank.MomentTag
open Finset Sparse
variable {V : Type} [DecidableEq V] [Fintype V]

omit [Fintype V] in
theorem incoming_mass (N : V → List V) (s t : Finset V) :
    mass (incoming N s t) univ = arcs N s t := by
  calc
    _ = ∑ a ∈ t, (s.filter fun x => a ∈ N x).card :=
      sum_attach t (fun a => (s.filter fun x => a ∈ N x).card)
    _ = _ := by
      simp only [card_filter,arcs]
      rw [sum_comm]
      refine sum_congr rfl fun x _ => ?_
      have he : (t.filter fun a => a ∈ N x) = (N x).toFinset ∩ t := by
        ext a
        simp [and_comm]
      rw [← card_filter,he]

def sample (N : V → List V) (s t : Finset V) (x : V) :=
  let ids := selected N s t
  (ids.filter (fun a => a.val ∈ N x),ids.card)

theorem sample_eq (N : V → List V) (s t : Finset V) (x : V) :
    (sample N s t x).1 = tag N s t ((N x).toFinset ∩ t) := by
  ext a
  simp [sample,tag,a.property]

theorem sample_iff (N : V → List V) (s t : Finset V) {x y : V} (hx : x ∈ s) (hy : y ∈ s) :
    (sample N s t x).1 = (sample N s t y).1 ↔
      (N x).toFinset ∩ t = (N y).toFinset ∩ t := by
  rw [sample_eq,sample_eq]
  exact ⟨distinguish N s t hx hy,congrArg (tag N s t)⟩

theorem sample_cost (N : V → List V) (s t : Finset V) :
    (∑ x ∈ s, (sample N s t x).2) ≤ s.card * (cut (host N) s t).rank := by
  simp only [sample,sum_const,Nat.nsmul_eq_mul]
  exact Nat.mul_le_mul_left _ (width N s t)

theorem select_cost (N : V → List V) (s t : Finset V) (r : ℕ) (w : ℝ)
    (hr : 1 ≤ r) (hw : 0 < w) (h : (cut (host N) s t).rank ≤ r) :
    bill (incoming N s t) w (plan (incoming N s t) (listing t)) ≤
      ((Nat.clog 2 t.card : ℝ) + 1) *
        (2 * (r : ℝ) * arcs N s t + t.card * (logs t.card (limit V) : ℝ) * (2 * (r : ℝ))^w) := by
  have he : (listing t).vertices.length = t.card := by
    simp [listing]
  have hb := plan_bound (incoming N s t) (listing t) r w hw
    ((incoming_rank N s t).trans h) hr
  rw [listing_depth,he,allowance,incoming_mass,card_univ,Fintype.card_coe] at hb
  exact hb

end DyadicRank.MomentTag
