import MathProofs.DyadicRank.StoredBuildPass
import MathProofs.DyadicRank.StoredBuildRectangleSize

/-! Bound actual list widths by the rational widths only in
the analysis. The selected bodies see the shorter lists. -/
noncomputable section
namespace DyadicRank.StoredBuild
open Finset
open Route (Input)
open StoredJet (Site)
open StoredCut (price rank span hybridCost)
variable {I : Type} {n p P k b h l : ℕ} {N : Input n} {s t : Finset (Fin n)}
  {C : Carry n I} {w : Col n I} {c : Fin n → ℕ}

theorem Fits.append {u : Col n I} (hu : Fits c u) (hw : Fits c w) : Fits c (u ++ w) :=
  fun a ha => (List.mem_append.mp ha).elim (hu a) (hw a)

def Stock (N : Input n) (b h : ℕ) (C : Carry n I) :=
  ∀ z, BoundedRow h z → Fits (price N b h) (C z)

theorem Stock.child_ok (hc : Stock N b h C) (t : Finset (Fin n)) (hw : Fits (fun _ => b) w) :
    Stock N b h (child N t C w) :=
  fun z hz => (hc z hz).append (sent N t t hz hw).2

theorem cross_spec {C : Carry n (Site n p)} {w : Col n (Site n p)}
    (zs : List (Row n (Site n p))) (hl : zs.length ≤ P) (hz : ∀ z ∈ zs, BoundedRow h z)
    (hc : Stock N b h C) (hw : Fits (fun _ => b) w) (hb : 1 ≤ b) (hk : k ≤ l)
    (hr : w.length ≤ rank N s t) :
    (cross N s t zs k C w).Simple ∧ (cross N s t zs k C w).cost ≤
      4*hybridCost s t (price N b h) P (span l (rank N s t)) := by
  have hd : span k w.length ≤ span l (rank N s t) := by unfold span; omega
  refine rectangle_spec s t (fun i => full N s t C w (zs.get i))
    (fun x => hb.trans (StoredCut.price_base N b h x))
    (fun i => ?_) hl (Nat.succ_pos _) hd
  have he := hz _ (List.get_mem zs i)
  obtain ⟨ha,ht⟩ := sent N s t he hw
  exact ((hc _ he).append ha).append ht

end DyadicRank.StoredBuild
