import MathProofs.DyadicRank.MomentSepBound

/-! The first side can spend the row or incidence budget. The
second needs only a rank bound on the erased residual. -/
noncomputable section
namespace DyadicRank.MomentSep
open Finset
open MomentGrid (rankScale)
open MomentLocal (quota)
open MomentShelter (factor)
open MomentTrace (rows)
open MomentTrial (base)
open MomentTwin (Undirected)
open MomentWire (Cells)
open Route (Input)
open Sieve Sieve.Pinned
variable {n M p r k l z a : ℕ} {o : Order (Fin n)} {N : Input n} {S : Finset (Fin n)}
  {w : Rows n p} {f : Flag n}

theorem offered (he : colour N S = f) (hb : base N ≤ z)
    (ht : (seven o N S f M w).units ≤ z) : coefficient o N S M w ≤ z := by
  rw [coefficient,winner,best,pick_units,he]
  exact max_le hb ((min_le_right _ _).trans ht)

theorem quota_le (o : Order (Fin n)) (hr : 1 ≤ r) (hp : 3 ≤ p)
    (ha : a ≤ quota n (Arena.entries N) r p)
    (hf : factor (2^(l+2)-1) p ≤ rankScale r p) :
    allowance o N a l p ≤ 25*quota n (Arena.entries N) r p := by
  have hv := Nat.le_mul_of_pos_right (n+1) (MomentGrid.scale_pos hr hp)
  have he := Nat.le_mul_of_pos_right (Arena.entries N) hr
  have ht : 2^depth o * factor (2^(l+2)-1) p ≤ 2*((n+1)*rankScale r p) :=
    (Nat.mul_le_mul (MomentShore.tree_rows o) hf).trans_eq (by ring)
  unfold allowance base
  unfold quota at ha ⊢
  omega

theorem ranked (hu : Undirected N) (hn : ∀ x, x ∉ N x) (hm : 1 ≤ M)
    (hw : ∀ j, small M (w j)) (hr : 1 ≤ r) (hp : 3 ≤ p)
    (he : colour N (hubs N) = f)
    (hl : (rows (erase N (hubs N)) (active (hubs N) f false) univ).card ≤ k)
    (ht : bounded (Sparse.host (MomentIsland.part (erase N (hubs N)) f true))
      l (depth o) o.vertices)
    (hk : (k+2)^2 ≤ rankScale r p) (hf : factor (2^(l+2)-1) p ≤ rankScale r p) (s : Cells) :
    Priced o N (hubs N) M w s (25*quota n (Arena.entries N) r p) := by
  have ha : (k+2)^2*(n+1) ≤ quota n (Arena.entries N) r p := by
    rw [Nat.mul_comm]
    exact (Nat.mul_le_mul_left _ hk).trans (Nat.le_add_left _ _)
  have hc := closed N (hubs N)
  rw [he] at hc
  have hz := quota_le o hr hp ha hf
  have hb : base N ≤ allowance o N ((k+2)^2*(n+1)) l p := by unfold allowance; omega
  exact priced hn hm hw hp (offered he (hb.trans hz)
    ((global_bound hu hn (fun x hx => (mem_hubs hn x).mp hx) hc hl ht M w).trans hz)) s

end DyadicRank.MomentSep
