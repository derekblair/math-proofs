import MathProofs.DyadicRank.StoredSinkLinksBuild

/-! The occurrence count covers all collision routes and padded
port maps, including a fresh port traversal in every repeated call.
The bound is in map applications, separate from their implementation. -/
noncomputable section
namespace DyadicRank.StoredSink.Links
open Route (Input)
open StoredNet (builder coefficient)
open MomentLocal (quota)
open Radix.PrimeTape (Entry)
variable {n p b r : ℕ} {N : Input n}

def count (o : Order (Fin n)) (N : Input n) (p b : ℕ) (q : Entry) : Counted n p :=
  if hn : 0 < n then
    let a : Fin n := ⟨0,hn⟩
    let P := builder (n+n) p b (StoredPad.order o) (StoredPad.hostList N a) q
    build p (Sieve.Pinned.middleInputs n p) fun zs =>
      call (StoredCut.grow p 2) P (StoredPad.inputs a zs)
  else (StoredPad.empty n p,0)

theorem count_eq (o : Order (Fin n)) (N : Input n) (p b : ℕ) (q : Entry) :
    (count o N p b q).1 = StoredNet.family o N p b q := by
  rw [StoredNet.family_eq]
  by_cases h : 0 < n
  · simp only [count,StoredPad.family,dite_eq_left h,build_eq,call,StoredPad.reduce]
  · simp only [count,StoredPad.family,dite_eq_right h]

theorem count_bound (o : Order (Fin n)) (N : Input n) (p b : ℕ) (q : Entry) :
    Bound (layers p) (count o N p b q) := by
  by_cases h : 0 < n
  · rw [count,dite_eq_left h]
    exact build_bound _ _ _ (fun _ => call_bound _ _ _)
  · rw [count,dite_eq_right h]
    exact Nat.zero_le _

theorem count_spec (o : Order (Fin n)) (hn : ∀ x, x ∉ N x) (hr : 1 ≤ r) (hp : 3 ≤ p)
    (ha : bounded (Sparse.host N) r (depth o) o.vertices) (q : Entry)
    (hq : q.val ≤ 2^b) (ho : (16 : ZMod q.val) ≠ 0) :
    let L := quota n (Arena.entries N) r p * coefficient n p b
    2*(count o N p b q).2 ≤ (p+1)*(p+2)*(L*3) := by
  obtain ⟨⟨_,_,hl,_⟩,_⟩ := StoredNet.generate_spec o hn hr hp ha q hq ho
  have hc := count_bound o N p b q
  unfold Bound at hc
  rw [count_eq] at hc
  refine (Nat.mul_le_mul_left 2 hc).trans ?_
  rw [← Nat.mul_assoc,twice]
  exact Nat.mul_le_mul_left _ ((labels_le _).trans (Nat.mul_le_mul_right _ hl))

end DyadicRank.StoredSink.Links
