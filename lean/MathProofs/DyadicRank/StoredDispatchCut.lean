import MathProofs.DyadicRank.StoredDispatchPanel

/-! A directed call returns numeral columns from the decoded bank,
then hands its dirty storage to the opposite direction or a child. -/
noncomputable section
namespace DyadicRank.StoredDispatch
open Batch (bits)
open StoredPivot (cutFee strip)
open StoredStream (clean)
open Route (Input Panel panel)
variable {n b r q U : ℕ} [Fact q.Prime] {x : Work} {N : Input n} {f : Source n}

def columns (I : Type) (b q r : ℕ) (f : Source n) (P : Panel n)
    (xs ys : List (Fin n)) (x : Work) :=
  let z := pull b q r f P xs.toFinset ys.toFinset.card x
  let a := relay I b xs ys z.1 z.2.1
  (a.1,a.2.1,z.2.2+a.2.2)

def cutRate (n b r U : ℕ) := pullRate n b r U + StoredRelay.cost (bits (n*b)) b

theorem columns_spec (I : Type) (hq : q ≤ 2^b) (hf : Covers N q U f) (hr : 1 ≤ r)
    (xs ys : List (Fin n)) (hs : xs.Nodup) (ht : ys.Nodup) (hl : xs.length+ys.length ≤ n)
    (hk : StoredCut.rank N xs.toFinset ys.toFinset ≤ r) (hx : Ready n b r x) :
    let s := xs.toFinset
    let t := ys.toFinset
    let z := columns I b q r f (panel (clean N) xs ys).1 xs ys x
    z.1 = StoredBuild.factors I q b N s t ∧ Kept n b r x z.2.1 ∧
      z.2.2 ≤ cutFee q N s t * cutRate n b r U := by
  obtain ⟨he,hw,hc⟩ := pull_spec hq hf hr xs ys hk hx
  obtain ⟨ha,hv,hp⟩ := relay_spec I hq N xs ys hl (hx.next hw)
  dsimp only [columns]
  rw [he,cutRate,Nat.mul_add]
  refine ⟨ha,hw.trans hv,Nat.add_le_add hc ?_⟩
  rw [hp,← Nat.mul_assoc,Nat.mul_comm _ (xs.length+ys.length)]
  apply Nat.mul_le_mul_right
  rw [← List.toFinset_card_of_nodup hs,← List.toFinset_card_of_nodup ht]
  exact Nat.le_add_left _ _

theorem count_le (I : Type) (q : ℕ) [Fact q.Prime] (b : ℕ)
    (N : Input n) (s t : Finset (Fin n)) :
    (StoredBuild.factors I q b N s t).length ≤ s.card := by
  rw [StoredBuild.factors,List.length_map,strip,List.length_map,
    StoredPivot.order_length,Fintype.card_coe]
  exact (Finset.card_le_univ _).trans_eq (Fintype.card_coe _)

end DyadicRank.StoredDispatch
