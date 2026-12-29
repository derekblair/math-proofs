import MathProofs.DyadicRank.StoredFastSquareFee

/-! Recursive composition of the rank-48 formulas. The pool of
child results is shared across the output cells. Every extra key
is paid for above the original input pool. -/
noncomputable section
namespace DyadicRank.StoredFast
open Finset
open StoredCut (Pool RingAt Can)
open scoped Classical
variable {I : Type} {q b : ℕ}

def Build4 (I : Type) (q b m : ℕ) :=
  ∀ (U : Pool I) (A B : Block4 I q m), Ready4 U A → Ready4 U B →
    Bought4 U (squareFee b m) (dot4 m A B)

theorem basis4 (I : Type) (q b : ℕ) : Build4 I q b 0 := by
  intro U A B ha hb
  let z : Fin (4^0) := ⟨0,by decide⟩
  have hz (i : Fin (4^0)) : i = z := by
    have hi : i.val < 1 := i.isLt
    exact Fin.ext (show i.val = 0 by omega)
  obtain ⟨W,hw,he⟩ := ((ha z z).mul (hb z z)).paid
  refine ⟨W,hw,?_⟩
  intro i j
  rw [dot4,hz i,hz j,sum_eq_single_of_mem z (mem_univ _)]
  · exact he
  · exact fun k _ h => (h (hz k)).elim

variable [Fact q.Prime]

theorem buildChild4 (hq : q ≤ 2^b) (m : ℕ) (ih : Build4 I q b m) (U : Pool I)
    (A B : Block4 I q (m+1)) (ha : Ready4 U A) (hb : Ready4 U B) (r : ℕ) :
    Bought4 U (childFee b m) (child4 m A B r) := by
  obtain ⟨X,hx,hf⟩ := buyMix4 hq U m (Rank48.left r) A ha
  obtain ⟨Y,hy,hg⟩ := buyMix4 hq U m (Rank48.right r) B hb
  have hi : U ∪ X ⊆ U ∪ (X ∪ Y) := union_subset_union (Subset.refl _) subset_union_left
  have hj : U ∪ Y ⊆ U ∪ (X ∪ Y) := union_subset_union (Subset.refl _) subset_union_right
  obtain ⟨Z,hz,he⟩ := ih (U ∪ (X ∪ Y)) _ _ (hf.mono hi) (hg.mono hj)
  refine ⟨X ∪ Y ∪ Z,(card_union_le _ _).trans
    (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add hx hy)) hz),?_⟩
  rw [← union_assoc]
  exact he

theorem build4 (I : Type) (hq : q ≤ 2^b) (ho : (16 : ZMod q) ≠ 0) (m : ℕ) :
    Build4 I q b m := by
  induction m with
  | zero => exact basis4 I q b
  | succ m ih =>
    intro U A B ha hb
    obtain ⟨W,hw,hs⟩ := StoredCut.pool U (range 48) (fun r V => Ready4 V (child4 m A B r))
      (fun _ => childFee b m) (fun _ _ _ hu h => h.mono hu)
      (fun r _ => buildChild4 hq m ih U A B ha hb r)
    rw [sum_const,card_range,Nat.nsmul_eq_mul] at hw
    obtain ⟨V,hv,he⟩ := buyOutput4 hq ho (U ∪ W) m A B hs
    refine ⟨W ∪ V,(card_union_le _ _).trans
      ((Nat.add_le_add hw hv).trans (squareFee_step b m)),?_⟩
    rw [← union_assoc]
    exact he

theorem square (hq : q ≤ 2^b) (ho : (16 : ZMod q) ≠ 0) (U : Pool I) (m : ℕ)
    (A B : Fin (4^m) → Fin (4^m) → RingAt I q)
    (ha : ∀ i j, Can U 0 (A i j)) (hb : ∀ i j, Can U 0 (B i j)) :
    ∃ W : Pool I, W.card ≤ 48^m*(10000*(b+1)) ∧
      ∀ i j, Can (U ∪ W) 0 (∑ k, A i k * B k j) := by
  obtain ⟨W,hw,he⟩ := build4 I hq ho m U A B ha hb
  exact ⟨W,hw.trans (squareFee_le b m),he⟩

end DyadicRank.StoredFast
