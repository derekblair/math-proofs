import MathProofs.HasseJump.BagGuideSelect

/-! # The two counters for a restricted census

A child contributes the names forgotten as its bag changes to its
parent's bag and the counts already accumulated in its subtree. The
empty parent at the root completes the count. This verifies the extra
coordinates independently of how the side partitions are maintained.
-/

namespace HasseJump.Frontier.Detour.Select
open Finset Guide Patch

variable {n : ℕ} {g : GuideTree n} {P : Area n}

/-- Charge only selected names that disappear on the upward edge. -/
def forgetCount (S : Area n) : GuideTree n → Area n → ℕ
  | .tip B, P => ((B \ P) ∩ S).card
  | .fork B l r, P => ((B \ P) ∩ S).card + (forgetCount S l B + forgetCount S r B)

theorem forgetCount_eq (S : Area n) (links : g.Linked) (up : P ∩ g.names ⊆ g.bag) :
    forgetCount S g P = ((g.names \ P) ∩ S).card := by
  induction g generalizing P with
  | tip => rfl
  | fork B l r il ir =>
    obtain ⟨ll,lr,ul,ur,both⟩ := links
    let X := (B \ P) ∩ S
    let Y := (l.names \ B) ∩ S
    let Z := (r.names \ B) ∩ S
    have split : ((GuideTree.fork B l r).names \ P) ∩ S = X ∪ (Y ∪ Z) := by
      ext x
      have lift : x ∈ P → x ∈ B ∪ (l.names ∪ r.names) → x ∈ B :=
        fun a b => up (mem_inter.mpr ⟨a,b⟩)
      simp only [GuideTree.names, X,Y,Z,mem_union,mem_sdiff,mem_inter] at lift ⊢
      tauto
    have yz : Disjoint Y Z := by
      refine disjoint_left.mpr fun x a b => ?_
      obtain ⟨i,off⟩ := mem_sdiff.mp (mem_inter.mp a).1
      exact off (both (mem_inter.mpr ⟨i,(mem_sdiff.mp (mem_inter.mp b).1).1⟩))
    have xy : Disjoint X (Y ∪ Z) := by
      refine disjoint_left.mpr fun x a b => ?_
      have i := (mem_sdiff.mp (mem_inter.mp a).1).1
      rcases mem_union.mp b with m | m <;> exact (mem_sdiff.mp (mem_inter.mp m).1).2 i
    rw [forgetCount,il ll ul,ir lr ur,split,card_union_of_disjoint xy,card_union_of_disjoint yz]

theorem forgetCount_root (S : Area n) (links : g.Linked) (all : g.names = univ) :
    forgetCount S g ∅ = S.card := by
  rw [forgetCount_eq S links (by simp),all,sdiff_empty,univ_inter]

def counters (g : GuideTree n) (C S : Area n) :=
  (forgetCount S g ∅, forgetCount (S \ C) g ∅)

theorem counters_correct (C S : Area n) (links : g.Linked) (all : g.names = univ) :
    counters g C S = (S.card,(S \ C).card) := by
  rw [counters,forgetCount_root S links all,forgetCount_root _ links all]

theorem extra_states (S : Area n) (links : g.Linked) (up : P ∩ g.names ⊆ g.bag)
    {k : ℕ} (size : S.card ≤ k) :
    (univ.image fun C : Area n => forgetCount (S \ C) g P).card ≤ k+1 := by
  rw [← card_range (k+1)]
  apply card_le_card
  intro i h
  obtain ⟨C,_,rfl⟩ := mem_image.mp h
  rw [forgetCount_eq _ links up,mem_range]
  exact Nat.lt_succ_of_le ((card_le_card (inter_subset_right.trans sdiff_subset)).trans size)

/-- The reference total after reading the two coordinates from a linked
tree. The wide cut family is still used as the source of the summands. -/
theorem total_counters {L : Finset (Area n)} {b : ℕ} (apart : Apart L)
    (links : g.Linked) (all : g.names = univ)
    (G : Fin n → Fin n → Bool) (k : ℕ) (U : Area n) :
    total G U (retained G k (nearBit L b) U) =
      total G U (retained G k (fun S => decide (forgetCount S g ∅ ≤ 3*b)) U) +
        ∑ C ∈ L, total G U (retained G k (fun S =>
          decide (3*b < (counters g C S).1 ∧ (counters g C S).2 ≤ b)) U) := by
  rw [total_split apart]
  simp only [forgetCount_root _ links all,counters_correct _ _ links all,Small,Charged]

end HasseJump.Frontier.Detour.Select
