import MathProofs.HasseJump.WeightedCount
import MathProofs.HasseJump.WeightedProgram
import MathProofs.HasseJump.WeightedPresentation

/-! # Bidirectional binary indices for the signed optimum family

The counts are invariant under a change of presentation at the empty
prefix. The order of the words can depend on both the term and the
palette listing.
-/

namespace HasseJump.Clique.Verifier.Weighted.Ties
open Binary (Word)
open SignedDecisions (winners mem_winners Selection)
open Sparse.Circuit (ask index)
open HasseTreedepth PrefixRank

variable {V K : Type} [DecidableEq V] [Fintype V] [DecidableEq K] [Fintype K]
  {xs : List V} {ks : List K} {t : Term V K}
  {D : V → V → Prop} {lt : V → V → Prop} [DecidableRel lt] [IsStrictOrder V lt]

theorem query (all : ∀ x, x ∈ xs) (colors : ∀ i, i ∈ ks)
    (term : t.Presents true D) (reach : ∀ x y, lt x y ↔ Relation.TransGen D x y)
    (w : V × V → ℤ) (p : Word) :
    Binary.value (ask (prepare xs ks w t) 0 p) = (family ks w t lt p).card :=
  (ask_eq xs w colors t p).trans (count_eq all colors term reach w p)

theorem total (all : ∀ x, x ∈ xs) (colors : ∀ i, i ∈ ks)
    (term : t.Presents true D) (reach : ∀ x y, lt x y ↔ Relation.TransGen D x y)
    (w : V × V → ℤ) :
    Binary.value (ask (prepare xs ks w t) 0 []) = (winners w lt).card := by
  rw [query all colors term reach]
  apply congrArg Finset.card
  ext S
  have empty : [] <+: answers ks t S := ⟨_,rfl⟩
  simp only [family,Finset.mem_filter,empty,and_true]

theorem answers_spec (all : ∀ x, x ∈ xs) (colors : ∀ i, i ∈ ks)
    (term : t.Presents true D) (reach : ∀ x y, lt x y ↔ Relation.TransGen D x y)
    (w : V × V → ℤ) :
    BinaryIndex.Answers (ask (prepare xs ks w t) 0) (questions ks t)
      (fun d => (fiber id (winners w lt) d).card) := by
  intro p hp
  rw [query all colors term reach]
  apply congrArg Finset.card
  ext S
  have eq : p <+: answers ks t S ↔ accepts id ((questions ks t).zip p).reverse S := by
    have h : p.length ≤ (answers ks t S).length := by
      simpa only [answers,List.length_map] using hp
    rw [← agrees_prefix,and_iff_right h]
    exact Counter.zip_agrees _ _ _
  simp only [family,Finset.mem_filter,mem_fiber,eq]

theorem inverse (all : ∀ x, x ∈ xs) (colors : ∀ i, i ∈ ks)
    (term : t.Presents true D) (reach : ∀ x y, lt x y ↔ Relation.TransGen D x y)
    (w : V × V → ℤ) :
    let q := prepare xs ks w t
    let rank := fun S => (index q 0 false (answers ks t S)).2
    let seek := fun i => (index q 0 true i).1
    let s := winners w lt
    (∀ S ∈ s, Binary.value (rank S) < s.card ∧ seek (rank S) = answers ks t S) ∧
    ∀ i, Binary.value i < s.card → ∃ S ∈ s,
      Binary.value (rank S) = Binary.value i ∧ seek i = answers ks t S := by
  let s := winners w lt
  let q := prepare xs ks w t
  let c := fun d => (fiber id s d).card
  have width : q.1 = (questions ks t).length := width_eq xs ks w t
  have ans := answers_spec all colors term reach w
  have seek (i : Word) :
      (index q 0 true i).1 = unrank c (questions ks t) [] (Binary.value i) := by
    rw [index,width]
    exact BinaryIndex.seek_eq ans i
  have rank (S : Selection V) :
      Binary.value (index q 0 false (answers ks t S)).2 =
        PrefixRank.rank id c S (questions ks t) [] := by
    rw [index,width]
    exact BinaryIndex.rank_eq id S ans
  have sep : Separates ((questions ks t).map id) s := by
    rw [List.map_id]
    exact questions_separate colors (covers_arc reach) (fun x y e => (reach x y).mpr (.single e))
      term s (fun S h => ((mem_winners w lt S).mp h).1)
  have size : s.card = c [] := congrArg Finset.card (fiber_nil id s).symm
  obtain ⟨forward,back⟩ := PrefixRank.inverse id s c (fun _ => rfl) (questions ks t) sep
  dsimp only
  rw [size]
  constructor
  · intro S mem
    rw [seek,rank]
    exact forward S mem
  · intro i hi
    obtain ⟨S,mem,eq,bits⟩ := back (Binary.value i) hi
    exact ⟨S,mem,(rank S).trans eq,(seek i).trans bits⟩

theorem oriented_total {k : ℕ} {u : Term V (Fin k)} (all : ∀ x, x ∈ xs)
    (term : u.Presents false (und (Covers lt))) (w : V × V → ℤ) :
    Binary.value (ask (prepare xs (palette k) w (orient lt u)) 0 []) = (winners w lt).card :=
  total all palette_all (orient_correct (lt := lt) term).1 (cover_reach (lt := lt)) w

end HasseJump.Clique.Verifier.Weighted.Ties
