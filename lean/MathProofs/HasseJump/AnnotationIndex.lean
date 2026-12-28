import MathProofs.HasseJump.AnnotationBounds
import MathProofs.HasseJump.SlotBinary
import MathProofs.HasseJump.CliqueShape

/-! # Binary indices in the order of the annotation questions

The walks call only the report counter. The family of selections and
the tests on named vertices specify the result of the walks.
-/

namespace HasseJump.Clique.Verifier.Counter
open Binary (Word value)
open HasseTreedepth Param Finset PrefixRank
open scoped Classical
noncomputable section

variable {V K : Type}

private theorem zip_agrees (qs : List (Test V)) (p : Word) (S : V → V → Bool) :
    agrees p (qs.map fun q => q S) ↔ accepts id (qs.zip p).reverse S := by
  simp only [accepts,List.mem_reverse,id_eq]
  induction qs generalizing p with
  | nil => cases p <;> simp [agrees]
  | cons q qs ih =>
    cases p with
    | nil => simp [agrees]
    | cons b p =>
      rw [List.map_cons,agrees,List.zip_cons_cons,List.forall_mem_cons,ih]
      exact and_congr eq_comm Iff.rfl

variable [DecidableEq K] [Fintype K] [Fintype V]

def reply (ks : List K) (t : Term V K) (j : ℕ) (p : Word) : Word :=
  (digits (2 * Fintype.card V + 1) 2 (count ks t p j)).map fun a => decide (a = 1)

theorem reply_length (ks : List K) (t : Term V K) (j : ℕ) (p : Word) :
    (reply ks t j p).length = 2 * Fintype.card V + 1 := by
  rw [reply,List.length_map,digits_length]

def walk (ks : List K) (t : Term V K) (j : ℕ) :=
  BinaryIndex.run (reply ks t j) (table ks t).width

variable [DecidableEq V] {t : Term V K} {ks : List K}

theorem width_eq (ks : List K) (t : Term V K) :
    (table ks t).width = (questions ks t).length := by
  induction t with
  | empty i => rfl
  | leaf v i => rfl
  | paint i j t ih => exact ih
  | link i j t ih => exact ih
  | fork l r il ir =>
    change (table ks l).width + (table ks r).width +
      (ks.length * ks.length + ks.length * ks.length) = _
    rw [il,ir,questions]
    simp only [List.length_append,List.length_map,List.length_product]

variable {D : V → V → Prop} {lt : V → V → Prop} [DecidableRel lt] [IsStrictOrder V lt]

theorem reply_correct (term : t.Presents true D) (reach : ∀ x y, lt x y ↔ Relation.TransGen D x y)
    (all : ∀ i, i ∈ ks) (j : ℕ) :
    BinaryIndex.Answers (reply ks t j) (questions ks t)
      (fun d => (fiber id (family ks t lt [] j) d).card) := by
  intro p hp
  rw [reply,Slots.Machine.value_digits _ _ (count_bound term reach all p j),count_eq term reach all]
  apply congrArg Finset.card
  ext S
  have eq : p <+: answers ks t S ↔ accepts id ((questions ks t).zip p).reverse S := by
    have h : p.length ≤ (answers ks t S).length := by
      simpa only [answers,List.length_map] using hp
    rw [← agrees_prefix,and_iff_right h]
    exact zip_agrees _ _ _
  have nil : [] <+: answers ks t S := ⟨_,rfl⟩
  simp only [family,mem_filter,mem_fiber,eq,nil,true_and]
  tauto

theorem inverse (term : t.Presents true D) (reach : ∀ x y, lt x y ↔ Relation.TransGen D x y)
    (all : ∀ i, i ∈ ks) (j : ℕ) :
    let rank := fun S => (walk ks t j false (answers ks t S)).2
    let read := fun i => (walk ks t j true i).1
    (∀ S ∈ family ks t lt [] j, value (rank S) < count ks t [] j ∧
      read (rank S) = answers ks t S) ∧
    ∀ i, value i < count ks t [] j → ∃ S ∈ family ks t lt [] j,
      value (rank S) = value i ∧ read i = answers ks t S := by
  let s := family ks t lt [] j
  let c := fun d => (fiber id s d).card
  have ans := reply_correct term reach all j
  have seek (i : Word) :
      (walk ks t j true i).1 = unrank c (questions ks t) [] (value i) := by
    rw [walk,width_eq]
    exact BinaryIndex.seek_eq ans i
  have rank (S : V → V → Bool) :
      value (walk ks t j false (answers ks t S)).2 =
        PrefixRank.rank id c S (questions ks t) [] := by
    rw [walk,width_eq]
    exact BinaryIndex.rank_eq id S ans
  have sep : Separates ((questions ks t).map id) s := by
    rw [List.map_id]
    exact questions_separate all (covers_arc reach) (fun x y e => (reach x y).mpr (.single e))
      term s (fun _ h => (mem_filter.mp h).2.1)
  have total : count ks t [] j = c [] := by
    rw [count_eq term reach all]
    exact congrArg Finset.card (fiber_nil id s).symm
  obtain ⟨forward,back⟩ := PrefixRank.inverse id s c (fun _ => rfl) (questions ks t) sep
  dsimp only
  rw [total]
  constructor
  · intro S mem
    rw [seek,rank]
    exact forward S mem
  · intro i hi
    obtain ⟨S,mem,eq,bits⟩ := back (value i) hi
    exact ⟨S,mem,(rank S).trans eq,(seek i).trans bits⟩

end
end HasseJump.Clique.Verifier.Counter
