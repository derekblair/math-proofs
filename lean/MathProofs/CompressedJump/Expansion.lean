import Mathlib.Order.Prod.Lex.Basic
import MathProofs.CompressedJump.Literal

/-!
# Passage between chain types and distinct labels

The second coordinate is the number of later copies of this type. Reverse
the natural order on that coordinate so that each chain is read in order.
-/
namespace CompressedJump

abbrev Label (α : Type*) := α ×ₗ Natᵒᵈ

variable {α : Type*}

def letter (x : Label α) : α := (ofLex x).1

def label (a : α) (i : Nat) : Label α := toLex (a, OrderDual.toDual i)

theorem label_eq {a b : α} {i j : Nat} : label a i = label b j ↔ a = b ∧ i = j := by
  simp [label]

theorem all_labels (x : Label α) : ∃ a i, x = label a i :=
  ⟨(ofLex x).1, OrderDual.ofDual (ofLex x).2, rfl⟩

variable [DecidableEq α]

def number : List α → List (Label α)
  | [] => []
  | x :: s => label x (s.count x) :: number s

@[simp] theorem project_number (w : List α) : (number w).map letter = w := by
  induction w with
  | nil => rfl
  | cons x w ih => rw [number, List.map_cons, ih]; rfl

theorem mem_number (a : α) (i : Nat) (s : List α) :
    label a i ∈ number s ↔ i < s.count a := by
  induction s with
  | nil => simp [number]
  | cons x s ih =>
    rw [number, List.mem_cons, label_eq, ih]
    by_cases eq : a = x
    · subst x; simp; omega
    · simp [eq, Ne.symm eq]

theorem number_nodup (w : List α) : (number w).Nodup := by
  induction w with
  | nil => exact List.nodup_nil
  | cons x w ih => simp [number, mem_number, ih]

theorem number_perm {u v : List α} (e : u.Perm v) : (number u).Perm (number v) := by
  apply (List.perm_ext_iff_of_nodup (number_nodup _) (number_nodup _)).mpr
  intro x
  obtain ⟨a,i,rfl⟩ := all_labels x
  rw [mem_number, mem_number, e.count_eq]

variable [PartialOrder α]

theorem number_legal {w : List α} (h : Legal w) : Legal (number w) := by
  induction w with
  | nil => exact legal_nil
  | cons x w ih =>
    rw [number, legal_cons]
    refine ⟨?_,ih (legal_cons.mp h).2⟩
    intro y hy lt
    obtain ⟨a,i,rfl⟩ := all_labels y
    have hi := (mem_number a i w).mp hy
    change label a i < label x (w.count x) at lt
    rcases Prod.Lex.lt_iff.mp lt with ax | ⟨eq,rev⟩
    · exact (legal_cons.mp h).1 a (List.count_pos_iff.mp (by omega)) ax
    · change a = x at eq
      change w.count x < i at rev
      subst x; omega

omit [DecidableEq α] in
theorem project_legal {u : List (Label α)} (h : Legal u) : Legal (u.map letter) := by
  apply List.pairwise_map.mpr
  exact List.Pairwise.imp (fun {_ _} ok lt => ok (Prod.Lex.lt_iff.mpr (.inl lt))) h

variable [DecidableLE α] [DecidableLE (Label α)]

omit [DecidableEq α] in
theorem project_score {u : List (Label α)} (h : Legal u) :
    jumps (u.map letter) = jumps u := by
  induction u with
  | nil => rfl
  | cons x u ih =>
    specialize ih (legal_cons.mp h).2
    cases u with
    | nil => rfl
    | cons y u =>
      have le : x ≤ y ↔ letter x ≤ letter y := by
        refine ⟨Prod.Lex.monotone_fst _ _,fun xy => Prod.Lex.le_iff'.mpr ⟨xy,?_⟩⟩
        intro eq
        exact le_of_not_gt fun lt => (legal_cons.mp h).1 y (by simp)
          (Prod.Lex.lt_iff.mpr (.inr ⟨eq.symm,lt⟩))
      simp only [List.map_cons, jumps, score_cons, edge, Nat.zero_add, le] at ih ⊢
      rw [ih]

/-- A maximizing extension of the actual labelled poset projects to a
maximizer among all type words with the prescribed multiplicities. -/
theorem expanded_optimum {L : α → Nat} (w : List α) (hw : Fits L w) :
    ∃ (r : Label α → Nat) (u : List (Label α)), Priority.Ranking r (number w) ∧
      u.Perm (number w) ∧ Legal u ∧ Priority.Greedy r none u ∧
      Fits L (u.map letter) ∧ jumps (u.map letter) = jumps u ∧
      ∀ v, Fits L v → jumps v ≤ jumps (u.map letter) := by
  obtain ⟨r,hr,⟨u,eu,hu,gu⟩,win⟩ :=
    Priority.literal_optimum (number w) (number_legal hw.1) (number_nodup w)
  have ep := eu.map letter
  rw [project_number] at ep
  refine ⟨r,u,hr,eu,hu,gu,⟨project_legal hu,fun a => (ep.count_eq a).trans (hw.2 a)⟩,
    project_score hu,?_⟩
  intro v hv
  have ev : v.Perm w := List.perm_iff_count.mpr fun a => (hv.2 a).trans (hw.2 a).symm
  have hv' := number_legal hv.1
  have eq := project_score hv'
  rw [project_number] at eq
  rw [eq, project_score hu]
  exact win u eu hu gu _ (number_perm ev) hv'

end CompressedJump
