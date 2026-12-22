import MathProofs.PrescribedCDC.LeafProduct

/-!
# Checking that the witness sheet covers every thin operand

The column test may skip a row if it exhibits a complete line.
For every other live position there must be a witness at every mark.
-/

namespace MarkedTreeCut.FivePalette.Register.Packed
open Finset

def anyWord {α : Type} (f : α → ℕ) (xs : List α) :=
  xs.foldr (fun x z => f x ||| z) 0

def everyWord {α : Type} (f : α → ℕ) (xs : List α) :=
  xs.foldr (fun x z => f x &&& z) frame

theorem some_set {α : Type} {f : α → ℕ} {xs : List α} {q : ℕ}
    (h : (anyWord f xs).testBit q = true) : ∃ x ∈ xs, (f x).testBit q = true := by
  induction xs with
  | nil => simp [anyWord] at h
  | cons x xs ih =>
    change (f x ||| anyWord f xs).testBit q = true at h
    rw [Nat.testBit_or,Bool.or_eq_true_iff] at h
    rcases h with h|h
    · exact ⟨x,List.mem_cons_self ..,h⟩
    · obtain ⟨y,hy,hf⟩ := ih h
      exact ⟨y,List.mem_cons_of_mem _ hy,hf⟩

theorem all_set {α : Type} {f : α → ℕ} {xs : List α} {q : ℕ}
    (h : (everyWord f xs).testBit q = true) {x : α} (hx : x ∈ xs) :
    (f x).testBit q = true := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    change (f y &&& everyWord f ys).testBit q = true at h
    rw [Nat.testBit_and,Bool.and_eq_true] at h
    rcases List.mem_cons.mp hx with rfl|hx'
    · exact h.1
    · exact ih h.2 hx'

def nibbles := (List.range 16).map bits

theorem nibble_mem : ∀ u : Nibble, u ∈ nibbles := by decide +kernel

noncomputable def completeLines (f : Nibble → Nibble → Point) :=
  anyWord (fun x => everyWord (fun y => raw (index (f x y))) nibbles) nibbles

noncomputable def richBits := completeLines coords ||| completeLines (fun v u => coords u v)

theorem line {a : Row} {q : ℕ} (ha : Field a q) (f : Nibble → Nibble → Point)
    (h : (completeLines f).testBit q = true) : ∃ x, ∀ y, f x y ∈ a.points := by
  obtain ⟨x,_,hx⟩ := some_set h
  refine ⟨x,fun y => ?_⟩
  rw [ha.points]
  exact mem_filter.mpr ⟨mem_univ _,all_set hx (nibble_mem y)⟩

theorem rich_of_bit {a : Row} {q : ℕ} (ha : Field a q)
    (h : richBits.testBit q = true) : a.Rich := by
  rw [richBits,Nat.testBit_or,Bool.or_eq_true_iff] at h
  exact h.elim (fun l => .inr (line ha _ l)) (fun l => .inl (line ha _ l))

def flags (i : Marks) (gs : List Group) : ℕ :=
  anyWord (fun g => anyWord (fun x => 1 <<< src x) g.refs) (gs.filter (fun g => g.i == i))

def Covers (gs : List Group) : Prop :=
  ∀ i : Marks, active &&& (richBits ||| flags i gs) = active

noncomputable instance (gs : List Group) : Decidable (Covers gs) := by unfold Covers; infer_instance

theorem sheet_joins {gs : List Group} (ok : ∀ g ∈ gs, Verified g) (cover : Covers gs)
    {a : Row} (ha : a ∈ rest) : LeafJoins rows a := by
  obtain ⟨q,f⟩ := field_of_mem ha
  intro thin i
  have hit := congrArg (fun n : ℕ => n.testBit q) (cover i)
  have nt := Bool.eq_false_iff.mpr (mt (rich_of_bit f) thin)
  have hf : (flags i gs).testBit q = true := by
    simpa only [Nat.testBit_and,Nat.testBit_or,f.present,nt,Bool.true_and,Bool.false_or] using hit
  obtain ⟨g,hg,hgx⟩ := some_set hf
  obtain ⟨x,hx,loc⟩ := some_set hgx
  have same : src x = q := by
    simpa only [Nat.one_shiftLeft,Nat.testBit_two_pow,decide_eq_true_eq] using loc
  obtain ⟨hg',hi⟩ := List.mem_filter.mp hg
  have order : g.i = i := eq_of_beq hi
  subst q
  subst i
  exact .inr (group_correct (ok _ hg') hx f)

end MarkedTreeCut.FivePalette.Register.Packed
