import MathProofs.PolyspacePoset.SumExchange

/-! Local incidence identities. The two labels may exchange their
positions but retain their original predecessor and successor sets. -/
namespace PolyspacePoset.Volume
open Finset
variable {α : Type} [DecidableEq α] [PartialOrder α] [DecidableLT α]

def low (v : List α) (H : Finset α) (a x : α) := below v x (.lo (predSet H a))
def high (v : List α) (H : Finset α) (a x : α) := below v x (.hi (succSet H a))
def between (v : List α) (H : Finset α) (a x : α) := high v H a x ∧ ¬low v H a x

def acceptsUnit (v : List α) (H : Finset α) : Component α → Prop
  | .single a => between v H a a
  | .pair a b => between v H a a ∧ between v H b b ∧ v.idxOf a < v.idxOf b

def openGate (v : List α) (H : Finset α) (a b : α) :=
  separates v ⟨succSet H a,predSet H b,true⟩

noncomputable def pairScore (v : List α) (H : Finset α) (a b x y : α) :=
  let A := fun z => flag (low v H a z)
  let B := fun z => flag (high v H a z)
  let C := fun z => flag (low v H b z)
  let D := fun z => flag (high v H b z)
  2*(B x - A x)*(D y - C y) -
    if openGate v H a b then B x*B y + C x*C y - 2*B x*C y else 0

variable {H : Finset α} {v : List α} {a b x y : α}

theorem diff_flag {p q : Prop} (h : q → p) : flag p - flag q = flag (p ∧ ¬q) := by
  by_cases k : q
  · rw [flag_yes k,flag_yes (h k),flag_no (fun g => g.2 k),sub_self]
  · rw [flag_no k,sub_zero,and_iff_left k]

theorem band (core : respects v H) (a x : α) :
    flag (high v H a x) - flag (low v H a x) = flag (between v H a x) := by
  apply diff_flag
  rintro ⟨z,hz,k⟩ y hy
  obtain ⟨zm,za⟩ := mem_filter.mp hz
  obtain ⟨ym,ay⟩ := mem_filter.mp hy
  exact k.trans (core z zm y ym (za.trans ay))

theorem singleton_score (core : respects v H) (a : α) :
    contribution H v (.single a) = 2 * flag (between v H a a) := by
  rw [← band core]
  simp [contribution,alternatives,incidence,members,meets,low,high,flag_yes]
  ring

theorem raw_pair (v : List α) (H : Finset α) (a b : α) :
    contribution H v (.pair a b) = pairScore v H a b a b := by
  unfold pairScore
  have same (k : Bool) : separates v ⟨succSet H a,predSet H b,k⟩ = openGate v H a b := rfl
  cases e : openGate v H a b <;>
    simp [contribution,alternatives,incidence,members,meets,low,high,same,e,
      flag_yes,flag_no,flag_and] <;> ring

theorem gate_overlap (h : openGate v H a b = true) (x : α) :
    low v H b x → high v H a x := by
  rintro ⟨z,hz,k⟩ y hy
  exact k.trans (of_decide_eq_true h z hz y hy)

theorem crossed (lt : a < b) (xy : v.idxOf x < v.idxOf y) :
    (between v H a y ∧ between v H b x) ↔
      (high v H a x ∧ ¬low v H b x) ∧ (high v H a y ∧ ¬low v H b y) := by
  constructor
  · rintro ⟨⟨a',_⟩,⟨_,b'⟩⟩
    exact ⟨⟨fun z hz => xy.trans (a' z hz),b'⟩,a',fun ⟨z,hz,k⟩ => b' ⟨z,hz,xy.trans k⟩⟩
  · rintro ⟨⟨ax,bx⟩,ay,_⟩
    refine ⟨⟨ay,?_⟩,⟨?_,bx⟩⟩
    · rintro ⟨z,hz,k⟩
      obtain ⟨m,r⟩ := mem_filter.mp hz
      exact bx ⟨z,mem_filter.mpr ⟨m,r.trans lt⟩,xy.trans k⟩
    · intro z hz
      obtain ⟨m,r⟩ := mem_filter.mp hz
      exact ax _ (mem_filter.mpr ⟨m,lt.trans r⟩)

theorem overlap_open (h : high v H a x ∧ ¬low v H b x) : openGate v H a b = true := by
  apply decide_eq_true
  intro z hz y hy
  exact lt_of_le_of_lt (le_of_not_gt fun k => h.2 ⟨z,hz,k⟩) (h.1 y hy)

theorem sym_score (core : respects v H) (lt : a < b) (xy : v.idxOf x < v.idxOf y) :
    pairScore v H a b x y + pairScore v H a b y x =
      2 * flag (between v H a x) * flag (between v H b y) := by
  unfold pairScore
  dsimp only
  cases k : openGate v H a b with
  | false =>
    have no : ¬ (high v H a x ∧ ¬low v H b x) := fun h => by
      simpa [k] using overlap_open h
    have z : flag (between v H a y) * flag (between v H b x) = 0 := by
      rw [← flag_and,crossed lt xy,flag_no (fun h => no h.1)]
    simp only [Bool.false_eq_true,ite_false,band core]
    linear_combination 2 * z
  | true =>
    have z : flag (between v H a y) * flag (between v H b x) =
        (flag (high v H a x) - flag (low v H b x)) *
        (flag (high v H a y) - flag (low v H b y)) := by
      rw [← flag_and,crossed lt xy,diff_flag (gate_overlap k _),diff_flag (gate_overlap k _),flag_and]
    simp only [ite_true,band core]
    linear_combination 2 * z

end PolyspacePoset.Volume
