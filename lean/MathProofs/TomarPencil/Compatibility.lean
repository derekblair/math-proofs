import MathProofs.TomarPencil.Rows
import Mathlib.Data.Nat.Bitwise

/-! A bit represents an unordered pair of distinct secants. The catalog gives the
possible bit masks for each of four directions, in order of increasing list size. -/
namespace TomarPencil
open Finset

/-- A chart identifier and the four candidate lists. The identifier records the three
packet masks and the index in the ordered product of their normalized grids. -/
structure Entry where
  packet : ℕ × ℕ × ℕ
  ordinal : ℕ
  choices : List (List ℕ)

/-- Reject precisely when every next choice either repeats a pair or leads to rejection. -/
def reject : List (List ℕ) → ℕ → Bool
  | [], _ => false
  | r :: rest, used => r.all fun m => (m &&& used != 0) || reject rest (m ||| used)

def checked (e : Entry) : Bool := e.choices.length == 4 && reject e.choices 0

namespace Pencil
variable {P L : Type*} [DecidableEq P] {A : Arc P L}
variable (D : Pencil A) (key : ℕ → L × L)

/-- A bit is witnessed by its two distinct lines in one outside row on this radial. -/
def Supports (d : L) (i : ℕ) : Prop :=
  ∃ p ∉ A.K, d ∈ A.pencil p ∧ (key i).1 ∈ A.pencil p ∧
    (key i).2 ∈ A.pencil p ∧ (key i).1 ≠ (key i).2

def Radial (d : L) : Prop := d ∈ A.pencil D.o ∧ D.inside d = 1

/-- The very same line pair is used for a bit position in all four lists. -/
inductive Realizes : List (List ℕ) → List L → Prop
  | nil : Realizes [] []
  | cons {ds : List L} {r : List ℕ} {rs : List (List ℕ)} {m : ℕ} {d : L} :
    D.Radial d → d ∉ ds → m ∈ r →
    (∀ i, m.testBit i = true → Supports (A := A) key d i) →
    Realizes rs ds → Realizes (r :: rs) (d :: ds)

theorem supported_once {d e : L} {i : ℕ}
    (hd : D.Radial d) (he : D.Radial e)
    (u : Supports (A := A) key d i) (v : Supports (A := A) key e i) : d = e := by
  obtain ⟨p,hp,hdp,a,b,hn⟩ := u
  obtain ⟨q,hq,heq,c,f,_⟩ := v
  by_contra ne
  exact hn (D.orthogonal hp hq hdp heq (A.mem_pencil.mp hd.1).2
    (A.mem_pencil.mp he.1).2 ne a b c f)

theorem compatible {rs : List (List ℕ)} {ds : List L} (h : D.Realizes key rs ds)
    (used : ℕ) (hu : ∀ i, used.testBit i = true →
      ∃ e, D.Radial e ∧ e ∉ ds ∧ Supports (A := A) key e i) : reject rs used = false := by
  induction h generalizing used with
  | nil => rfl
  | @cons ds r rs m d hd hn hm hs _ ih =>
    have sep : m &&& used = 0 := by
      apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.testBit_and, Nat.zero_testBit]
      by_cases hm' : m.testBit i = true
      · by_cases ht : used.testBit i = true
        · obtain ⟨e,he,ne,se⟩ := hu i ht
          exact (ne (List.mem_cons.mpr (Or.inl
            (D.supported_once key he hd se (hs i hm'))))).elim
        · simp [ht]
      · simp [hm']
    have rest := ih (m ||| used) (by
      intro i hi
      rw [Nat.testBit_or, Bool.or_eq_true] at hi
      rcases hi with hi | hi
      · exact ⟨d,hd,hn,hs i hi⟩
      · obtain ⟨e,he,ne,se⟩ := hu i hi
        exact ⟨e,he,fun hh => ne (List.mem_cons_of_mem d hh),se⟩)
    rw [reject]
    apply Bool.eq_false_iff.mpr
    intro h
    have t := List.all_eq_true.mp h m hm
    simp [sep,rest] at t

/-- Membership in the residual catalog includes realization of actual line-pair
masks. Catalog completeness is a separate mathematical obligation. -/
def Located (C : List Entry) : Prop :=
  ∃ e ∈ C, ∃ tags : ℕ → L × L, ∃ ds : List L, D.Realizes tags e.choices ds

theorem exclude_checked {C : List Entry} (hc : ∀ e ∈ C, checked e = true) :
    ¬ D.Located C := by
  rintro ⟨e,he,tags,ds,h⟩
  have good := D.compatible tags h 0 (by simp)
  have bad := hc e he
  simp [checked,good] at bad

end Pencil
end TomarPencil
