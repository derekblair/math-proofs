import MathProofs.DyadicRank.StoredBuildJoinRun
import MathProofs.DyadicRank.StoredBuildBlockProgram

/-! A reusable program accepts arbitrary scratch contents and restores
the input sites. Relocation also protects the live scratch prefix. -/
namespace DyadicRank.StoredPad
open StoredJet (Program Site)
open StoredBuild.Block (move shift shift_injective shift_first shift_avoids run_move outside)
open Tape (run)
open Tape.Formula (File slot)
open Tape.Ram (SimpleCode)
variable {n p : ℕ} {R : Type} [CommRing R]

def Computes (P : Program n p) (v : Site n p → R) (z : R) : Prop :=
  ∀ x : File (Site n p) P.k → R, (∀ i, x (.inl i) = v i) →
    (∀ i, run P.code x (.inl i) = v i) ∧ run P.code x (slot (Site n p) P.k 0) = z

def Fits (P : Program n p) (L : ℕ) : Prop :=
  SimpleCode P.code ∧ P.code.length ≤ L ∧ P.k+1 ≤ L

theorem Computes.relocate {P : Program n p} {v : Site n p → R} {z : R}
    (h : Computes P v z) {s k : ℕ} (hs : s+P.k ≤ k)
    (x : File (Site n p) k → R) (hx : ∀ i, x (.inl i) = v i) :
    let y := run (move (shift k s) P.code) x
    (∀ i, y (.inl i) = v i) ∧ (∀ j < s, y (slot (Site n p) k j) = x (slot (Site n p) k j)) ∧
      y (slot (Site n p) k s) = z := by
  let e : File (Site n p) P.k → File (Site n p) k := shift k s
  have hi : Function.Injective e := shift_injective hs
  obtain ⟨ha,hb⟩ := h (x ∘ e) hx
  refine ⟨fun i => (run_move hi P.code x (.inl i)).trans (ha i),
    fun j hj => outside e P.code x _ (shift_avoids hs hj),?_⟩
  rw [← shift_first (Site n p) P.k k s]
  exact (run_move hi P.code x (slot (Site n p) P.k 0)).trans hb

def empty (n p : ℕ) : Program n p :=
  ⟨0,[(slot (Site n p) 0 0,.const 0)]⟩

theorem empty_eq (v : Site n p → R) : Computes (empty n p) v 0 := by
  unfold empty
  intro x hx
  constructor
  · intro i
    simp only [run,Tape.eval]
    rw [Function.update_of_ne (show Sum.inl i ≠ slot (Site n p) 0 0 by simp [slot]),hx]
  · simp only [run,Tape.eval,Int.cast_zero,Function.update_self]

theorem empty_fits (n p : ℕ) : Fits (empty n p) 1 :=
  ⟨SimpleCode.single (slot (Site n p) 0 0) (.const 0) (Or.inl rfl),le_rfl,le_rfl⟩

end DyadicRank.StoredPad
