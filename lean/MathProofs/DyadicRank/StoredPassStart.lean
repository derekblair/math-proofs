import MathProofs.DyadicRank.StoredPassRun
import MathProofs.DyadicRank.StoredPassBank

/-! Only the sorted keys and pool need be resident. The initial
square is filled in one sweep over arbitrary previous contents. -/
noncomputable section
namespace DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
open Site Action Code

def initSquare (a : ℕ) := loop (fun k =>
  write (mat k) (if k/a = k%a then 1 else 0) (done ())) (List.range (a*a))

def startup (a : ℕ) := (List.range (a*a)).map fun k => wr (mat k)

theorem startup_safe (a m : ℕ) : Safe a m (startup a) := by
  intro u hu
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hu
  exact List.mem_range.mp hk

theorem initialize_spec {w : ℕ} (hw : 1 < 2^w) (a : ℕ) (h : Store) :
    ∃ g, Steps w (initSquare a) h () g (startup a) ∧
      Square a g (identity a) ∧ (∀ s, (∀ j < a*a, s ≠ mat j) → g s = h s) := by
  unfold initSquare startup Square
  rw [List.map_eq_flatMap]
  refine sweep mat _ _ _ (fun _ _ e => Site.mat.inj e) ?_
  intro k hk u _
  rw [identity,read_cell _ _ hk]
  refine .put ?_ .stop
  split <;> omega

def launch (q a m : ℕ) := seq (fun _ => program q a m m 0 0) (initSquare a)

def orderedKeys (ks : List ℕ) := ks.mergeSort (fun x y => x ≤ y)

variable {l : Frame} {b : Bank} {xs : List ℕ} {h g : Store} {w a r p : ℕ}

theorem File.fits {ks : List ℕ} (hf : File (peek l b) p ks) : ∀ k ∈ ks, k < 2^l.w := by
  induction ks generalizing p with
  | nil => simp
  | cons k ks ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl|hx
    · rw [← hf.1]
      exact (Sieve.Pinned.Discovery.Bitmap.Slab.fetch l.w (start l (key p)) b).1.isLt
    · exact ih hf.2 x hx

theorem Output.readback {es : List Record} (ho : Output l.a h r xs es)
    (hi : Image l h b) (hr : r + xs.length ≤ l.a) :
    Output l.a (peek l b) r xs es := by
  induction xs generalizing r es with
  | nil => cases es <;> exact ho
  | cons x xs ih =>
    cases es with
    | nil => exact ho.elim
    | cons e es =>
      rw [Output] at ho
      rw [List.length_cons] at hr
      have hl : (r+1)*(l.a+1) ≤ l.a*(l.a+1) := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.succ_mul] at hl
      refine ⟨⟨(hi.view (idSlot r) (by unfold Fits; omega)).trans ho.1.name,
        (hi.view (record (r*(l.a+1))) (by unfold Fits; omega)).trans ho.1.target,
        fun y hy => ?_⟩,ih ho.2 (by omega)⟩
      exact (hi.view (record (r*(l.a+1)+1+y)) (by unfold Fits; omega)).trans (ho.1.normal y hy)

end DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine
