import MathProofs.DyadicRank.MomentPackedScan
import MathProofs.DyadicRank.MomentScatterRun

/-! The names and the accumulating column share a bank. At each
vertex read the current name and the old bin from that bank.
The last coordinate of Work carries arithmetic columns. -/
noncomputable section
namespace DyadicRank.MomentPacked
open Arena (narrow)
open Batch (bits)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank Window)
variable {n k l w : ℕ} {a : Bank}

def observe (l n w : ℕ) (u : Work) : MomentScatter.Bank n w :=
  (view l n w u.1,u.2.2)

def bump (k l w : ℕ) (v : Fin n → ℕ) (u : Work) (x : Fin n) : Work :=
  let i := (see k n u.1).tag x
  let z := Bits.adc w (view l n w u.1 i).val (v x) 0
  (edit l i (narrow w z.1) u.1,u.2.1+(bits n+2*w),u.2.2+z.2)

theorem name_keep {b : Bank} {t : ℕ} (e : Window l t a b) (hd : heads k n ≤ l) :
    (see k n b).tag = (see k n a).tag :=
  congrArg tagged (keep (n := n) (k := k) (w := bits n) e (Or.inl hd))

theorem bump_spec (v : Fin n → ℕ) (u : Work) (x : Fin n) (ha : l+n*w ≤ u.1.size) :
    Window l (l+n*w) u.1 (bump k l w v u x).1 ∧
    observe l n w (bump k l w v u x) =
      MomentScatter.push w (see k n u.1).tag v (observe l n w u) x := by
  let i := (see k n u.1).tag x
  let z := Bits.adc w (view l n w u.1 i).val (v x) 0
  obtain ⟨e,r⟩ := edit_spec i (narrow w z.1) ha
  exact ⟨e,Prod.ext r rfl⟩

theorem fold_spec (v : Fin n → ℕ) (hd : heads k n ≤ l)
    (xs : List (Fin n)) (u : Work) (ha : l+n*w ≤ u.1.size) :
    let y := xs.foldl (bump k l w v) u
    Window l (l+n*w) u.1 y.1 ∧
    observe l n w y =
      xs.foldl (MomentScatter.push w (see k n u.1).tag v) (observe l n w u) ∧
    y.2.1 = u.2.1+xs.length*(bits n+2*w) := by
  induction xs generalizing u with
  | nil => exact ⟨Window.refl _ _ _,rfl,by simp⟩
  | cons x xs ih =>
    obtain ⟨e,r⟩ := bump_spec (k := k) v u x ha
    obtain ⟨f,t,c⟩ := ih (bump k l w v u x) (ha.trans_eq e.size.symm)
    rw [name_keep e hd,r] at t
    refine ⟨e.trans f,t,c.trans ?_⟩
    change u.2.1+(bits n+2*w)+xs.length*(bits n+2*w) =
      u.2.1+(x :: xs).length*(bits n+2*w)
    rw [List.length_cons,Nat.succ_mul xs.length]
    ac_rfl

def scatter (k l w : ℕ) (v : Fin n → ℕ) (a : Bank) :=
  let t := seed l (MomentScatter.zero n w).1 a
  (List.finRange n).foldl (bump k l w v) (t.1,t.2,0)

theorem scatter_spec (v : Fin n → ℕ) (hd : heads k n ≤ l)
    (ha : l+n*w ≤ a.size) (hv : (∑ x, v x) < 2^w) :
    let y := scatter k l w v a
    Window l (l+n*w) a y.1 ∧
    (∀ i, (view l n w y.1 i).val = MomentScatter.total (see k n a).tag v i) ∧
    y.2 = (n*(bits n+3*w),n*w) := by
  let z := seed l (MomentScatter.zero n w).1 a
  obtain ⟨e,r,c⟩ := seed_spec (MomentScatter.zero n w).1 ha
  obtain ⟨f,t,d⟩ := fold_spec v hd (List.finRange n) (z.1,z.2,0) (ha.trans_eq e.size.symm)
  have hz : observe l n w (z.1,z.2,0) = MomentScatter.zero n w := Prod.ext r rfl
  have he : (see k n z.1).tag = (see k n a).tag := name_keep e hd
  change observe l n w (scatter k l w v a) =
    (List.finRange n).foldl (MomentScatter.push w (see k n z.1).tag v)
      (observe l n w (z.1,z.2,0)) at t
  rw [he,hz,← MomentScatter.collect] at t
  obtain ⟨hb,hc⟩ := MomentScatter.collect_spec w (see k n a).tag v hv
  refine ⟨e.trans f,?_,Prod.ext (d.trans ?_) ((congrArg Prod.snd t).trans hc)⟩
  · intro i
    change ((observe l n w (scatter k l w v a)).1 i).val = _
    rw [t,hb]
  · change z.2+(List.finRange n).length*(bits n+2*w) = _
    rw [List.length_finRange,show z.2 = n*w from c]
    ring

end DyadicRank.MomentPacked
