import MathProofs.ATSPCore.OverlayBits

/-! Sequential search and recovery on the full set of labels.
The continuation charge depends on the returned mask and is incurred once. -/
noncomputable section
namespace ATSPCore.Meter
open Finset Circuit
open scoped Classical
variable {V I X Y : Type} {b L k m n a t u p q w : ℕ}

variable [Fintype V] [Fintype I]
local notation "N₀" => Fintype.card V
local notation "A₀" => Fintype.card I

def resumeBill (_a : Instance V I b) (L : ℕ) : Option (Mask V) → ℕ × ℕ
  | none => (outWidth N₀ b+2,outWidth N₀ b+2)
  | some s =>
    let S := subsetOf s
    let m := (univ \ S).card
    let g := dispatchCap N₀ A₀ b (cap V L) m
    let p := lowFee N₀ A₀ b + Emit.prep N₀ A₀ b
    (p + scale N₀ S.card m A₀ (cap V L)*g,p+g)

def continueOn (c : Kit V I b L) (d : Detector V I b)
    (x : Address V I b → Bool) : Option (Mask V) → Run (Scalar (outWidth N₀ b))
  | none => literal _ none
  | some s => withOverlay c d x s

def recoverRun (c : Kit V I b L) (d : Detector V I b)
    (x : Address V I b → Bool) (r : Run (Option (Mask V))) :=
  r.seq (N₀+1) fun z => Run.pre 1 1 (continueOn c d x z)

theorem recover_ok (c : Kit V I b (cap V L)) {d : Detector V I b} (hd : Detects d)
    (a : Instance V I b) {r : Run (Option (Mask V))} (h : SearchAnswer a L m r.value)
    (ht : r.ticks ≤ t) (hp : r.peak ≤ p) :
    let z := optimizeAfter a L r.value
    let u := resumeBill a L r.value
    (if ∃ S, Fits (a.N.Admits a.w L) univ m S then Answer a.w z else z = none) ∧
    Models (recoverRun c d (fields a) r) z (t+(1+u.1)) (max p (N₀+1+(1+u.2))) := by
  have run (x : Option (Mask V)) :
      Models (continueOn c d (fields a) x) (optimizeAfter a L x)
        (resumeBill a L x).1 (resumeBill a L x).2 := by
    cases x with
    | none => exact missing_ok _
    | some s => exact overlay_ok c hd a s
  have e := (run r.value).pre 1 1
  exact ⟨after_search h,e.value,e.safe,Nat.add_le_add ht e.work,
    max_le_max hp (Nat.add_le_add_left e.liveBits _)⟩

end ATSPCore.Meter
