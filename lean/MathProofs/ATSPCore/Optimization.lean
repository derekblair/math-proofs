import MathProofs.ATSPCore.LayerRun

/-! The entire streamed optimization, including the two numeric loops.
Only one branch and the pending partial minima are live at once. -/
noncomputable section
namespace ATSPCore.Meter
open Finset Circuit
open scoped Classical
variable {V I X Y : Type} {b L k m n a t u p q w : ℕ}

def rangeCap (n b p : ℕ) := scanCost n b + n*p + p

def workCap (n a b L k : ℕ) :=
  ledger n a L + rangeCap (n+1) (outWidth n b)
    (rangeCap ((L+1)*n+1) (outWidth n b) (layerCap n a b L k))

variable [Fintype V] [Fintype I]
local notation "N₀" => Fintype.card V
local notation "A₀" => Fintype.card I
variable (c : Kit V I b L) (j : Job V I b) (dta : Packet V I b) (S : Finset V)

def optimize :=
  let m := (univ \ S).card
  let h := (L+1)*m
  Run.pre (ledger N₀ A₀ L) (ledger N₀ A₀ L)
    (fold c.big (range (m+1)).toList fun d =>
      fold c.big (range (h+1-d)).toList fun s =>
        layer c dta S d s (levels S L))

theorem optimize_ok (h : Leads S.card (univ \ S).card L w) :
    let k := levels S L
    FitsRun (optimize c j S) (Stream.optimize j.N S L)
      (w*loadFactor N₀ A₀ L k) (workCap N₀ A₀ b L k) := by
  have pos := positive_mul h.pos (load_pos N₀ A₀ L (levels S L))
  dsimp only [optimize,Stream.optimize,workCap]
  apply FitsRun.pay _ pos
  apply scan_bound _ _ _ _ _ pos
  · intro d hd
    have size : (range ((L+1)*(univ \ S).card+1-d)).card ≤ (L+1)*N₀+1 := by
      rw [card_range]
      exact (Nat.sub_le ..).trans (Nat.succ_le_succ (Nat.mul_le_mul_left _ (card_le_univ _)))
    apply scan_bound _ _ _ _ size pos
    intro s hs
    rw [mem_range] at hd hs
    exact layer_ok c j h (by omega) (by omega)
  rw [card_range]
  exact Nat.succ_le_succ (card_le_univ _)

def limit (V I : Type) [Fintype V] [Fintype I] (S : Finset V) (b L : ℕ) :=
  workCap (Fintype.card V) (Fintype.card I) b L (levels S L)

theorem resources (B : ℚ) (bound : ∀ d s, d ≤ (univ \ S).card →
    d+s ≤ (L+1)*(univ \ S).card → branch S.card (univ \ S).card d s ≤ B) :
    let r := optimize c j S
    let z := Stream.optimize j.N S L
    let g := limit V I S b L
    r.value = packed (outWidth N₀ b) z ∧ Safe (outWidth N₀ b) z ∧
    (r.ticks : ℚ) ≤ B * (loadFactor N₀ A₀ L (levels S L) : ℚ) * g ∧ r.peak ≤ g := by
  obtain ⟨x,h,le⟩ := max_leading S.card (univ \ S).card L
  have ok : Models _ _ _ _ := optimize_ok c j S h
  refine ⟨ok.value,ok.safe,?_,ok.liveBits⟩
  apply (Nat.cast_le.mpr ok.work).trans
  rw [Nat.cast_mul,Nat.cast_mul]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le B bound)
    (by positivity)) (by positivity)

end ATSPCore.Meter
