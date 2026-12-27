import MathProofs.HasseJump.CountingClass
import MathProofs.HasseTreedepth.BuildWeftCliqueWide

/-! # Making the certificate data unique

The wide decision graph tests only the slot value at a slot and the
endpoints at a gap. Those tests leave free digits in each of its three
numbers. Require every unused digit to be zero before using the graph
for counting.
-/

namespace HasseJump.WeightedCNF
open HasseTreedepth Param

theorem digit_ext {b w a c : ℕ} (hb : 0 < b) (ha : a < b^w) (hc : c < b^w)
    (h : ∀ t < w, digit b a t = digit b c t) : a = c := by
  induction w generalizing a c with
  | zero => simp only [pow_zero] at ha hc; omega
  | succ w ih =>
    rw [pow_succ] at ha hc
    have lo : a % b = c % b := by simpa [digit] using h 0 (Nat.succ_pos w)
    have hi : a / b = c / b := by
      apply ih ((Nat.div_lt_iff_lt_mul hb).mpr ha) ((Nat.div_lt_iff_lt_mul hb).mpr hc)
      intro t ht
      simpa only [digit,pow_succ',Nat.div_div_eq_div_mul] using h (t+1) (Nat.succ_lt_succ ht)
    exact (Nat.mod_add_div a b).symm.trans (by rw [lo,hi,Nat.mod_add_div])

def padOK (k p u lo hi : ℕ) :=
  bif decide (p < k) then decide (lo = 0) && decide (hi = 0) else decide (u = 0)

def checkPad (k w : ℕ) (p u lo hi : List ℕ) :=
  (List.range w).all fun t => padOK k (p.getD t 0) (u.getD t 0) (lo.getD t 0) (hi.getD t 0)

def clean (k n w : ℕ) (a : NDesc) :=
  bif decide (a.tag = 2) then
    checkPad k w (digits w (2*k+1) a.c4) (digits w (n+1) a.c5)
      (digits w (n+1) a.c6) (digits w (n+1) a.c7)
  else true

variable {k n w : ℕ}
abbrev Pattern (k w : ℕ) := Fin ((2*k+1)^w)
abbrev Record (k n w : ℕ) := WCertR 1 1 1 k w n

def padded (a : Record k n w) :=
  clean k n w (wCertD a.i a.j a.r a.P a.U a.LO a.HI)

theorem padded_iff (a : Record k n w) :
    padded a = true ↔ ∀ t < w, padOK k (digit (2*k+1) a.P t)
      (digit (n+1) a.U t) (digit (n+1) a.LO t) (digit (n+1) a.HI t) = true := by
  change checkPad k w (digits w (2*k+1) a.P) (digits w (n+1) a.U)
    (digits w (n+1) a.LO) (digits w (n+1) a.HI) = true ↔ _
  simp only [checkPad,List.all_eq_true,List.mem_range,digits_getD_eq_digit a.P.isLt,
    digits_getD_eq_digit a.U.isLt,digits_getD_eq_digit a.LO.isLt,digits_getD_eq_digit a.HI.isLt]

def pack (u : Fin k → Fin n) (p : Pattern k w) : Record k n w :=
  ⟨0,0,0,p,
    ⟨certU k n u w p,numOf_lt (Nat.succ_pos n) w _ (digit_certU_lt k n u p)⟩,
    ⟨certLO k n u w p,numOf_lt (Nat.succ_pos n) w _ (digit_certLO_lt k n u p)⟩,
    ⟨certHI k n u w p,numOf_lt (Nat.succ_pos n) w _ (digit_certHI_lt k n u p)⟩⟩

theorem pack_padded (u : Fin k → Fin n) (p : Pattern k w) : padded (pack u p) = true := by
  apply (padded_iff _).mpr
  intro t ht
  dsimp only [pack,padOK]
  by_cases h : digit (2*k+1) p t < k
  · rw [decide_eq_true h,Bool.cond_true,digit_certLO_slot k n u w p ht h,
      digit_certHI_slot k n u w p ht h] <;> rfl
  · rw [decide_eq_false h,Bool.cond_false,digit_certU_gap k n u w p ht h] <;> rfl

def Matches (u : Fin k → Fin n) (a : Record k n w) : Prop :=
  ∀ s : Fin k, slotCertP k s (u s) (digit (2*k+1) a.P) (digit (n+1) a.U)
    (digit (n+1) a.LO) (digit (n+1) a.HI) w

theorem pack_unique {u : Fin k → Fin n} {a : Record k n w}
    (hp : padded a = true) (hm : Matches u a)
    (ho : ∀ t < w, openEndsP k (digit (2*k+1) a.P t)
      (digit (n+1) a.LO t) (digit (n+1) a.HI t)) : a = pack u a.P := by
  have all (t : ℕ) (ht : t < w) :
      digit (n+1) a.U t = digit (n+1) (certU k n u w a.P) t ∧
      digit (n+1) a.LO t = digit (n+1) (certLO k n u w a.P) t ∧
      digit (n+1) a.HI t = digit (n+1) (certHI k n u w a.P) t := by
    have hz := (padded_iff a).mp hp t ht
    by_cases h : digit (2*k+1) a.P t < k
    · rw [padOK,decide_eq_true h,Bool.cond_true,Bool.and_eq_true,
        decide_eq_true_iff,decide_eq_true_iff] at hz
      rw [digit_certU_slot k n u w a.P ht h,digit_certLO_slot k n u w a.P ht h,
        digit_certHI_slot k n u w a.P ht h]
      exact ⟨((hm ⟨_,h⟩ t ht).1 h rfl).symm,hz⟩
    · rw [padOK,decide_eq_false h,Bool.cond_false,decide_eq_true_iff] at hz
      have hk := Nat.le_of_not_gt h
      obtain ⟨g,hg,lo,hi⟩ := lo_hi_eq_of_slotGapP (u := u) (digit_sub_lt k a.P t)
        (ho t ht hk).1 (ho t ht hk).2 (fun s => (hm s t ht).2 hk)
      rw [digit_certU_gap k n u w a.P ht h,digit_certLO_gap k n u w a.P ht h,
        digit_certHI_gap k n u w a.P ht h,
        show (⟨_,digit_sub_lt k a.P t⟩ : Fin (k+1)) = g from Fin.ext hg.symm]
      exact ⟨hz,lo,hi⟩
  have hu : a.U = (pack u a.P).U :=
    Fin.ext (digit_ext (Nat.succ_pos n) a.U.isLt (pack u a.P).U.isLt fun t h => (all t h).1)
  have hl : a.LO = (pack u a.P).LO :=
    Fin.ext (digit_ext (Nat.succ_pos n) a.LO.isLt (pack u a.P).LO.isLt fun t h => (all t h).2.1)
  have hh : a.HI = (pack u a.P).HI :=
    Fin.ext (digit_ext (Nat.succ_pos n) a.HI.isLt (pack u a.P).HI.isLt fun t h => (all t h).2.2)
  rcases a with ⟨i,j,r,p,x,y,z⟩
  change x = (pack u p).U at hu
  change y = (pack u p).LO at hl
  change z = (pack u p).HI at hh
  rw [Subsingleton.elim i 0,Subsingleton.elim j 0,Subsingleton.elim r 0,hu,hl,hh] <;> rfl

end HasseJump.WeightedCNF
