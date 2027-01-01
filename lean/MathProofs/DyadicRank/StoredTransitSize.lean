import MathProofs.DyadicRank.StoredTransitBuild
import MathProofs.DyadicRank.Wide

/-! Compute the precise caller scratch count without traversing a
collision tree. The result includes scratch slot zero. Its width
can exceed what a count of the emitted gates would suggest. -/
noncomputable section
namespace DyadicRank.StoredTransit
open StoredJet (Program Site)
open StoredChain (Inputs)
open Tape (Formula)
open Tape.Formula (combine)
variable {n p j d B : ℕ}

def slots (d : ℕ) : ℕ → ℕ
  | 0 => d
  | j+1 => slots d j * (j+1) + 2

theorem acc_slots (F : Fin j → Program n p) (h : ∀ i, (F i).k+1 = d)
    (xs : List (Fin j)) : (StoredPad.acc F xs).k+1 = d*xs.length+1 := by
  induction xs with
  | nil => simp only [StoredPad.acc,StoredPad.empty,List.length_nil,Nat.mul_zero]
  | cons i xs ih =>
    have he := h i
    rw [StoredPad.acc,List.length_cons,Nat.mul_succ]
    simp only [StoredPad.plus]
    omega

theorem build_slots (j : ℕ) (w : Inputs (Fin n) (Site n p) j)
    (F : List (Fin n → Formula (Site n p)) → Program n p)
    (h : ∀ zs, (F zs).k+1 = d) : (StoredPad.build j w F).k+1 = slots d j := by
  induction j generalizing F with
  | zero => rw [StoredPad.build,slots]; exact h []
  | succ j ih =>
    have ht := ih (fun i => w i.succ) (fun zs => F (w 0 :: zs)) (fun _ => h _)
    have hr := acc_slots (fun i => StoredPad.build j (combine w i) F)
      (fun i => ih (combine w i) F h) (List.finRange j)
    rw [List.length_finRange] at hr
    rw [StoredPad.build,slots,Nat.mul_succ]
    simp only [StoredPad.plus,StoredPad.minus]
    omega

def start (n p k : ℕ) := StoredPad.space (n+n) p k (StoredCut.grow p 2)+1

theorem scratch (a : Fin n) (P : Program (n+n) p) :
    (StoredPad.reduce a P).k+1 = slots (start n p P.k) p := by
  unfold StoredPad.reduce
  apply build_slots
  intro zs
  rfl

def measure (B d : ℕ) : ℕ → ℕ × ℕ
  | 0 => (d,0)
  | j+1 =>
    let v := measure B d j
    let w := Wide.multiply B v.1 B (j+1)
    let z := Bits.adc B w.1 1 1
    (z.1,v.2+w.2+z.2)

theorem measure_eq (hj : j < 2^B) (hd : slots d j < 2^B) :
    measure B d j = (slots d j,j*(2*B*B+B)) := by
  induction j with
  | zero => simp only [measure,slots,Nat.zero_mul]
  | succ j ih =>
    rw [slots] at hd
    have hv : slots d j < 2^B := by rw [Nat.mul_succ] at hd; omega
    have hm := Wide.multiply_spec B (slots d j) B (j+1) hv hj (by omega)
    have ha := Bits.adc_spec B (slots d j*(j+1)) 1 1 (by omega) (by omega) (by decide)
    simp only [measure,ih (by omega) hv,hm,ha,slots,Nat.succ_mul j,Nat.add_assoc]

end DyadicRank.StoredTransit
