import MathProofs.DyadicRank.StoredNumberLayout

/-! Site addresses use the rectangular arithmetic of the output bank.
A single adder suffices for a scratch register. The uniform schedule
reserves both widths and one branch control for either case. -/
noncomputable section
namespace DyadicRank.StoredNumber
open Arena (Word narrow narrow_ok)
open StoredBias (addressCost flatten flatten_eq)
open Tape.Ram (addrBits)
variable {n p k : ℕ}

abbrev width (n p k : ℕ) := addrBits (Reg n p k)

theorem fits (j : Addr n p k) : j.val < 2^width n p k :=
  j.isLt.trans_le (Nat.le_pow_clog (by decide) _)

theorem base_lt (n p k : ℕ) : (2+p)*n < 2^width n p k := by
  rw [← answer n p k]
  exact fits _

def labelFee (n p k : ℕ) := addressCost n p + width n p k + 1

def label : Reg n p k → ℕ × ℕ
  | .inl i =>
    let v := flatten i
    (v.1,v.2+width n p k+1)
  | .inr i =>
    let v := Bits.adc (width n p k) ((2+p)*n) i.val 0
    (v.1,addressCost n p+v.2+1)

theorem label_eq (i : Reg n p k) : label i = ((place i).val,labelFee n p k) := by
  cases i with
  | inl i => simp only [label,flatten_eq,place,labelFee]
  | inr i =>
    have hi : (2+p)*n+i.val < 2^width n p k := fits (place (.inr i : Reg n p k))
    simp only [label,place,labelFee,Bits.adc_spec _ _ _ 0 (base_lt n p k)
      (show i.val < 2^width n p k by omega) (by decide),Nat.add_zero]

def index (i : Reg n p k) : Addr n p k :=
  ⟨(label i).1,by rw [label_eq]; exact (place i).isLt⟩

theorem index_eq (i : Reg n p k) : index i = place i :=
  Fin.ext (congrArg Prod.fst (label_eq i))

def word (i : Reg n p k) : Word (width n p k) := narrow (width n p k) (label i).1

theorem word_val (i : Reg n p k) : (word i).val = (place i).val := by
  rw [word,label_eq]
  exact narrow_ok _ _ (fits (place i))

end DyadicRank.StoredNumber
