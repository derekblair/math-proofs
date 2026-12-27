import MathProofs.DyadicRank.ShiftWires

/-! The shift register can be dirty on entry. Exactly one shift
per supplied prime ejects every old bit by the end tag. -/
namespace DyadicRank.Radix.PrimeTape.Shift
open Arena
variable {b L q : ℕ} {qs : List ℕ}

def fill (b : ℕ) (qs : List ℕ) (old : Word L) := qs.foldl (insertCell b) old

theorem insert_eq (hp : q.Prime) (hq : q ≤ 2^b) (L x : ℕ) :
    insertCell b (narrow L x) q = narrow L ((q-1) + 2^b*x) := by
  change narrow L ((code b q).1.val + 2^b*(narrow L x).val) = _
  rw [(code_spec hp hq).1]
  exact Fin.ext (((Nat.mod_modEq x (2^L)).mul_left (2^b)).add_left (q-1))

theorem fill_take (h : ∀ q ∈ qs, q.Prime) (hb : ∀ q ∈ qs, q ≤ 2^b)
    (old : Word L) (i : ℕ) (hi : i ≤ qs.length) :
    fill b (qs.take i) old = narrow L (packed b qs i + 2^(b*i)*old.val) := by
  induction i with
  | zero =>
    simp only [fill,packed,List.take_zero,List.foldl_nil,Nat.mul_zero,pow_zero,
      Nat.one_mul,Nat.zero_add]
    exact Fin.ext (narrow_ok _ _ old.isLt).symm
  | succ i ih =>
    have hm := List.getElem_mem (show i < qs.length from hi)
    have he := ih (Nat.le_of_lt hi)
    unfold fill at he ⊢
    rw [List.take_succ_eq_append_getElem hi,List.foldl_append,he,packed_succ b hi]
    simp only [List.foldl_cons,List.foldl_nil,insert_eq (h _ hm) (hb _ hm),
      Nat.mul_succ,pow_add]
    exact congrArg (narrow L) (by ring)

theorem fill_full (h : ∀ q ∈ qs, q.Prime) (hb : ∀ q ∈ qs, q ≤ 2^b)
    {t : ℕ} (ht : qs.length = t) (old : Word (b*t)) :
    fill b qs old = atPrefix b (b*t) qs t := by
  have he := fill_take h hb old t ht.symm.le
  rw [List.take_of_length_le ht.le] at he
  rw [he]
  exact Fin.ext (Nat.add_mul_mod_self_left _ _ _)

/-- The phase bit is reset once. Its read and the tag test cost
one each. Each push also distributes phase and data. At the end
tag set the phase bit and seed both CRT words. -/
def writeUnits (b L k : ℕ) : List ℕ → ℕ
  | [] => 2 + 1 + 2*k
  | q::qs => 2 + (b+1) + (code b q).2 + shiftUnits L + writeUnits b L k qs

theorem writeUnits_eq (h : ∀ q ∈ qs, q.Prime) (hb : ∀ q ∈ qs, q ≤ 2^b) (L k : ℕ) :
    1 + writeUnits b L k qs = qs.length*(7*L+2*b+4) + 2*k+4 := by
  induction qs with
  | nil => simp only [writeUnits,List.length_nil]; ring
  | cons q qs ih =>
    have he := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
      (fun x hx => hb x (List.mem_cons_of_mem _ hx))
    rw [writeUnits,(code_spec (h q List.mem_cons_self) (hb q List.mem_cons_self)).2.1,
      shiftUnits_eq,List.length_cons,Nat.succ_mul qs.length]
    omega

end DyadicRank.Radix.PrimeTape.Shift
