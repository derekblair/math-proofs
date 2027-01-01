import URMRadixMap

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix
open Finset URMTreewidth
variable {E : Type}

def mass (B : ℕ) (S : Finset (Finset E)) := ∑ M ∈ S, B ^ M.card

def tailMass (B : ℕ) (S : Finset (Finset E)) (i : ℕ) :=
  ∑ M ∈ S, if i ≤ M.card then B ^ (M.card - i) else 0

theorem split (B : ℕ) (S : Finset (Finset E)) (i : ℕ) :
    tailMass B S i = (S.filter (fun M => M.card = i)).card + B * tailMass B S (i+1) := by
  have count : (S.filter (fun M => M.card = i)).card =
      ∑ M ∈ S, if M.card = i then 1 else 0 := by rw [← sum_filter]; simp
  rw [count,tailMass,tailMass,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun M _ => ?_
  rcases lt_trichotomy M.card i with lt|eq|gt
  · simp [not_le.mpr lt,lt.ne,show ¬ i+1 ≤ M.card by omega]
  · simp [eq]
  · rw [ite_eq_left gt.le,ite_eq_right gt.ne',ite_eq_left (show i+1 ≤ M.card by omega),zero_add,
      show M.card - i = M.card - (i+1) + 1 by omega,pow_succ']

theorem quotient {B : ℕ} {S : Finset (Finset E)} (small : S.card < B) (i : ℕ) :
    mass B S / B^i = tailMass B S i := by
  induction i with
  | zero => simp [mass,tailMass]
  | succ i ih =>
    have lt := (card_filter_le S (fun M => M.card = i)).trans_lt small
    rw [pow_succ,← Nat.div_div_eq_div_mul,ih,split,Nat.add_mul_div_left _ _ (by omega),
      Nat.div_eq_of_lt lt,zero_add]

theorem digit {B : ℕ} {S : Finset (Finset E)} (small : S.card < B) (i : ℕ) :
    mass B S / B^i % B = (S.filter (fun M => M.card = i)).card := by
  rw [quotient small,split,Nat.add_mul_mod_self_left]
  exact Nat.mod_eq_of_lt ((card_filter_le _ _).trans_lt small)

/-- m introduced edges give m+1 fields of m+1 bits each. -/
def base (m : ℕ) := 2^(m+1)
def modulus (m : ℕ) := base m ^ (m+1)

theorem bits (m : ℕ) : modulus m = 2^((m+1)*(m+1)) := by
  rw [modulus,base,pow_mul]

theorem positive (m : ℕ) : 0 < base m := by unfold base; positivity

theorem fits {S : Finset (Finset E)} {m : ℕ} (small : S.card < base m)
    (size : ∀ M ∈ S, M.card ≤ m) : mass (base m) S < modulus m := by
  have le : mass (base m) S ≤ ∑ _M ∈ S, base m ^ m :=
    sum_le_sum fun M h => Nat.pow_le_pow_right (positive m) (size M h)
  rw [sum_const,smul_eq_mul] at le
  rw [modulus,pow_succ']
  exact le.trans_lt (Nat.mul_lt_mul_of_pos_right small (pow_pos (positive m) _))

variable {V : Type} [LinearOrder V] [Fintype V] {G : SimpleGraph V} {t : ℕ} {td : NiceTD V}

theorem family (h : td.RootValid G t) (a : Input V) (w : ℤ) :
    (uniqueAt G a w).card < base td.introEdges.card ∧
      ∀ M ∈ uniqueAt G a w, M.card ≤ td.introEdges.card := by
  classical
  have sub : uniqueAt G a w ⊆ td.introEdges.powerset := by
    intro M hm
    obtain ⟨cand,_⟩ := mem_filter.mp hm
    obtain ⟨obj,_,_⟩ := mem_filter.mp cand
    have matchG := (mem_filter.mp obj).2.1
    apply mem_powerset.mpr
    intro e he
    change e ∈ (↑td.introEdges : Set (Sym2 V))
    rw [h.2.2]
    exact matchG.1 e he
  refine ⟨(card_le_card sub).trans_lt ?_,fun _ hm => card_le_card (mem_powerset.mp (sub hm))⟩
  rw [card_powerset,base,pow_succ]
  have pos : 0 < 2^td.introEdges.card := by positivity
  omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.split
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.quotient
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.digit
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.bits
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.positive
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.fits
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.family
