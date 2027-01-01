import MathProofs.DyadicRank.RadixStep
import Mathlib.Data.Nat.GCD.BigOperators

/-! End-to-end arithmetic for signed CRT on a given prime list.
The invariant covers the entire partial product, the accumulated
residue and every processed congruence, including the empty list. -/
namespace DyadicRank.Radix

def accumulate (b k B : ℕ) (u : ℕ → ℕ) : List ℕ → State
  | [] => ⟨1,0,0⟩
  | q::qs => step b k B q (u q) (accumulate b k B u qs)

structure Valid (b k B : ℕ) (u : (p : ℕ) → ZMod p) (qs : List ℕ) (s : State) : Prop where
  prod : s.modulus = qs.prod
  lt : s.value < s.modulus
  residues : ∀ q ∈ qs, (s.value : ZMod q) = u q + B
  cost : s.columns = qs.length*fee b k

theorem accumulate_spec (b k B : ℕ) (u : (p : ℕ) → ZMod p) (v : ℕ → ℕ)
    (qs : List ℕ) (co : qs.Pairwise Nat.Coprime)
    (hv : ∀ q ∈ qs, q.Prime ∧ q ≤ 2^b ∧ v q = (u q).val)
    (hb : B < 2^k) (hk : qs.prod < 2^k) :
    Valid b k B u qs (accumulate b k B v qs) := by
  induction qs with
  | nil => exact ⟨rfl,Nat.one_pos,by simp,by simp [accumulate]⟩
  | cons q qs ih =>
    obtain ⟨hp,hq,he⟩ := hv q List.mem_cons_self
    let : Fact q.Prime := ⟨hp⟩
    obtain ⟨hc,ht⟩ := List.pairwise_cons.mp co
    rw [List.prod_cons] at hk
    let s := accumulate b k B v qs
    have h : Valid b k B u qs s := ih ht (fun t h => hv t (List.mem_cons_of_mem _ h))
      ((Nat.le_mul_of_pos_left _ hp.pos).trans_lt hk)
    have hm : s.modulus*q < 2^k := by rw [h.prod,mul_comm]; exact hk
    have hh : q.Coprime s.modulus := by
      rw [h.prod,Nat.coprime_list_prod_right_iff]
      exact hc
    let t := correction B s.modulus s.value (u q)
    change Valid _ _ _ _ _ (step b k B q (v q) s)
    rw [he,step_spec _ _ _ _ _ hq hb hm h.lt hh]
    constructor
    · simp only [List.prod_cons,h.prod,mul_comm]
    · change s.value+s.modulus*t.val < s.modulus*q
      have hi := Nat.mul_le_mul_left s.modulus (show t.val+1 ≤ q from t.val_lt)
      rw [Nat.mul_succ] at hi
      have := h.lt
      omega
    · intro p he
      rcases List.mem_cons.mp he with rfl|he
      · exact corrected _ _ _ _ hh
      · have hz : (s.modulus : ZMod p) = 0 := by
          rw [h.prod,ZMod.natCast_eq_zero_iff]
          exact List.dvd_prod he
        simp only [Nat.cast_add,Nat.cast_mul,hz,zero_mul,add_zero,h.residues p he]
    · exact (congrArg (· + fee b k) h.cost).trans (Nat.succ_mul _ _).symm

def recover (b k B : ℕ) (v : ℕ → ℕ) (qs : List ℕ) :=
  let s := accumulate b k B v qs
  let z := Wide.finish k B s.value
  (z.1,s.columns+z.2)

theorem recover_spec (b k B : ℕ) (u : (p : ℕ) → ZMod p) (v : ℕ → ℕ)
    (qs : List ℕ) (co : qs.Pairwise Nat.Coprime)
    (hv : ∀ q ∈ qs, q.Prime ∧ q ≤ 2^b ∧ v q = (u q).val)
    (hs : 2*B < qs.prod) (hk : qs.prod < 2^k) :
    recover b k B v qs = (signedCRT qs co B u,qs.length*fee b k+k) := by
  have hb : B < 2^k := by omega
  let s := accumulate b k B v qs
  have h : Valid b k B u qs s := accumulate_spec b k B u v qs co hv hb hk
  have hr : s.value < qs.prod := h.lt.trans_eq h.prod
  have he : ∀ p ∈ qs, s.value ≡ shifted B u p [MOD id p] := by
    intro p hp
    let : NeZero p := ⟨(hv p hp).1.ne_zero⟩
    apply (ZMod.natCast_eq_natCast_iff _ _ p).mp
    rw [shifted,ZMod.natCast_zmod_val,h.residues p hp]
  have ht := Nat.chineseRemainderOfList_modEq_unique (shifted B u) id qs co he
  have hn : ∀ p ∈ qs, p ≠ 0 := fun p hp => (hv p hp).1.ne_zero
  have hu := Nat.chineseRemainderOfList_lt_prod (shifted B u) id qs co hn
  have hl : s.value < (qs.map id).prod := by rw [List.map_id]; exact hr
  unfold Nat.ModEq at ht
  rw [Nat.mod_eq_of_lt hl,Nat.mod_eq_of_lt hu] at ht
  unfold recover signedCRT
  change ((Wide.finish k B s.value).1,s.columns+(Wide.finish k B s.value).2) = _
  rw [Wide.finish_spec _ _ _ (hr.trans hk) hb,h.cost,ht]

theorem product_fits (b : ℕ) (qs : List ℕ) (h : ∀ q ∈ qs, q ≤ 2^b) :
    qs.prod ≤ 2^(b*qs.length) := by
  induction qs with
  | nil => simp
  | cons q qs ih =>
    rw [List.prod_cons,List.length_cons,Nat.mul_succ,add_comm,pow_add]
    exact Nat.mul_le_mul (h _ List.mem_cons_self) (ih (fun p hp => h _ (List.mem_cons_of_mem _ hp)))

end DyadicRank.Radix
