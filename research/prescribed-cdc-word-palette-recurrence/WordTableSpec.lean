import ClearLowest
namespace TripodTerminal

def imageOf (dest : Nat → Nat) (n : Nat) : UInt16 :=
  (List.range 16).foldl (fun z j => if n.testBit j then
      z ||| ((1 : UInt16) <<< (dest j).toUInt16) else z) 0

def markedBit (u : UInt16) (i : Nat) := u.toNat.testBit i

theorem markedBit_or (u v : UInt16) (i : Nat) :
    markedBit (u ||| v) i = (markedBit u i || markedBit v i) := by
  simp [markedBit,UInt16.toNat_or,Nat.testBit_or]

theorem markedBit_single (d i : Nat) (hd : d<16) (hi : i<16) :
    markedBit ((1 : UInt16) <<< d.toUInt16) i = decide (i=d) := by
  unfold markedBit
  rw [UInt16.toNat_shiftLeft]
  have dh : d.toUInt16.toNat=d := by
    rw [UInt16.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
  rw [dh,Nat.mod_eq_of_lt hd,Nat.testBit_mod_two_pow,decide_eq_true hi,Bool.true_and,
    Nat.testBit_shiftLeft]
  change (decide (i≥d) && (1:Nat).testBit (i-d)) = _
  simp
  by_cases e : i=d
  · simp [e]
  · by_cases hdi : d≤i
    · have hne : i-d ≠ 0 := by omega
      have hb : (1:Nat).testBit (i-d)=false :=
        Nat.testBit_lt_two_pow (Nat.one_lt_two_pow (by omega))
      simp [hdi,hb,e]
    · simp [hdi,e]

private theorem fold_or_test (dest : Nat → Nat) (n i : Nat) (l : List Nat) (acc : UInt16)
    (hi : i<16) (hd : ∀ j∈l, dest j<16) :
    markedBit (l.foldl (fun z j => if n.testBit j then
      z ||| ((1 : UInt16) <<< (dest j).toUInt16) else z) acc) i =
      (markedBit acc i || l.any (fun j => n.testBit j && decide (i=dest j))) := by
  induction l generalizing acc with
  | nil => simp
  | cons j l ih =>
    rw [List.foldl_cons,ih _ (fun k hk => hd k (List.mem_cons_of_mem _ hk)),List.any_cons]
    by_cases h : n.testBit j = true
    · simp only [h,ite_true,Bool.true_and,markedBit_or,
        markedBit_single _ _ (hd j (by simp)) hi,Bool.or_assoc]
    · have hn : n.testBit j = false := by
        generalize n.testBit j = b at h ⊢
        cases b <;> simp_all
      simp [hn]

theorem image_hit (dest : Nat→Nat) (n i : Nat) (hi : i<16) (hd : ∀ j<16, dest j<16) :
    markedBit (imageOf dest n) i = true ↔
      ∃ j<16, n.testBit j = true ∧ i=dest j := by
  unfold imageOf
  rw [fold_or_test _ _ _ _ _ hi (fun j hj => hd j (List.mem_range.mp hj))]
  simp [markedBit,List.any_eq_true,Nat.zero_testBit]

theorem imageOf_step (dest : Nat→Nat) (n : Nat) (hn : 0<n) (hh : n<65536)
    (hd : ∀ j<16, dest j<16) :
    imageOf dest n = (imageOf dest (clearLowest n) |||
      ((1 : UInt16) <<< (dest ((n-clearLowest n).log2)).toUInt16)) := by
  apply UInt16.toNat_inj.mp
  apply Nat.eq_of_testBit_eq
  intro i
  change markedBit (imageOf dest n) i = markedBit (_ ||| _) i
  by_cases hi : i<16
  · let j := (n-clearLowest n).log2
    have hj := clearLowest_word_index n hn hh
    rw [markedBit_or, markedBit_single _ _ (hd _ hj) hi]
    apply Bool.eq_iff_iff.mpr
    rw [Bool.or_eq_true, image_hit dest n i hi hd, image_hit dest (clearLowest n) i hi hd]
    constructor
    · rintro ⟨k,hk, hb,he⟩
      have h := clearLowest_bit_split n hn k
      rw [h,Bool.or_eq_true] at hb
      rcases hb with hb | hb
      · exact Or.inl ⟨k,hk,hb,he⟩
      · have ek : k=j := of_decide_eq_true hb
        subst k
        exact Or.inr (decide_eq_true he)
    · rintro (⟨k,hk,hb,he⟩ | he)
      · exact ⟨k,hk,by rw [clearLowest_bit_split n hn k,hb]; simp,he⟩
      · refine ⟨j,hj,?_,of_decide_eq_true he⟩
        rw [clearLowest_bit_split n hn j]
        simp [j]
  · have zero (u : UInt16) : markedBit u i=false := by
      apply Nat.testBit_lt_two_pow
      exact lt_of_lt_of_le u.toNat_lt (Nat.pow_le_pow_right (by decide) (by omega))
    rw [zero,zero]

#print axioms imageOf_step
end TripodTerminal
