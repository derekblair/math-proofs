import DenseRows
import FastWordCompute

namespace TripodClosurePure
open TripodTerminal

theorem full_row (k : Nat) (hk : k<16) : has16 fullRow k.toUInt64=true := by
  have he : ∀ k : Fin 16, has16 fullRow k.val.toUInt64=true := by decide +kernel
  exact he ⟨k,hk⟩

private theorem sparse_eq_aux (a b : UInt16) (l : List Nat) (acc : UInt16) :
    (l.filter (fun j => has16 a j.toUInt64)).foldl
      (fun r j => r ||| xorRow b j) acc = l.foldl (lowStep a b) acc := by
  induction l generalizing acc with
  | nil => rfl
  | cons j l ih =>
    cases h : has16 a j.toUInt64 <;> simp [h, lowStep, ih]

theorem lowSparse_eq (a b : UInt16) : lowSparse a b=lowConv a b :=
  sparse_eq_aux a b (List.range 16) 0

theorem highStep_exact (audit : lowXorAudit=true) (a b : UInt16) (k : Nat) (hk : k<16) :
    has16 (highStepFast a b) k.toUInt64=true ↔
      ∃ d<16, has16 a d.toUInt64=true ∧ has16 b (k ^^^ d).toUInt64=true := by
  unfold highStepFast
  split
  · rw [lowSparse_eq,low_conv_exact audit a b k hk]
  · rw [lowSparse_eq,low_conv_exact audit b a k hk]
    constructor <;> rintro ⟨d,hd,ha,hb⟩
    · exact ⟨k^^^d,Nat.xor_lt_two_pow (n:=4) hk hd,hb,by simpa [←Nat.xor_assoc] using ha⟩
    · exact ⟨k^^^d,Nat.xor_lt_two_pow (n:=4) hk hd,hb,by simpa [←Nat.xor_assoc] using ha⟩

private theorem fastLoop_exact (audit : lowXorAudit=true) (pop : lowCountAudit=true)
    (a b : Flux) (k v : Nat) (hv : v<16) (is : List Nat) (r : UInt16) :
    has16 (fastRowLoop a b k is r) v.toUInt64=true ↔
      has16 r v.toUInt64=true ∨
      ∃ i∈is, ∃ j<16, has16 (row a i) j.toUInt64=true ∧
        has16 (row b (k^^^i)) (v^^^j).toUInt64=true := by
  induction is generalizing r with
  | nil => by_cases e : r=fullRow <;> simp [fastRowLoop,e]
  | cons i is ih =>
    by_cases e : r=fullRow
    · simp [fastRowLoop,e,full_row v hv]
    · by_cases h : (pop16 (row a i)).toNat+(pop16 (row b (k^^^i))).toNat>16
      · have hd := h
        simp only [lowCount_sound pop] at hd
        obtain ⟨j,hj,ha,hb⟩ := dense_rows (row a i) (row b (k^^^i)) v hv hd
        have witness : ∃ t∈i::is, ∃ j<16, has16 (row a t) j.toUInt64=true ∧
            has16 (row b (k^^^t)) (v^^^j).toUInt64=true :=
          ⟨i,by simp,j,hj,ha,hb⟩
        simp only [fastRowLoop,e,if_false,h,if_true,full_row v hv,witness,or_true]
      · simp only [fastRowLoop,e,if_false,h,ih,has16_or,Bool.or_eq_true,
          highStep_exact audit _ _ _ hv,List.mem_cons]
        constructor
        · rintro ((hr|⟨j,hj,ha,hb⟩)|⟨t,ht,j,hj,ha,hb⟩)
          · exact Or.inl hr
          · exact Or.inr ⟨i,Or.inl rfl,j,hj,ha,hb⟩
          · exact Or.inr ⟨t,Or.inr ht,j,hj,ha,hb⟩
        · rintro (hr|⟨t,(rfl|ht),j,hj,ha,hb⟩)
          · exact Or.inl (Or.inl hr)
          · exact Or.inl (Or.inr ⟨j,hj,ha,hb⟩)
          · exact Or.inr ⟨t,ht,j,hj,ha,hb⟩

theorem fast_row_exact (audit : lowXorAudit=true) (pop : lowCountAudit=true)
    (a b : Flux) (k v : Nat) (hv : v<16) :
    has16 (fastRow a b k) v.toUInt64=true ↔
      ∃ i<16, ∃ j<16, has16 (row a i) j.toUInt64=true ∧
        has16 (row b (k^^^i)) (v^^^j).toUInt64=true := by
  unfold fastRow
  rw [fastLoop_exact audit pop a b k v hv]
  simp [has16_nat,List.mem_range]

private theorem eq_word (u v : UInt16)
    (h : ∀ k<16, has16 u k.toUInt64=has16 v k.toUInt64) : u=v := by
  apply UInt16.toNat_inj.mp
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k<16
  · have he := h k hk
    have hk64 : k<64 := by omega
    simpa [has16_nat,Nat.mod_eq_of_lt hk64, Nat.mod_eq_of_lt (show k<2^64 by omega)] using he
  · have le : 16≤k := by omega
    exact (Nat.testBit_lt_two_pow (lt_of_lt_of_le u.toNat_lt (Nat.pow_le_pow_right (by decide) le))).trans
      (Nat.testBit_lt_two_pow (lt_of_lt_of_le v.toNat_lt (Nat.pow_le_pow_right (by decide) le))).symm

theorem fast_row_eq (audit : lowXorAudit=true) (pop : lowCountAudit=true)
    (a b : Flux) (k : Nat) (hk : k<16) : fastRow a b k=rowConv a b k := by
  apply eq_word
  intro v hv
  exact Bool.eq_iff_iff.mpr (by
    rw [fast_row_exact audit pop _ _ _ _ hv,rowConv_exact audit _ _ _ _ hk hv]
    constructor <;> rintro ⟨i,hi,j,hj,h₁,h₂⟩
    · exact ⟨i,hi,j,hj,(contains_row a i j hi hj).trans h₁,
        (contains_row b (k^^^i) (v^^^j) (Nat.xor_lt_two_pow (n:=4) hk hi)
          (Nat.xor_lt_two_pow (n:=4) hv hj)).trans h₂⟩
    · exact ⟨i,hi,j,hj,(contains_row a i j hi hj).symm.trans h₁,
        (contains_row b (k^^^i) (v^^^j) (Nat.xor_lt_two_pow (n:=4) hk hi)
          (Nat.xor_lt_two_pow (n:=4) hv hj)).symm.trans h₂⟩)

theorem fast_word_eq (audit : lowXorAudit=true) (pop : lowCountAudit=true)
    (a b : Flux) : fastWord a b=wordConv a b := by
  unfold fastWord wordConv
  have aux (is : List Nat) (r : Flux) (lim : ∀ i∈is, i<16) :
      is.foldl (fun f i => addRow' f i (fastRow a b i)) r =
      is.foldl (fun f i => addRow' f i (rowConv a b i)) r := by
    induction is generalizing r with
    | nil => rfl
    | cons i is ih =>
      have hi := lim i (by simp)
      simp only [List.foldl_cons,fast_row_eq audit pop a b i hi]
      exact ih _ (fun j hj => lim j (by simp [hj]))
  exact aux _ _ (fun _ h => List.mem_range.mp h)

theorem fast_fork_eq (audit : lowXorAudit=true) (pop : lowCountAudit=true)
    (a b : Flux) : fastFork a b=referenceFork a b := by
  simp [fastFork,referenceFork,fast_word_eq audit pop]

#print axioms fast_fork_eq
#print axioms lowKeys_csimp
#print axioms fast_row_exact
end TripodClosurePure
