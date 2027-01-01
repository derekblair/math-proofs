import MathProofs.DyadicRank.StoredHitEmit

/-! A hit list needs at most one word per candidate. Only the actual
prefix is overwritten. The old tail remains usable by the caller. -/
namespace DyadicRank.StoredHit
open Arena (narrow narrow_ok)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank Window store store_spec put_probes)
variable {I : Type} {A stride c k : ℕ} {s : Bank}

set_option maxHeartbeats 900000 in
theorem emit_spec (hit : I → Bool) (xs : List I) (ha : 0 < A)
    (hc : c+xs.length*stride < 2^A) (hk : k+xs.length*A < 2^A)
    (hs : k+xs.length*A ≤ s.size) :
    let r := emit A stride hit xs c k s
    let h := (xs.filter hit).length
    Window k (k+h*A) s r.1 ∧ Packed A r.1 k (offsets stride hit xs c) ∧
      r.2.1 = h ∧ r.2.2 = xs.length*(A+1)+h*pushFee A := by
  induction xs generalizing c k s with
  | nil =>
    simp only [emit,offsets,List.filter_nil,List.length_nil,Nat.zero_mul,Nat.add_zero]
    exact ⟨Window.refl _ _ _,trivial,by trivial,by trivial⟩
  | cons i is ih =>
    rw [List.length_cons,Nat.succ_mul] at hc hk hs
    have hu := Bits.adc_spec A c stride 0 (by omega) (by omega) (by decide)
    have hl : (is.filter hit).length < 2^A := by
      have ht := Nat.mul_le_mul_left is.length ha
      have hw := List.length_filter_le hit is
      omega
    cases e : hit i with
    | false =>
      obtain ⟨hw,hp,hf,hr⟩ := ih (c := c+stride) (k := k) (s := s)
        (by omega) (by omega) (by omega)
      simp only [emit,offsets,e,hu,Nat.add_zero,Bool.false_eq_true,ite_false,
        List.filter_cons_of_neg (by simp [e] : ¬ hit i = true),List.length_cons]
      refine ⟨hw,hp,hf,?_⟩
      rw [hr,Nat.succ_mul]
      omega
    | true =>
      have hv := Bits.adc_spec A k A 0 (by omega) Nat.lt_two_pow_self (by decide)
      obtain ⟨hw,hb⟩ := store_spec (k := k) (a := s) (narrow A c) (by omega)
      obtain ⟨ht,hp,hf,hr⟩ := ih (c := c+stride) (k := k+A)
        (by omega) (by omega) ((show k+A+is.length*A ≤ s.size by omega).trans_eq hw.size.symm)
      have hz := Bits.adc_spec A (is.filter hit).length 1 0 hl
        (Nat.one_lt_two_pow (by omega)) (by decide)
      simp only [emit,offsets,e,hu,hv,Nat.add_zero,ite_true,List.filter_cons_of_pos e,
        List.length_cons,put_probes]
      refine ⟨?_,⟨?_,hp⟩,?_,?_⟩
      · rw [Nat.succ_mul,show k+((is.filter hit).length*A+A) =
          k+A+(is.filter hit).length*A by omega]
        exact (hw.widen le_rfl (Nat.le_add_right _ _)).trans
          (ht.widen (Nat.le_add_right _ _) le_rfl)
      · exact (congrArg Fin.val ((ht.read (Or.inl le_rfl)).trans hb)).trans
          (narrow_ok _ _ (by omega))
      · exact (congrArg Prod.fst ((congrArg (fun h => Bits.adc A h 1 0) hf).trans hz))
      · unfold store at hf hr
        simp only [hf,hz,hr,pushFee]
        ring

end DyadicRank.StoredHit
