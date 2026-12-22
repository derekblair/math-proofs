import LowTableAudit

namespace TripodClosurePure
open TripodTerminal

theorem stabilize_literal (audit : lowXorAudit=true) (f : Flux)
    (l h p v : Nat) (hl : l<16) (hh : h<16) (hp : p<16) (hv : v<16)
    (st : stabilize f l h=true) :
    f.contains (16*p+(v^^^l))=f.contains (16*(p^^^h)+v) := by
  have stp := Array.all_eq_true_iff_forall_mem.mp st p (Array.mem_range.mpr hp)
  have er : xorRow (row f p) l = row f (p^^^h) := beq_iff_eq.mp stp
  have hv' : v^^^l<16 := Nat.xor_lt_two_pow (n:=4) hv hl
  have hp' : p^^^h<16 := Nat.xor_lt_two_pow (n:=4) hp hh
  rw [contains_row f p _ hp hv',contains_row f _ v hp' hv,←er]
  exact (lowXor_sound audit _ l v hl hv).symm

theorem pairInvariant_literal (audit : lowXorAudit=true) (f : Flux)
    (st : pairInvariant f=true) :
    ∃ d : Nat, 0<d ∧ d<16 ∧ pop16 d.toUInt16 ≤ 2 ∧
      (∀ p v : Nat, p<16 → v<16 → f.contains (16*p+(v^^^d))=f.contains (16*p+v)) ∧
      (∀ p v : Nat, p<16 → v<16 → f.contains (16*(p^^^d)+v)=f.contains (16*p+v)) := by
  obtain ⟨j,jr,cond⟩ := Array.any_eq_true'.mp st
  have hj : j<15 := Array.mem_range.mp jr
  have hd : j+1<16 := by omega
  simp only [Bool.and_eq_true,decide_eq_true_eq] at cond
  refine ⟨j+1,by omega,hd,cond.1.1,?_,?_⟩
  · intro p v hp hv
    simpa only [Nat.xor_zero] using stabilize_literal audit f (j+1) 0 p v hd (by decide) hp hv cond.1.2
  · intro p v hp hv
    simpa only [Nat.xor_zero] using
      (stabilize_literal audit f 0 (j+1) p v (by decide) hd hp hv cond.2).symm

theorem pair_word_is_mark_pair : ∀ d : Fin 16, 0<d.val → pop16 d.val.toUInt16 ≤ 2 →
    ∃ (l h : Fin 5), l≠h ∧
      d.val = ((if l.val=4 then 0 else 1<<<l.val) ^^^ (if h.val=4 then 0 else 1<<<h.val)) := by
  decide +kernel

#print axioms stabilize_literal
#print axioms pairInvariant_literal
#print axioms pair_word_is_mark_pair
end TripodClosurePure
