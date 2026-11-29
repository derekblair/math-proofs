import CutReflect
import LabelTransport
import Mathlib.Data.Fintype.Pi

namespace MarkedTreeCut.FivePackedCuts
open TripodTerminal

def num (b : Bool) : Nat := if b then 1 else 0

def normalized (σ : Fin 5 → Bool) (m : Fin 5) : Bool := xor (σ m) (σ 4)

def encodeMask (σ : Fin 5 → Bool) : Fin 16 :=
  ⟨num (normalized σ 0) + 2*num (normalized σ 1) +
    4*num (normalized σ 2) + 8*num (normalized σ 3), by
    have q0 : num (normalized σ 0) ≤ 1 := by cases normalized σ 0 <;> decide
    have q1 : num (normalized σ 1) ≤ 1 := by cases normalized σ 1 <;> decide
    have q2 : num (normalized σ 2) ≤ 1 := by cases normalized σ 2 <;> decide
    have q3 : num (normalized σ 3) ≤ 1 := by cases normalized σ 3 <;> decide
    omega⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 3000000 in
theorem encodeMask_exact : ∀ (σ : Fin 5 → Bool) (m : Fin 5),
    mask (encodeMask σ).val m = normalized σ m := by decide +kernel

def swapCode (i : UInt8) : UInt8 := swaps[i.toNat]!

def options (i : UInt8) : List (Nat × Nat) := (cuts[i.toNat]?).getD []

set_option maxRecDepth 100000 in
theorem swap_literal : ∀ j : Fin 18,
    (swapCode j.val.toUInt8).toNat < 18 ∧
    (options j.val.toUInt8).all
      (fun t => decide (t.swap ∈ options (swapCode j.val.toUInt8)))=true := by decide +kernel

theorem swap_sound (i : UInt8) (hi : i.toNat<18) :
    (swapCode i).toNat<18 ∧
    ∀ t ∈ options i, t.swap ∈ options (swapCode i) := by
  have h : (swapCode i).toNat<18 ∧
      (options i).all (fun t => decide (t.swap ∈ options (swapCode i)))=true := by
    simpa using swap_literal ⟨i.toNat,hi⟩
  exact ⟨h.1,fun t ht => of_decide_eq_true (List.all_eq_true.mp h.2 t ht)⟩

def desired (e : Fin 5 ≃ Fin 5) (s : Sig) (n : Nat) : UInt8 :=
  let σ := mask n ∘ e
  let j := encodeMask σ
  if σ 4 then swapCode (s.get j.val) else s.get j.val

def Transported (e : Fin 5 ≃ Fin 5) (s out : Sig) : Prop :=
  ∀ n<16, out.get n=desired e s n

theorem cut_transport (e : Fin 5 ≃ Fin 5) (b : Branch (Fin 5)) (s out : Sig)
    (h : modelsCut b s) (tr : Transported e s out) : modelsCut (permuteBranch e b) out := by
  constructor
  · intro n hn
    rw [tr n hn]
    let σ := mask n ∘ e
    let j := encodeMask σ
    have hv := h.1 j.val j.isLt
    change (if σ 4 then swapCode (s.get j.val) else s.get j.val).toNat<18
    split
    · exact (swap_sound _ hv).1
    · exact hv
  · intro n hn
    let σ := mask n ∘ e
    let j := encodeMask σ
    obtain ⟨t, ht, hc⟩ := h.2 j.val j.isLt
    have hv := h.1 j.val j.isLt
    change t ∈ options (s.get j.val) at ht
    rw [envelope_permutes]
    have eMask : mask j.val = normalized σ := funext (encodeMask_exact σ)
    by_cases flip : σ 4 = true
    · have eComp : σ=(fun m => !(mask j.val m)) := by
        funext m
        rw [eMask]
        cases hm : σ m <;> simp [normalized,hm,flip]
      refine ⟨t.swap,?_,?_⟩
      · change t.swap ∈ options (out.get n)
        rw [tr n hn]
        change t.swap ∈ options (if σ 4 then swapCode (s.get j.val) else s.get j.val)
        rw [if_pos flip]
        exact (swap_sound _ hv).2 t ht
      · change Covers (envelope 4 σ b) t.swap
        rw [eComp,envelope_complement_swaps]
        exact ⟨hc.2,hc.1⟩
    · have eSame : σ=mask j.val := by
        funext m
        rw [eMask]
        have f : σ 4=false := Bool.eq_false_of_not_eq_true flip
        cases hm : σ m <;> simp [normalized,hm,f]
      refine ⟨t,?_,?_⟩
      · change t ∈ options (out.get n)
        rw [tr n hn]
        change t ∈ options (if σ 4 then swapCode (s.get j.val) else s.get j.val)
        rw [if_neg flip]
        exact ht
      · change Covers (envelope 4 σ b) t
        rwa [eSame]

#print axioms encodeMask_exact
#print axioms swap_sound
#print axioms cut_transport
end MarkedTreeCut.FivePackedCuts
