import MathProofs.HasseJump.BagDecode
import MathProofs.HasseJump.JumpResult

/-! # Checking a numerical extension and its advertised jump count

The feasibility test reads the list and the order. Comparing the count
with the solver's value is a separate step and allows any optimal list.
-/

namespace HasseJump.Frontier.Transfer.Traversal
open HasseTreedepth Param Finset

variable (P : Poset)

def extensionBit (v : List (Fin P.code.N)) : Bool :=
  decide (v.Nodup ∧ (∀ x, x ∈ v ↔ x ∈ (univ : Finset (Fin P.code.N))) ∧
    v.Pairwise (fun a b => ¬ P.code.rel b a))

theorem extensionBit_iff (v : List (Fin P.code.N)) :
    extensionBit P v = true ↔ v ∈ exts P.code.rel univ := by
  rw [extensionBit,decide_eq_true_eq,mem_exts,IsExt]

def witnessBit (q : ℕ × List ℕ) : Bool :=
  match BagTree.indices P.code.N q.2 with
  | none => false
  | some v => extensionBit P v && decide (q.1 = jumps (R := P.code.rel) v)

theorem witnessBit_iff (q : ℕ × List ℕ) :
    witnessBit P q = true ↔ ∃ v ∈ exts P.code.rel univ,
      q.2 = v.map Fin.val ∧ q.1 = jumps (R := P.code.rel) v := by
  constructor
  · unfold witnessBit
    cases e : BagTree.indices P.code.N q.2 with
    | none => intro h; cases h
    | some v =>
      simp only [Bool.and_eq_true,extensionBit_iff,decide_eq_true_eq]
      exact fun h => ⟨v,h.1,(BagTree.indices_iff _ _).mp e,h.2⟩
  · rintro ⟨v,hv,list,count⟩
    simp only [witnessBit,list,BagTree.indices_map,Bool.and_eq_true,extensionBit_iff,
      decide_eq_true_eq]
    exact ⟨hv,count⟩

theorem jumpResult_value :
    (jumpResult P).1 = P.code.N - 1 - maxBumps (R := P.code.rel) univ := by
  obtain ⟨_,_,eq⟩ := jumpResult_correct P
  exact congrArg Prod.fst eq

theorem witnessBit_lower {q : ℕ × List ℕ} (h : witnessBit P q = true) :
    (jumpResult P).1 ≤ q.1 := by
  obtain ⟨v,hv,_,value⟩ := (witnessBit_iff P q).mp h
  rw [jumpResult_value,value,jumps,length_isExt' (mem_exts.mp hv),card_univ,Fintype.card_fin]
  have := bumps_le_maxBumps hv
  omega

theorem optimal_value {v : List (Fin P.code.N)} (hv : v ∈ exts P.code.rel univ) :
    v ∈ minJumpExts (R := P.code.rel) univ ↔
      jumps (R := P.code.rel) v = (jumpResult P).1 := by
  rw [mem_minJumpExts_iff_jumps hv,card_univ,Fintype.card_fin,jumpResult_value]

theorem optimal_witness_iff (q : ℕ × List ℕ) :
    (witnessBit P q = true ∧ q.1 = (jumpResult P).1) ↔
      ∃ v ∈ minJumpExts (R := P.code.rel) univ,
        q.2 = v.map Fin.val ∧ q.1 = jumps (R := P.code.rel) v := by
  rw [witnessBit_iff]
  constructor
  · rintro ⟨⟨v,hv,list,count⟩,eq⟩
    exact ⟨v,(optimal_value P hv).mpr (count.symm.trans eq),list,count⟩
  · rintro ⟨v,hv,list,count⟩
    have ext := (mem_minJumpExts.mp hv).1
    exact ⟨⟨v,ext,list,count⟩,count.trans ((optimal_value P ext).mp hv)⟩

theorem jumpResult_checked : witnessBit P (jumpResult P) = true := by
  obtain ⟨v,hv,eq⟩ := jumpResult_correct P
  have ext := (mem_minJumpExts.mp hv).1
  exact (witnessBit_iff P _).mpr
    ⟨v,ext,congrArg Prod.snd eq,((optimal_value P ext).mp hv).symm⟩

end HasseJump.Frontier.Transfer.Traversal
