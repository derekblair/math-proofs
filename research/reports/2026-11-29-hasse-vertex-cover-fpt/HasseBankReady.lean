import HasseBankRoot

namespace HasseCounting.Stack.SampleSweep
open HasseVertexCoverFPT CoMoMRecursiveEvaluator CoMoMActualStep CoMoMActualLoop CoMoMSquareSystem
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000

variable {M R B n r w : ℕ} {D : Fin M → Alphabet r → ℚ} {m : Fin M → ℕ}
  {P : Alphabet r → ℤ} {s : Store Reg}

def FrameReady (R B n : ℕ) (D : Fin M → Alphabet r → ℚ) (m : Fin M → ℕ)
    (P : Alphabet r → ℤ) : Prop :=
  ∃ p : Alphabet r →₀ ℤ, ⇑p = P ∧ Ready R B n r D m p

theorem FrameReady.descend {A : Fin M → Alphabet (r+1) → ℚ} {Q : Alphabet (r+1) → ℤ}
    (h : FrameReady R B n A m Q) : FrameReady R B n (inactiveD A) m (subTarget Q) := by
  obtain ⟨p,rfl,hp⟩ := h
  refine ⟨_,?_,hp.scalar⟩
  funext i
  simp [subTarget]

theorem BankReach.ready {seed : FrameInv (Fin M)}
    (root : ∀ d A l q v, seed d A l q v → FrameReady R B n A l q)
    (reach : BankReach seed w r D m P s) : FrameReady R B n D m P := by
  induction reach with
  | root h => exact root _ _ _ _ _ h
  | zero _ _ ih => exact ih.descend
  | scalar _ _ ih => exact ih.descend
  | @cell d A l Q v _ _ j _ ok k ih =>
    obtain ⟨p,rfl,hp⟩ := ih
    let i : Unknown (Alphabet d) (Fin M) := (k,⟨roundOffset M d j,by simpa using ok⟩)
    rw [shiftedP,subtractOffset_eq]
    exact ⟨_,rfl,hp.cell i⟩

/-- All reachable frames inherit the root sample's bit budget, including
calls with negative shifted targets and increased multiplicities. -/
theorem sampleFrameReady (I : Input) (j t : ℕ) (ht : t ∈ Reader.retained I)
    (rest : List ℕ) (out : List Bool) {d A l q v}
    (reach : BankReach (BankSeed I j t rest out) w d A l q v) :
    FrameReady (types (2*(Exec.core I).length)) (4*(Exec.core I).length+2) I.n A l q := by
  apply BankReach.ready _ reach
  intro d A l q v h
  cases h
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp ht
  have hk : hasCoverAtMost I (Exec.core I).length := by
    refine ⟨selected I,selected_cover I,?_⟩
    rw [(Exec.core_perm I).length_eq,Finset.length_toList,chosen,Finset.card_map]
  have ready := Reader.sample_ready I j i hi hk
  rw [show Reader.sample I i = (Reader.retained I)[i] by simp [Reader.sample,List.getD,hi]] at ready
  exact ⟨_,rfl,ready⟩

theorem activeWidth (I : Input) :
    bitBudget (types (2*(Exec.core I).length)) (4*(Exec.core I).length+2) I.n + I.n ≤ width I - 1 := by
  let k := (Exec.core I).length
  have b := bit_budget (types (2*k)) (4*k+2) I.n
  have le : bitFactor (types (2*k)) (4*k+2) + 1 ≤ Reader.scale k := by
    unfold Reader.scale; omega
  have big : 1 ≤ Reader.scale k := by omega
  have h := Nat.mul_le_mul le (show (I.n+1)^2 ≤ (I.n+1)^3 from
    Nat.pow_le_pow_right (by omega) (by decide))
  rw [Nat.add_mul,Nat.one_mul] at h
  have h' := Nat.mul_le_mul_right ((I.n+1)^3) (show Reader.scale k ≤ (Reader.scale k)^3 by
    simpa using Nat.pow_le_pow_right big (show 1 ≤ 3 by decide))
  change bitBudget (types (2*k)) (4*k+2) I.n + I.n ≤ Reader.pairWidth k I.n - 1
  rw [Reader.pairWidth,mul_pow]
  have small : I.n+1 ≤ (I.n+1)^2 := by
    rw [sq]; exact Nat.le_mul_of_pos_right _ (by omega)
  omega

end HasseCounting.Stack.SampleSweep
