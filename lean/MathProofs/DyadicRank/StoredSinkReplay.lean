import MathProofs.DyadicRank.StoredSinkStream

/-! Replay against a writer that knows the final length in advance.
The two streams use different cursor widths but produce identical
banks. Only the capacity writer's actual fees enter the equation. -/
noncomputable section
namespace DyadicRank.StoredSink
open Arena (Word)
open Batch (bits)
open Tape (Gate Code)
open StoredNumber (Reg width labelFee encode)
open StoredSource (push endWord writeFee)
variable {A n p k t m : ℕ}

theorem send_spec (ha : 0+t*StoredSource.width (width n p k) < 2^A) (hm : m ≤ t)
    (s : State t) (i : Word (bits m)) (he : s.pos.val = i.val) (hi : i.val < m)
    (j : Reg n p k) (g : Gate (Reg n p k)) :
    let u := send A j g s
    let v := push A 0 m i (encode j g) s.bank
    u.bank = v.1 ∧ u.pos.val = v.2.1.val ∧ u.pos.val = s.pos.val+1 ∧
    u.cost = s.cost+ports g * labelFee n p k+writeFee A t (StoredSource.width (width n p k)) := by
  obtain ⟨hb,hp,hq,hc⟩ := resize ha hm s.pos i he hi (encode j g) s.bank
  simp only [send,pack_eq,hc]
  exact ⟨hb,hp,hq,True.intro⟩

theorem emit_spec (ha : 0+t*StoredSource.width (width n p k) < 2^A) (hm : m ≤ t)
    (ps : Code (Reg n p k)) (s : State t) (i : Word (bits m))
    (he : s.pos.val = i.val) (hl : s.pos.val+ps.length+1 = m) :
    let u := emit A ps s
    u.bank = (StoredNumber.save A 0 m ps i s.bank).1 ∧ u.pos.val = m ∧
    u.cost = s.cost+(ps.length+1)*writeFee A t (StoredSource.width (width n p k))+
      labels ps * labelFee n p k := by
  induction ps generalizing s i with
  | nil =>
    rw [List.length_nil,Nat.add_zero] at hl
    obtain ⟨hb,_,hp,hc⟩ := resize ha hm s.pos i he (by omega) (endWord (width n p k)) s.bank
    simp only [emit,drain,finish,StoredNumber.save,List.length_nil,labels,hc,
      Nat.zero_add,Nat.one_mul,Nat.zero_mul,Nat.add_zero]
    exact ⟨hb,hp.trans hl,True.intro⟩
  | cons op ps ih =>
    obtain ⟨j,g⟩ := op
    rw [List.length_cons] at hl
    let v := push A 0 m i (encode j g) s.bank
    obtain ⟨hb,hp,hq,hc⟩ := send_spec ha hm s i he (by omega) j g
    obtain ⟨hd,hr,ht⟩ := ih (send A j g s) v.2.1 hp (by rw [hq]; omega)
    dsimp only
    rw [emit_cons,StoredNumber.save,List.length_cons,labels]
    refine ⟨?_,hr,ht.trans ?_⟩
    · rw [hb] at hd
      exact hd
    · rw [hc]
      ring

end DyadicRank.StoredSink
