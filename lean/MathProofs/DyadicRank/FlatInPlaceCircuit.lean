import MathProofs.DyadicRank.FlatInPlaceMeter

/-! This port stops on the first refusal. Even the attempted
overflow at a full table needs at most one additional handle. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace
open Arena (Word narrow narrow_ok)
open Cache.Slots.Deferred (cursorWidth)
open Slab (Bank Window load store)
open Online (State)
variable {v : State} {t : Demand} {ops : List Op} {A : ℕ}

def circuit (A : ℕ) : State → List Op → ((Bool × State) × ℕ) × ℕ
  | v, [] => (((true,v),0),0)
  | v, op::ops =>
    let r := guarded A v op
    if r.1.1.1 then
      let u := circuit A r.1.1.2 ops
      ((u.1.1,r.1.2+u.1.2),r.2+u.2)
    else r

theorem Valid.circuit_spec (h : Valid v t) (ho : positive ops) (hb : v.data.size+1 = 2^A)
    (M : ℕ) (hm : v.slots+ops.length ≤ M) :
    let u := circuit A v ops
    u.1 = fixed v ops ∧ u.1.2 ≤ ops.length*(7*v.data.size) ∧
      u.2 ≤ ops.length*reserveFee A 0 M 0 := by
  induction ops generalizing v t with
  | nil => exact ⟨rfl,Nat.zero_le _,Nat.zero_le _⟩
  | cons op ops ih =>
    obtain ⟨hx,hy,_⟩ := Online.split_step (t := t) ho
    obtain ⟨hp,he⟩ := h.attempt_bound op hx
    rw [List.length_cons] at hm
    have hc := guarded_columns h op A M (by omega)
    by_cases hg : (attempt v op).1.1 = true
    · obtain ⟨e,hs,hl⟩ := he hg
      obtain ⟨hr,hq,hu⟩ := ih e hy (by rw [hs]; exact hb) (by omega)
      rw [hs] at hq
      simp only [circuit,fixed,guarded_eq hb,ite_eq_left hg,List.length_cons,Nat.succ_mul ops.length]
      refine ⟨?_,(Nat.add_le_add hp hq).trans_eq (Nat.add_comm _ _),
        (Nat.add_le_add hc hu).trans_eq (Nat.add_comm _ _)⟩
      rw [hr]
    · simp only [circuit,fixed,guarded_eq hb,ite_eq_right hg,List.length_cons,Nat.succ_mul ops.length]
      exact ⟨trivial,hp.trans (Nat.le_add_left _ _),hc.trans (Nat.le_add_left _ _)⟩

end DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace
