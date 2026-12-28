import MathProofs.DyadicRank.FlatSpoolCap

/-! Stop at the first rejected proposal. The extending run in
the invariant is a mathematical reference and can exceed the cap. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool
open Arena (Word narrow)
open Slab (Bank)
open Online (State)
variable {v : State} {t : Demand} {B A : ℕ} {ops : List Op}

def finiteRun (A : ℕ) : Deck → List Op → (Bool × Deck) × ℕ
  | a, [] => ((true,a),0)
  | a, op::os =>
    match preflight A a op with
    | ((false,b),k) => ((false,b),k)
    | ((true,b),k) =>
      let u := finiteRun A b os
      (u.1,k+u.2)

def capRate (B A M : ℕ) := stepPrice B + reserveFee A 0 M 0

set_option maxHeartbeats 800000 in
theorem finiteRun_spec (h : Valid v t) (ho : positive ops) (hb : v.data.size ≤ B)
    (ha : B+1 = 2^A) (M : ℕ) (hm : v.slots+ops.length ≤ M) :
    let u := finiteRun A (view v) ops
    let r := drive v ops
    u.1.2.tape.length ≤ B ∧ u.2 ≤ ops.length*capRate B A M ∧
      (u.1.1 = true ↔ r.1.data.size ≤ B) ∧
      (u.1.1 = true → u.1.2 = (execute (view v) ops).1 ∧
        u.2 ≤ (execute (view v) ops).2 + ops.length*reserveFee A 0 M 0) := by
  induction ops generalizing v t with
  | nil =>
    exact ⟨hb,Nat.zero_le _,iff_of_true rfl hb,fun _ => ⟨rfl,Nat.zero_le _⟩⟩
  | cons op os ih =>
    obtain ⟨hx,hy,_⟩ := Online.split_step (t := t) ho
    obtain ⟨_,e,_,_,f,_⟩ := h.edit_spec op hx
    have hj := h.next_slots op
    rw [List.length_cons] at hm
    have hg := guarded_columns h op A M (by omega)
    by_cases hz : span (edit v op).1.2 ≤ B
    · obtain ⟨he,hc⟩ := action_le h hb hx hz
      have hs := f.size.trans_le (max_le hb hz)
      obtain ⟨hl,hq,ht,hr⟩ := ih e hy hs (by omega)
      have hp : (action (view v) op).2+(guarded A v op).2 ≤ capRate B A M :=
        Nat.add_le_add hc hg
      simp only [finiteRun,preflight_eq h hb ha,ite_eq_left hz,he,drive,execute,
        List.length_cons,Nat.succ_mul]
      refine ⟨hl,(Nat.add_le_add hp hq).trans_eq (Nat.add_comm _ _),ht,?_⟩
      intro ha'
      obtain ⟨hu,hk⟩ := hr ha'
      exact ⟨hu,by omega⟩
    · obtain ⟨_,_,_,g,_⟩ := e.run hy
      have hn : ¬ (drive (edit v op).1.2 os).1.data.size ≤ B := by
        intro hs
        exact hz ((le_max_right _ _).trans (f.size.symm.trans_le
          ((le_max_left _ _).trans (g.size.symm.trans_le hs))))
      have hp : scans (view v)+(guarded A v op).2 ≤ capRate B A M :=
        Nat.add_le_add (scans_le h hb) hg
      simp only [finiteRun,preflight_eq h hb ha,ite_eq_right hz,drive,List.length_cons,Nat.succ_mul]
      exact ⟨hb,hp.trans (Nat.le_add_left _ _),iff_of_false (fun h' => by cases h') hn,
        fun h' => by cases h'⟩

end DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool
