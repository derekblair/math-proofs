import MathProofs.DyadicRank.FlatBiasGuard

/-! Characterize each decision by the size in the extending
simulation. Neither the simulation nor a second test is executed. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool
open Online (State)
variable {A B k : ℕ} {v : State} {t : Demand} {op : Op}

theorem biased_step (h : Valid v t) (hb : v.data.size ≤ B) (ha : k+B+1 = 2^A)
    (ho : positive [op]) :
    let a := view v
    let r := action a op
    let fee := (guarded A v op).2
    biasedStep A k a op = if (edit v op).1.2.data.size ≤ B then
      ((true,r.1.2),r.2+fee) else ((false,a),scans a+fee) := by
  obtain ⟨_,_,_,_,f,_⟩ := h.edit_spec op ho
  simp only [f.size,max_le_iff,and_iff_right hb]
  cases op with
  | drop i =>
    obtain ⟨_,g,_⟩ := h
    have hz : span (edit v (.drop i)).1.2 ≤ B := g.space.trans hb
    simp only [biasedStep,preflight,ite_eq_left hz,guarded,Nat.add_zero]
  | put w x =>
    have hi := (vacancy_spec v.bits v.data v.slots 0).1
    have hl := (total_spec v.bits v.data v.slots).1
    have he (m c : ℕ) := (biased_guard ha m c).1
    have hf (m c : ℕ) := (biased_guard ha m c).2
    simp only [biasedStep,action,view,scans,guarded,span,edit,issue,write,survey,hi,hl,he,hf]

theorem biased_action (h : Valid v t) (hb : v.data.size ≤ B)
    (ho : positive [op]) (hs : (edit v op).1.2.data.size ≤ B) :
    (action (view v) op).1.2 = view (edit v op).1.2 := by
  obtain ⟨_,_,_,_,f,_⟩ := h.edit_spec op ho
  exact (action_le h hb ho ((le_max_right _ _).trans (f.size.symm.trans_le hs))).1

end DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool
