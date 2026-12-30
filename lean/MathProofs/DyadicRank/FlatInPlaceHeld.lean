import MathProofs.DyadicRank.FlatInPlaceCapacity

/-! Save a handle across arbitrary later growth, including
overlapping moves, until that handle itself is released. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace
open Arena (Word narrow narrow_ok)
open Cache.Slots.Deferred (cursorWidth)
open Slab (Bank Window load store)
open Online (State)
variable {v : State} {t : Demand} {w i : ℕ} {x : Word w} {op : Op} {ops : List Op}

def Held (v : State) (t : Demand) (i : ℕ) (x : Word w) : Prop :=
  ∃ a : Pool v.slots v.bits, Image 0 a v.data ∧ Matches a t ∧ a.read i w = some x

theorem Valid.put (h : Valid v t) (hw : 0 < w) (x : Word w) :
    Held (edit v (.put w x)).1.2 (t.next (.put w x)) t.gap x := by
  obtain ⟨m,c,b⟩ := v
  obtain ⟨a,f,g⟩ := h
  obtain ⟨_,_,_,q,e,l,hx,_⟩ := write_spec f g (le_max_left m (t.gap+1))
    (le_max_left c (t.used+w)) (Nat.lt_of_succ_le (le_max_right _ _)) (le_max_right _ _) hw x
  simp only [edit,issue,survey_eq f g]
  exact ⟨q,e,l,hx⟩

theorem Held.edit_keeps (h : Held v t i x) (ho : positive [op]) (hi : op ≠ .drop i) :
    Held (edit v op).1.2 (t.next op) i x := by
  obtain ⟨m,c,b⟩ := v
  obtain ⟨a,f,g,hx⟩ := h
  cases op with
  | drop j =>
    obtain ⟨_,_,e⟩ := f.retire_eq j
    exact ⟨step a (.drop j),e.image,g.drop j,(step_spec f.fits (.drop j)).2 i w x hx hi⟩
  | put u y =>
    obtain ⟨_,_,_,q,e,l,_,hr⟩ := write_spec f g (le_max_left m (t.gap+1))
      (le_max_left c (t.used+u)) (Nat.lt_of_succ_le (le_max_right _ _)) (le_max_right _ _) ho.1 y
    simp only [edit,issue,survey_eq f g]
    exact ⟨q,e,l,hr i w x hx⟩

theorem Held.run (h : Held v t i x) (ho : positive ops) (hi : Op.drop i ∉ ops) :
    Held (drive v ops).1 (ops.foldl Demand.next t) i x := by
  induction ops generalizing v t with
  | nil => exact h
  | cons op ops ih =>
    obtain ⟨hx,hy,_⟩ := Online.split_step (t := t) ho
    have hn : op ≠ Op.drop i := fun e => hi (List.mem_cons.mpr (Or.inl e.symm))
    exact ih (h.edit_keeps hx hn) hy (fun e => hi (List.mem_cons_of_mem _ e))

end DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace
