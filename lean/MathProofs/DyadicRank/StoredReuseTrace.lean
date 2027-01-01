import MathProofs.DyadicRank.StoredReuseLayout

/-! When links point backwards the same bank records every live
pair. Changing one adjoint preserves the entire chain. -/
noncomputable section
namespace DyadicRank.StoredReuse.Machine
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
open StoredBit.Stream
variable {q w i : ℕ} {b c : Bank} {p t : Code (ZMod q)}
  {v g v' g' : ℕ → ZMod q}

def Trace (w : ℕ) (b : Bank) (p : Code (ZMod q)) (v g : ℕ → ZMod q) :
    Code (ZMod q) → Prop
  | [] => View w b v g p
  | u :: t =>
    let j := slot p t u
    Trace w b p v g t ∧ Head w b j (last p t) u ∧
      get w b j = (v j).val ∧ get w b (j+1) = (g j).val

theorem Trace.read (h : Trace w b p v g t) (hi : i ∈ live (t ++ p)) :
    get w b i = (v i).val ∧ get w b (i+1) = (g i).val := by
  induction t with
  | nil => exact View.read (t := p) h hi
  | cons u t ih =>
    rw [List.cons_append, live, Finset.mem_insert] at hi
    rcases hi with rfl | hi
    · exact h.2.2
    · exact ih h.1 hi

theorem Trace.keep (h : Trace w b p v g t) (hs : spaced p t)
    (hb : ∀ j < cursor (t ++ p), get w c j = get w b j)
    (hv : ∀ j ∈ live (t ++ p), v' j = v j) (hg : ∀ j ∈ live (t ++ p), g' j = g j) :
    Trace w c p v' g' t := by
  induction t with
  | nil => exact View.keep (t := p) h hb hv hg
  | cons u t ih =>
    have hl := hs.2
    rw [slot_end] at hb
    rw [List.cons_append, live] at hv hg
    rw [Trace] at h ⊢
    refine ⟨ih h.1 hs.1 (fun j hj => hb j (by omega))
      (fun j hj => hv j (Finset.mem_insert_of_mem hj))
      (fun j hj => hg j (Finset.mem_insert_of_mem hj)),
      h.2.1.keep hs.min (fun j _ hj => hb j (by omega)), ?_, ?_⟩
    · rw [hv (slot p t u) (Finset.mem_insert_self _ _)]
      exact (hb _ (by omega)).trans h.2.2.1
    · rw [hg (slot p t u) (Finset.mem_insert_self _ _)]
      exact (hb _ (by omega)).trans h.2.2.2

theorem Trace.change (h : Trace w b p v g t) (hs : spaced p t)
    (hi : i ∈ live (t ++ p)) (z : ZMod q)
    (he : get w c (i+1) = z.val) (ho : ∀ j, j ≠ i+1 → get w c j = get w b j) :
    Trace w c p v (Function.update g i z) t := by
  induction t with
  | nil => exact View.change (t := p) h hi z he ho
  | cons u t ih =>
    have hl := hs.2
    rw [List.cons_append, live, Finset.mem_insert] at hi
    change i = slot p t u ∨ _ at hi
    rw [Trace] at h ⊢
    rcases hi with rfl | hi
    · refine ⟨Trace.keep h.1 hs.1 (fun j hj => ho j (by omega)) (fun _ _ => rfl)
        (fun j hj => Function.update_of_ne (old hj u) _ _),
        h.2.1.keep hs.min (fun j _ hj => ho j (by omega)),
        (ho _ (by omega)).trans h.2.2.1, ?_⟩
      rw [Function.update_self]
      exact he
    · have := bounds hi
      refine ⟨ih h.1 hs.1 hi, h.2.1.keep hs.min (fun j hj _ => ho j (by omega)),
        (ho _ (by omega)).trans h.2.2.1, ?_⟩
      rw [Function.update_of_ne (show slot p t u ≠ i by omega)]
      exact (ho _ (by omega)).trans h.2.2.2

end DyadicRank.StoredReuse.Machine
