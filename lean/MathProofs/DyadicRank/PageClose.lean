import MathProofs.DyadicRank.PageOpen

/-! Release in any order. Only a live page number is pushed.
A second release before reuse cannot duplicate a free number. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap
variable {n m : ℕ} {s : Pages n m} {i : Fin m} {xs : List (Fin m)} {t : Ticket n}

def closePage (s : Pages n m) (i : Fin m) : Bool × Pages n m :=
  match release (s.atPage i) 0 with
  | (false,_) => (false,s)
  | (true,b) => (true,s.edit i b (s.stack.push i))

theorem close_empty (he : slot (s.atPage i) 0 = none) : closePage s i = (false,s) := by
  rw [closePage,(release_reject _ _).mpr he]

theorem Inventory.closePage (h : Inventory s xs) (ht : slot (s.atPage i) 0 = some t) :
    ∃ r, Bitmap.closePage s i = (true,r) ∧ Inventory r (i :: xs) ∧
      Bitmap.closePage r i = (false,r) ∧ ∀ j, j ≠ i → r.atPage j = s.atPage j := by
  have hn : i ∉ xs := fun hi => by rw [(h.free i).mpr hi] at ht; contradiction
  have hp := h.stack.put (h.room hn) i
  obtain ⟨he,hf⟩ := release_spec (h.pages i).valid ht
  let b := clearSlot (s.atPage i) 0 t
  have hb : PageReady b := (h.pages i).free hf
  have hv : slot b 0 = none := (page_empty hb).mpr hf.empty
  refine ⟨s.edit i b (s.stack.push i),?_,?_,?_,fun _ hj => h.away hj b _⟩
  · rw [Bitmap.closePage,he]
  · apply h.edit hp (List.nodup_cons.mpr ⟨hn,h.distinct⟩) hb
    · simp [hv]
    · intro j hj
      simp [hj]
  · apply close_empty
    rw [h.here]
    exact hv

theorem Sound.closed (h : Sound s) (i : Fin m) :
    Sound (closePage s i).2 ∧
      ((closePage s i).1 = false ↔ slot (s.atPage i) 0 = none) ∧
      ∀ j, j ≠ i → (closePage s i).2.atPage j = s.atPage j := by
  obtain ⟨xs,hx⟩ := h
  cases he : slot (s.atPage i) 0 with
  | none =>
    rw [close_empty he]
    exact ⟨⟨xs,hx⟩,iff_of_true rfl rfl,fun _ _ => rfl⟩
  | some t =>
    obtain ⟨r,hr,hu,_,hk⟩ := hx.closePage he
    rw [hr]
    exact ⟨⟨_,hu⟩,by simp,hk⟩

theorem Inventory.reuse (h : Inventory s xs) (ht : slot (s.atPage i) 0 = some t)
    (N : Route.Input n) (p : ℕ) :
    (Bitmap.openPage (Bitmap.closePage s i).2 N p).1 = some (i,fees N p) := by
  obtain ⟨r,he,hr,_⟩ := h.closePage ht
  obtain ⟨b,u,hb,_⟩ := hr.openPage N p
  rw [he]
  exact congrArg Prod.fst hb

end DyadicRank.Sieve.Pinned.Discovery.Bitmap
