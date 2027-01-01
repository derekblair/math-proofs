import MathProofs.DyadicRank.StoredBitSlab
import MathProofs.DyadicRank.StoredBitStreamValid

/-! One bit bank implements the header, value and adjoint views. The
prefix relation constrains only the allocated fields of the trace. -/
noncomputable section
namespace DyadicRank.StoredBit.Stream
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
variable {q w : ℕ} {b b' : Bank} {t : Code (ZMod q)} {v g v' g' : ℕ → ZMod q}

def tag {q : ℕ} (c : Option (ZMod q)) := (c.map ZMod.val).getD q

def header (w : ℕ) (b : Bank) (t : Code (ZMod q)) : Cmd (ZMod q) → Prop
  | .leaf _ _ => True
  | .gate a =>
    let j := cursor t + a.gap
    get w b j = top t ∧ get w b (j+1) = a.x ∧ get w b (j+2) = a.y ∧
      get w b (j+3) = tag a.coeff

def View (w : ℕ) (b : Bank) (v g : ℕ → ZMod q) : Code (ZMod q) → Prop
  | [] => True
  | u :: t =>
    let j := dst u (cursor t)
    View w b v g t ∧ header w b t u ∧ get w b j = (v j).val ∧ get w b (j+1) = (g j).val

theorem header_eq {u : Cmd (ZMod q)} (h : header w b t u)
    (he : ∀ j, cursor t ≤ j → j < dst u (cursor t) → get w b' j = get w b j) :
    header w b' t u := by
  cases u with
  | leaf => trivial
  | gate a =>
    simp only [header] at h ⊢
    simp only [dst] at he
    exact ⟨(he _ (by omega) (by omega)).trans h.1,
      (he _ (by omega) (by omega)).trans h.2.1,
      (he _ (by omega) (by omega)).trans h.2.2.1,
      (he _ (by omega) (by omega)).trans h.2.2.2⟩

theorem View.read (h : View w b v g t) {i : ℕ} (hi : i ∈ live t) :
    get w b i = (v i).val ∧ get w b (i+1) = (g i).val := by
  induction t with
  | nil => simp [live] at hi
  | cons u t ih =>
    rw [live, Finset.mem_insert] at hi
    rcases hi with rfl | hi
    · exact h.2.2
    · exact ih h.1 hi

theorem View.keep (h : View w b v g t)
    (hb : ∀ j < cursor t, get w b' j = get w b j)
    (hv : ∀ i ∈ live t, v' i = v i) (hg : ∀ i ∈ live t, g' i = g i) :
    View w b' v' g' t := by
  induction t with
  | nil => trivial
  | cons u t ih =>
    have hs := start_le u (cursor t)
    rw [cursor] at hb
    rw [live] at hv hg
    rw [View] at h ⊢
    refine ⟨ih h.1 (fun j hj => hb j (by omega))
      (fun i hi => hv i (Finset.mem_insert_of_mem hi))
      (fun i hi => hg i (Finset.mem_insert_of_mem hi)),
      header_eq h.2.1 (fun j _ hj => hb j (by omega)), ?_, ?_⟩
    · rw [hv _ (Finset.mem_insert_self _ _)]
      exact (hb _ (by omega)).trans h.2.2.1
    · rw [hg _ (Finset.mem_insert_self _ _)]
      exact (hb _ (by omega)).trans h.2.2.2

theorem View.change (h : View w b v g t) {i : ℕ} (hi : i ∈ live t) (z : ZMod q)
    (he : get w b' (i+1) = z.val) (ho : ∀ j, j ≠ i+1 → get w b' j = get w b j) :
    View w b' v (Function.update g i z) t := by
  induction t with
  | nil => simp [live] at hi
  | cons u t ih =>
    have hs := start_le u (cursor t)
    rw [live, Finset.mem_insert] at hi
    rw [View] at h ⊢
    rcases hi with rfl | hi
    · refine ⟨View.keep h.1 (fun j hj => ho _ (by omega)) (fun _ _ => rfl)
        (fun j hj => Function.update_of_ne (old hj u) _ _),
        header_eq h.2.1 (fun j _ hj => ho _ (by omega)),
        (ho _ (by omega)).trans h.2.2.1, ?_⟩
      rw [Function.update_self]
      exact he
    · have := bounds hi
      refine ⟨ih h.1 hi, header_eq h.2.1 (fun j hj _ => ho _ (by omega)),
        (ho _ (by omega)).trans h.2.2.1, ?_⟩
      rw [Function.update_of_ne (old hi u).symm]
      exact (ho _ (by omega)).trans h.2.2.2

end DyadicRank.StoredBit.Stream
