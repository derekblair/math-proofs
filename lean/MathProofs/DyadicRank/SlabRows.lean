import MathProofs.DyadicRank.SlabWindow

/-! Lay out a fixed-length array at a bit offset. The source is
needed only for initialization and as a witness to the layout. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap.Slab
open Arena (Word narrow)
variable {α : Type} {w k m i l h : ℕ} {a b : Bank} {xs : Array α} {f : α → Word w}

def cell (f : α → Word w) (xs : Array α) (i : ℕ) :=
  (xs[i]?.map f).getD (narrow w 0)

def Tracks (k m : ℕ) (f : α → Word w) (xs : Array α) (a : Bank) : Prop :=
  ∀ j < m, load w (k+j*w) a = cell f xs j

theorem field_end (k w : ℕ) (hi : i < m) : k+i*w+w ≤ k+m*w := by
  rw [Nat.add_assoc,← Nat.succ_mul]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hi) _

theorem Tracks.keep (t : Tracks k m f xs a) (e : Window l h a b)
    (hd : k+m*w ≤ l ∨ h ≤ k) : Tracks k m f xs b := by
  intro j hj
  have he := field_end k w hj
  exact (e.read (by omega : k+j*w+w ≤ l ∨ h ≤ k+j*w)).trans (t j hj)

theorem Tracks.edit (t : Tracks k m f xs a) (hs : xs.size = m)
    (ha : k+m*w ≤ a.size) (hi : i < m) (x : α) :
    Window k (k+m*w) a (store (k+i*w) (f x) a) ∧
      Tracks k m f (xs.setIfInBounds i x) (store (k+i*w) (f x) a) := by
  have he := field_end k w hi
  obtain ⟨e,r⟩ := store_spec (f x) (he.trans ha)
  have hx : i < xs.size := hi.trans_eq hs.symm
  refine ⟨e.widen (Nat.le_add_right _ _) he,?_⟩
  intro j hj
  by_cases hji : j = i
  · subst j
    simp [r,cell,Array.getElem?_setIfInBounds,hx]
  have hd : k+j*w+w ≤ k+i*w ∨ k+i*w+w ≤ k+j*w := by
    rcases lt_or_gt_of_ne hji with hlt | hgt
    · exact Or.inl (field_end k w hlt)
    · exact Or.inr (field_end k w hgt)
  rw [e.read hd,t j hj]
  simp only [cell,Array.getElem?_setIfInBounds,ite_eq_left hx]
  split_ifs <;> first | rfl | omega

def copy (k : ℕ) (f : α → Word w) (xs : Array α) (a : Bank) : ℕ → Bank
  | 0 => a
  | j+1 => store (k+j*w) (cell f xs j) (copy k f xs a j)

theorem copy_spec (f : α → Word w) (xs : Array α) (ha : k+m*w ≤ a.size) :
    Window k (k+m*w) a (copy k f xs a m) ∧ Tracks k m f xs (copy k f xs a m) := by
  induction m with
  | zero => exact ⟨Window.refl _ _ _,fun _ hj => by omega⟩
  | succ m ih =>
    rw [Nat.succ_mul,← Nat.add_assoc] at ha
    obtain ⟨e,t⟩ := ih (by omega)
    obtain ⟨u,r⟩ := store_spec (a := copy k f xs a m) (k := k+m*w) (cell f xs m)
      (by rw [e.size]; exact ha)
    rw [copy,Nat.succ_mul,← Nat.add_assoc]
    refine ⟨(e.widen le_rfl (Nat.le_add_right _ _)).trans
      (u.widen (Nat.le_add_right _ _) le_rfl),?_⟩
    intro i hi
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | hlt
    · exact r
    · exact t.keep u (Or.inl le_rfl) i hlt

end DyadicRank.Sieve.Pinned.Discovery.Bitmap.Slab
