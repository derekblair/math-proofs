import MathProofs.DyadicRank.SlabSetupFee
import MathProofs.DyadicRank.MomentLinkImage

/-! Each column occupies an interval of the caller's bit array.
The decoded function is only an observation of the array. -/
noncomputable section
namespace DyadicRank.MomentPacked
open Arena (Word)
open Sieve.Pinned.Discovery.Bitmap.Slab
variable {n k w l h : ℕ} {a b : Bank}

def view (k n w : ℕ) (a : Bank) (i : Fin n) : Word w :=
  load w (k+i.val*w) a

def edit (k : ℕ) (i : Fin n) (v : Word w) (a : Bank) :=
  store (k+i.val*w) v a

theorem keep (e : Window l h a b) (d : k+n*w ≤ l ∨ h ≤ k) :
    view k n w b = view k n w a := by
  funext i
  have hi := field_end k w i.isLt
  exact e.read (by omega : k+i.val*w+w ≤ l ∨ h ≤ k+i.val*w)

theorem edit_spec (i : Fin n) (v : Word w) (ha : k+n*w ≤ a.size) :
    Window k (k+n*w) a (edit k i v a) ∧
      view k n w (edit k i v a) = Function.update (view k n w a) i v := by
  have hi := field_end k w i.isLt
  obtain ⟨e,r⟩ := store_spec v (hi.trans ha)
  refine ⟨e.widen (Nat.le_add_right _ _) hi,?_⟩
  funext j
  by_cases hji : j = i
  · subst j
    rw [Function.update_self]
    exact r
  rw [Function.update_of_ne hji]
  have hd : j.val ≠ i.val := fun hx => hji (Fin.ext hx)
  rcases lt_or_gt_of_ne hd with hl | hg
  · exact e.read (Or.inl (field_end k w hl))
  · exact e.read (Or.inr (field_end k w hg))

def seed (k : ℕ) (f : Fin n → Word w) (a : Bank) :=
  meterCopy k id (Array.ofFn f) a n

theorem seed_spec (f : Fin n → Word w) (ha : k+n*w ≤ a.size) :
    Window k (k+n*w) a (seed k f a).1 ∧ view k n w (seed k f a).1 = f ∧
      (seed k f a).2 = n*w := by
  obtain ⟨e,t⟩ := copy_spec id (Array.ofFn f) ha
  rw [seed,meterCopy_eq]
  refine ⟨e,?_,rfl⟩
  funext i
  refine (t i.val i.isLt).trans ?_
  have hi : i.val < (Array.ofFn f).size := by rw [Array.size_ofFn]; exact i.isLt
  simp only [cell,Array.getElem?_eq_getElem hi,Option.map_some,Option.getD_some,
    Array.getElem_ofFn,Fin.eta,id_eq]

theorem probes (k : ℕ) (i : Fin n) (v : Word w) (a : Bank) :
    fetch w (k+i.val*w) a = (view k n w a i,w) ∧
    put w (k+i.val*w) v a = (edit k i v a,w) :=
  ⟨Prod.ext rfl (fetch_probes _ _ _),Prod.ext rfl (put_probes _ _ _ _)⟩

end DyadicRank.MomentPacked
