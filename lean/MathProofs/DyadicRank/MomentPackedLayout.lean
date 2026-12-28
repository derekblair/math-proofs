import MathProofs.DyadicRank.MomentPackedField

/-! Four consecutive columns of vertex words. The last three
columns become free as soon as the final name has been assigned. -/
noncomputable section
namespace DyadicRank.MomentPacked
open Arena (Word)
open Batch (bits)
open MomentLink (Banks Ptr Tags Links address pointer pointer_address)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank Window)
variable {n k : ℕ} {a : Bank}

def heads (k n : ℕ) := k+n*bits n
def links (k n : ℕ) := heads k n+n*bits n
def sizes (k n : ℕ) := links k n+n*bits n
def stop (k n : ℕ) := sizes k n+n*bits n

def tagged (f : Fin n → Word (bits n)) : Tags n := fun i => (pointer n (f i)).getD i
def linked (f : Fin n → Word (bits n)) : Links n := fun i => pointer n (f i)

def see (k n : ℕ) (a : Bank) : Banks n :=
  ⟨tagged (view k n (bits n) a),linked (view (heads k n) n (bits n) a),
   linked (view (links k n) n (bits n) a),view (sizes k n) n (bits n) a⟩

theorem tagged_edit (f : Fin n → Word (bits n)) (i v : Fin n) :
    tagged (Function.update f i (address (some v))) = Function.update (tagged f) i v := by
  funext x
  by_cases h : x = i
  · subst x
    simp only [tagged,Function.update_self,pointer_address,Option.getD_some]
  · simp only [tagged,Function.update_of_ne h]

theorem linked_edit (f : Fin n → Word (bits n)) (i : Fin n) (v : Ptr n) :
    linked (Function.update f i (address v)) = Function.update (linked f) i v := by
  funext x
  by_cases h : x = i
  · subst x
    simp only [linked,Function.update_self,pointer_address]
  · simp only [linked,Function.update_of_ne h]

def putTag (k : ℕ) (i : Fin n) (v : Fin n) (a : Bank) :=
  edit k i (address (some v)) a

theorem putTag_spec (i : Fin n) (v : Fin n) (ha : stop k n ≤ a.size) :
    Window k (stop k n) a (putTag k i v a) ∧
      see k n (putTag k i v a) =
        { see k n a with tag := Function.update (see k n a).tag i v } := by
  obtain ⟨e,r⟩ := edit_spec (k := k) (a := a) i (address (some v)) (by simp only [stop,sizes,links,heads] at ha ⊢; omega)
  refine ⟨e.widen le_rfl (by unfold stop sizes links heads; omega),?_⟩
  simp only [putTag,see,r,tagged_edit,
    keep (k := (heads k n)) (n := n) (w := bits n) e (Or.inr le_rfl),
    keep (k := (links k n)) (n := n) (w := bits n) e (Or.inr (by simp only [heads,links]; omega)),
    keep (k := (sizes k n)) (n := n) (w := bits n) e (Or.inr (by simp only [heads,links,sizes]; omega))]

def putHead (k : ℕ) (i : Fin n) (v : Ptr n) (a : Bank) :=
  edit (heads k n) i (address v) a

theorem putHead_spec (i : Fin n) (v : Ptr n) (ha : stop k n ≤ a.size) :
    Window k (stop k n) a (putHead k i v a) ∧
      see k n (putHead k i v a) =
        { see k n a with head := Function.update (see k n a).head i v } := by
  obtain ⟨e,r⟩ := edit_spec (k := (heads k n)) (a := a) i (address v) (by simp only [stop,sizes,links,heads] at ha ⊢; omega)
  refine ⟨e.widen (by unfold heads; omega) (by unfold stop sizes links; omega),?_⟩
  simp only [putHead,see,r,linked_edit,
    keep (k := k) (n := n) (w := bits n) e (Or.inl le_rfl),
    keep (k := (links k n)) (n := n) (w := bits n) e (Or.inr le_rfl),
    keep (k := (sizes k n)) (n := n) (w := bits n) e (Or.inr (by simp only [heads,links,sizes]; omega))]

def putLink (k : ℕ) (i : Fin n) (v : Ptr n) (a : Bank) :=
  edit (links k n) i (address v) a

theorem putLink_spec (i : Fin n) (v : Ptr n) (ha : stop k n ≤ a.size) :
    Window k (stop k n) a (putLink k i v a) ∧
      see k n (putLink k i v a) =
        { see k n a with link := Function.update (see k n a).link i v } := by
  obtain ⟨e,r⟩ := edit_spec (k := (links k n)) (a := a) i (address v) (by simp only [stop,sizes,links,heads] at ha ⊢; omega)
  refine ⟨e.widen (by unfold links heads; omega) (by unfold stop sizes; omega),?_⟩
  simp only [putLink,see,r,linked_edit,
    keep (k := k) (n := n) (w := bits n) e (Or.inl (by simp only [heads,links]; omega)),
    keep (k := (heads k n)) (n := n) (w := bits n) e (Or.inl le_rfl),
    keep (k := (sizes k n)) (n := n) (w := bits n) e (Or.inr le_rfl)]

def putSize (k : ℕ) (i : Fin n) (v : Word (bits n)) (a : Bank) :=
  edit (sizes k n) i v a

theorem putSize_spec (i : Fin n) (v : Word (bits n)) (ha : stop k n ≤ a.size) :
    Window k (stop k n) a (putSize k i v a) ∧
      see k n (putSize k i v a) =
        { see k n a with size := Function.update (see k n a).size i v } := by
  obtain ⟨e,r⟩ := edit_spec (k := (sizes k n)) (a := a) i v ha
  refine ⟨e.widen (by unfold sizes links heads; omega) le_rfl,?_⟩
  simp only [putSize,see,r,
    keep (k := k) (n := n) (w := bits n) e (Or.inl (by simp only [heads,links,sizes]; omega)),
    keep (k := (heads k n)) (n := n) (w := bits n) e (Or.inl (by simp only [heads,links,sizes]; omega)),
    keep (k := (links k n)) (n := n) (w := bits n) e (Or.inl le_rfl)]

end DyadicRank.MomentPacked
