import MathProofs.DyadicRank.StoredRetainedRoot

/-! Rebuild the inverse from the retained permutation in the spent
identifier area and take a copy. The returned data no longer refer
to the input bank. -/
noncomputable section
namespace DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Archive.Retained
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank fetch fetch_probes Window)
open Lookup (Packed)

structure Cache where
  image : Image
  inverse : Array ℕ
  probes : ℕ

def Cache.index (c : Cache) {n : ℕ} (x : Fin n) := cell c.inverse x.val

def Cache.store (c : Cache) (q : ℕ) {n : ℕ} (o : Order (Fin n)) :=
  interpret (n := n) q c.index (depth o) 0 n c.image.tree

def back (p : Plan) (b : Bank) (i : ℕ) :=
  let u := fetch p.w (p.ids+p.w*i) b
  (u.1.val,u.2)

def cache (p : Plan) (src : ℕ) (b : Bank) : Cache :=
  let t := read p b
  let u := Label.scatter p.ids p.w p.n 0 src b
  let v := collect (back p u.1) p.n
  ⟨t,v.1,t.probes+u.2+v.2⟩

variable {p : Plan} {src q r : ℕ} {o : Order (Fin p.n)} {b : Bank}

theorem cache_inverse (hp : Packed src p.w b (pos o.vertices)) (hc : p.n ≤ 2^p.w)
    (hr : p.ids+p.w*p.n ≤ b.size) :
    let c := cache p src b
    Inverse o c.index ∧ c.inverse.size = p.n ∧ c.probes ≤ c.image.probes+3*p.w*p.n := by
  have h := Label.scatter_spec o.nodup hp (i := 0) (by rw [zero_add,Arena.length_eq]; exact hc) hr
  rw [Arena.length_eq] at h
  obtain ⟨_,ht,hu⟩ := h
  let u := Label.scatter p.ids p.w p.n 0 src b
  have hv : (collect (back p u.1) p.n).2 ≤ p.n*p.w := by
    apply probes
    intro i _
    simp only [back,fetch_probes,le_refl]
  refine ⟨?_,size ..,?_⟩
  · intro x
    change cell (collect (back p u.1) p.n).1 x.val = _
    rw [get _ x.isLt]
    exact (ht x (Arena.covered o x)).trans (Nat.zero_add _)
  · exact (Nat.add_le_add (Nat.add_le_add_left hu.le (read p b).probes) hv).trans_eq (by
      simp only [cache]; ring)

structure Certified (q r : ℕ) (p : Plan) (o : Order (Fin p.n)) (G : Route.Input p.n)
    (c : Cache) : Prop where
  holds : Hier.Holds (Sparse.edge (ZMod q) G) (depth o) o.vertices (c.store q o)
  fits : Hier.Fits r (depth o) (c.store q o)
  words : c.inverse.size+c.image.tree.words ≤ p.n+spaceBound p r
  probes : c.probes ≤ readBound p r+3*p.w*p.n

theorem cache_spec [Fact q.Prime] {G : Route.Input p.n} {z : Emit.Sent}
    (hp : Packed src p.w z.bank (pos o.vertices)) (hc : p.n ≤ 2^p.w)
    (hr : p.ids+p.w*p.n ≤ z.bank.size) (hG : ∀ x, x ∉ G x)
    (hb : DyadicRank.bounded (Sparse.host G) r (depth o) o.vertices)
    (hz : Stored p q r (Raw.positioned o G) z) :
    Certified q r p o G (cache p src z.bank) ∧
    (cache p src z.bank).image.next = p.top+p.w*z.count := by
  obtain ⟨hf,he,hw⟩ := cache_inverse hp hc hr
  obtain ⟨hs,hn,hu⟩ := root hG hf hb hz
  have hd : depth o = p.depth := by rw [depth,Arena.length_eq]; rfl
  have ht := hs.words
  rw [hd] at ht
  exact ⟨⟨hs.holds,hs.fits,Nat.add_le_add he.le ht,hw.trans (Nat.add_le_add_right hu _)⟩,hn⟩

end DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Archive.Retained
