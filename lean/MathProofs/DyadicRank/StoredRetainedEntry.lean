import MathProofs.DyadicRank.StoredRetainedStrip

/-! The same positions are used for the query key, the compressed
arrays and the reindexed panel, including in the reverse direction. -/
noncomputable section
namespace DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Archive.Retained
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
open Lookup (Packed)
variable {n q w s i x lo y : ℕ} [Fact q.Prime] {b : Bank} {o : Order (Fin n)}
  {G : Route.Input n} {f : Fin n → ℕ} {xs : List ℕ}

theorem panel_eq {d t : ℕ} {N : Rows} {B : Matrix (Fin d) (Fin n) (ZMod q)}
    (he : matrix q (task i x lo y).rows.length d t w b * B =
      panel (ZMod q) n N (lo,lo+y) (task i x lo y).rows) :
    ∀ (j : Fin x) (z : Fin n), (matrix q x d t w b * B) j z =
      if hit (lo,lo+y) (N (i+j.val)) z.val then 1 else 0 := by
  have h : ∀ (j : Fin (task i x lo y).rows.length) (z : Fin n),
      (matrix q (task i x lo y).rows.length d t w b * B) j z =
      if hit (lo,lo+y) (N (i+j.val)) z.val then 1 else 0 := by
    intro j z
    rw [he]
    simp [panel,StoredPivot.mat,supports,task,Job.rows,List.get_eq_getElem]
    rfl
  rw [show (task i x lo y).rows.length = x from List.length_range'] at h
  exact h

theorem entry (hf : Inverse o f)
    (hv : Valid q n w (Raw.positioned o G) (task i x lo y) xs)
    (hp : Packed s w b xs) (a c : Fin n)
    (ha : i ≤ f a ∧ f a < i+x) (hc : lo ≤ f c ∧ f c < lo+y) :
    Hier.entry ((unpack s w x lo y b).data.strip q f i lo) a c =
      Sparse.edge (ZMod q) G a c := by
  obtain ⟨_,_,_,B,hb,he⟩ := hv s b hp
  let j : Fin x := ⟨f a-i,by omega⟩
  let z : Fin n := ⟨f c,hf.lt c⟩
  have hm := product (header s w x b) hb j z (lo := lo) (y := y) hc
  have hu := panel_eq (i := i) (x := x) (lo := lo) (y := y) he j z
  have hi : i+j.val = f a := Nat.add_sub_of_le ha.1
  have hz : z.val = f c := rfl
  rw [hi,hz] at hu
  simp only [hit,hf.mem G a c,hc.1,hc.2,and_true] at hu
  rw [Hier.entry,Block.strip,List.map_ofFn,Fin.sum_ofFn]
  exact hm.trans hu

end DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Archive.Retained
