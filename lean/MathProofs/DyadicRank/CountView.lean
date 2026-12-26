import MathProofs.DyadicRank.CountWriter

/-! An entry of the packed rectangle uses the original row and winner
bijections. Only the offset within the rectangle is supplied by this
indexing convention. The base addition is performed on the cursor. -/
noncomputable section
namespace DyadicRank.Cache.Slots.Deferred
open Arena Route Sparse
variable {n L start k p : ℕ} {h : Heap n} {N : Input n} {xs ys : List (Fin n)}

def look (mem : Array (Word k)) (base : Word L) (i : ℕ) :=
  let a := advance L base.val i
  (mem[a.1.val]?.getD (narrow k 0),a.2 + transfer L k)

theorem look_spec {mem a : Array (Word k)} (hs : Segment L mem start a.toList)
    (i : ℕ) (hi : i < a.size) :
    look mem (narrow L start) i = (a[i],L + transfer L k) := by
  obtain ⟨ht,he⟩ := hs
  have hi' : i < a.toList.length := by simpa using hi
  have hv : mem[start+i]? = some a[i] := by
    rw [he i hi',List.getElem?_eq_getElem hi',Array.getElem_toList]
  have ha := advance_spec (L := L) (x := start) (y := i) (by omega)
  simp only [look,narrow_ok L start (by omega),ha.2,hv,Option.getD_some]
  rw [ha.1]

def viewCounts (mem : Array (CellWord n)) (a : Slice L xs) :
    Matrix xs.toFinset (keys a.z.ids) ℤ :=
  Matrix.of fun i j =>
    let u := address (rowOrder xs) (winnerOrder a.z) (i,j)
    ((look mem a.base u.val).1.val : ℤ)

theorem viewCounts_eq {mem : Array (CellWord n)} (t : Index h p (panel N xs ys).1)
    (a : Panel xs) (hs : Segment L mem start (rectangleWords h p xs a.z).toList) :
    viewCounts mem (locate L start (retainCounts h p xs a)) =
      Sparse.cross (support N xs.toFinset ys.toFinset) (keys a.z.ids) := by
  rw [← rectangleWords_eq t a.z]
  ext i j
  let u := address (rowOrder xs) (winnerOrder a.z) (i,j)
  have hu : u.val < (rectangleWords h p xs a.z).size := by
    simp only [rectangleWords,encode,Array.size_map,rectangleCells,pack,Array.size_ofFn]
    exact u.isLt
  change ((look mem (narrow L start) u.val).1.val : ℤ) =
    (((rectangleWords h p xs a.z)[u.val]?.getD (narrow (bits (limit (Fin n))) 0)).val : ℤ)
  simp only [look_spec hs u.val hu,Array.getElem?_eq_getElem hu,Option.getD_some]

/-- At the end of packing the individual rectangles and the common
array can coexist. Count the identifiers and divisors once by sharing
the descriptors, and allow both copies of every count. -/
def jointBits (n r d : ℕ) :=
  payloadLimit n r d n + d*n*r*bits (limit (Fin n)) + directoryFee d*(2*tapeWidth n d)

theorem jointBits_le (o : Order (Fin n)) (v : Image n) (e : Ready o N v)
    {r : ℕ} (hr : bounded (host N) r (depth o) o.vertices) (α : ℕ) :
    let d := depth o
    let f := snapshot v.mem d o.vertices v.root
    let u := writeTape α (tapeWidth n d) d o.vertices f
    payloadTotal d o.vertices f + u.1.size*bits (limit (Fin n)) +
      directoryFee d*(2*tapeWidth n d) ≤ jointBits n r d := by
  obtain ⟨hs,ht⟩ := space e.tree hr
  rw [length_eq] at hs ht
  have hf := snapshot_fits o v e
  have he := (writeTape_spec α _ hf).1
  rw [measureCounts_spec (L := tapeWidth n (depth o))
    (snapshot v.mem (depth o) o.vertices v.root) 0 (by rw [zero_add]; exact hf),zero_add] at he
  exact Nat.add_le_add_right (Nat.add_le_add ht
    (Nat.mul_le_mul_right _ (he.symm.trans_le hs))) _

end DyadicRank.Cache.Slots.Deferred
