import MathProofs.DyadicRank.DeferredTree

/-! Lay the overlap rectangles in a single array. A directory stores
two fixed-width words per rectangle, including the empty ones. -/
noncomputable section
namespace DyadicRank.Cache.Slots.Deferred
open Arena Route Sparse
variable {n d k L start : ℕ} {vs xs : List (Fin n)}

abbrev CellWord (n : ℕ) := Word (bits (limit (Fin n)))

/-- A readable contiguous interval. The upper endpoint must also
fit the cursor, even when no word is read. -/
def Segment (L : ℕ) (mem : Array (Word k)) (start : ℕ) (l : List (Word k)) : Prop :=
  start+l.length < 2^L ∧ ∀ i, i < l.length → mem[start+i]? = l[i]?

theorem segments {mem : Array (Word k)} {a b : List (Word k)}
    (h : Segment L mem start (a++b)) :
    Segment L mem start a ∧ Segment L mem (start+a.length) b := by
  obtain ⟨hfit,he⟩ := h
  rw [List.length_append] at hfit
  refine ⟨⟨by omega,?_⟩,⟨by omega,?_⟩⟩
  · intro i hi
    rw [he i (by rw [List.length_append]; omega),List.getElem?_append_left hi]
  · intro i hi
    rw [Nat.add_assoc,he _ (by rw [List.length_append]; omega),
      List.getElem?_append_right (Nat.le_add_right ..),Nat.add_sub_cancel_left]

def readSlice (mem : Array (Word k)) (base len : Word L) :=
  Array.ofFn fun i : Fin len.val => mem[base.val+i.val]?.getD (narrow k 0)

theorem readSlice_eq {mem a : Array (Word k)} (h : Segment L mem start a.toList) :
    readSlice mem (narrow L start) (narrow L a.size) = a := by
  obtain ⟨hfit,he⟩ := h
  have ht : a.toList.length = a.size := by simp
  rw [ht] at hfit
  have hb := narrow_ok L start (by omega)
  have hl := narrow_ok L a.size (by omega)
  apply Array.ext
  · simp only [readSlice,Array.size_ofFn,hl]
  · intro i _ hi
    have hi' : i < a.toList.length := by rwa [ht]
    have hv : mem[start+i]? = some a[i] := by
      rw [he i hi',List.getElem?_eq_getElem hi',Array.getElem_toList]
    simp only [readSlice,Array.getElem_ofFn,hb,hv,Option.getD_some]

structure Slice (L : ℕ) (xs : List (Fin n)) where
  z : Selected xs.toFinset
  divisor : Word (spanBits n (keys z.ids).card + 1)
  base : Word L
  len : Word L

def locate (L start : ℕ) (a : Block xs) : Slice L xs :=
  ⟨a.z,a.divisor,narrow L start,narrow L a.counts.size⟩

def fetchSlice (mem : Array (CellWord n)) (s : Slice L xs) : Block xs :=
  ⟨s.z,s.divisor,readSlice mem s.base s.len⟩

theorem fetchSlice_eq {mem : Array (CellWord n)} (a : Block xs)
    (h : Segment L mem start a.counts.toList) :
    fetchSlice mem (locate L start a) = a := by
  simp only [fetchSlice,locate,readSlice_eq h]

def Guide (L : ℕ) : ℕ → List (Fin n) → Type
  | 0, _ => Unit
  | d+1, vs => Guide L d (left vs) × Guide L d (right vs) × Slice L (left vs) × Slice L (right vs)

/-- Postorder. Both children precede the two directed rectangles. -/
def flatten : (d : ℕ) → (vs : List (Fin n)) → Archive d vs → List (CellWord n)
  | 0, _, _ => []
  | d+1, vs, f =>
    ((flatten d (left vs) f.1 ++ flatten d (right vs) f.2.1) ++
      f.2.2.1.counts.toList) ++ f.2.2.2.counts.toList

def guide (L : ℕ) : (d : ℕ) → (vs : List (Fin n)) → ℕ → Archive d vs → Guide L d vs
  | 0, _, _, _ => ()
  | d+1, vs, start, f =>
    let j := start + (flatten d (left vs) f.1).length
    let x := j + (flatten d (right vs) f.2.1).length
    (guide L d (left vs) start f.1,guide L d (right vs) j f.2.1,
      locate L x f.2.2.1,locate L (x+f.2.2.1.counts.toList.length) f.2.2.2)

def fetchTree (mem : Array (CellWord n)) : (d : ℕ) → (vs : List (Fin n)) → Guide L d vs → Archive d vs
  | 0, _, _ => ()
  | d+1, vs, g =>
    (fetchTree mem d (left vs) g.1,fetchTree mem d (right vs) g.2.1,
      fetchSlice mem g.2.2.1,fetchSlice mem g.2.2.2)

theorem fetchTree_eq {mem : Array (CellWord n)} (f : Archive d vs)
    (h : Segment L mem start (flatten d vs f)) :
    fetchTree mem d vs (guide L d vs start f) = f := by
  induction d generalizing vs start with
  | zero => exact Subsingleton.elim (α := Unit) _ _
  | succ d ih =>
    rw [flatten] at h
    obtain ⟨habx,hy⟩ := segments h
    obtain ⟨hab,hx⟩ := segments habx
    obtain ⟨ha,hb⟩ := segments hab
    simp only [List.length_append,← Nat.add_assoc] at hx hy
    have el := ih f.1 ha
    have er := ih f.2.1 hb
    have ex := fetchSlice_eq f.2.2.1 hx
    have ey := fetchSlice_eq f.2.2.2 hy
    simp only [guide,fetchTree,el,er,ex,ey]
    -- The residual tuple is the nested product underlying Archive (d+1) vs.
    rfl

def cursorWidth (t : ℕ) := Nat.clog 2 (t+1)

structure PackedCounts (d : ℕ) (vs : List (Fin n)) where
  data : Array (CellWord n)
  directory : Guide (cursorWidth data.size) d vs

def writeCounts (d : ℕ) (vs : List (Fin n)) (f : Archive d vs) : PackedCounts d vs :=
  let mem := (flatten d vs f).toArray
  ⟨mem,guide (cursorWidth mem.size) d vs 0 f⟩

def readCounts (a : PackedCounts d vs) := fetchTree a.data d vs a.directory

theorem readCounts_writeCounts (d : ℕ) (vs : List (Fin n)) (f : Archive d vs) :
    readCounts (writeCounts d vs f) = f := by
  dsimp only [readCounts,writeCounts]
  apply fetchTree_eq
  constructor
  · have hs : (flatten d vs f).toArray.size = (flatten d vs f).length := by simp
    rw [Nat.zero_add,cursorWidth,hs]
    exact (Nat.lt_succ_self _).trans_le (Nat.le_pow_clog (by decide) _)
  · intro i _
    simp

end DyadicRank.Cache.Slots.Deferred
