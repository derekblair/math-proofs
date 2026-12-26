import MathProofs.DyadicRank.CountCursor

/-! Count first, then request exactly that many slots. Neither pass visits
a child twice. Flattening and prefix lengths occur only in the specification. -/
noncomputable section
namespace DyadicRank.Cache.Slots.Deferred
open Arena Route Sparse
variable {n d L : ℕ} {vs : List (Fin n)} {N : Input n}

private theorem countLength (a : Array (CellWord n)) : a.toList.length = a.size := by simp

def measureCounts (L : ℕ) : (d : ℕ) → (vs : List (Fin n)) → Archive d vs → ℕ → ℕ
  | 0, _, _, i => i
  | d+1, vs, f, i =>
    let j := measureCounts L d (left vs) f.1 i
    let x := measureCounts L d (right vs) f.2.1 j
    let y := (advance L x f.2.2.1.counts.size).1.val
    (advance L y f.2.2.2.counts.size).1.val

theorem measureCounts_spec (f : Archive d vs) (i : ℕ) (ht : i+(flatten d vs f).length < 2^L) :
    measureCounts L d vs f i = i+(flatten d vs f).length := by
  induction d generalizing vs i with
  | zero => rfl
  | succ d ih =>
    simp only [flatten,List.length_append,countLength] at ht ⊢
    simp only [measureCounts]
    rw [ih f.1 i (by omega),
      ih f.2.1 (i+(flatten d (left vs) f.1).length) (by omega)]
    rw [(advance_spec (L := L) (x := i + (flatten d (left vs) f.1).length +
        (flatten d (right vs) f.2.1).length) (y := f.2.2.1.counts.size) (by omega)).2]
    rw [(advance_spec (L := L) (x := i + (flatten d (left vs) f.1).length +
        (flatten d (right vs) f.2.1).length + f.2.2.1.counts.size)
        (y := f.2.2.2.counts.size) (by omega)).2]
    omega

abbrev CountTape (n L : ℕ) := Tape (bits (limit (Fin n))) L

def emit (α : ℕ) : (d : ℕ) → (vs : List (Fin n)) → Archive d vs →
    CountTape n L → CountTape n L × Guide L d vs
  | 0, _, _, t => (t,())
  | d+1, vs, f, t =>
    let l := emit α d (left vs) f.1 t
    let u := emit α d (right vs) f.2.1 l.1
    let x := copyArray α f.2.2.1.counts u.1
    let y := copyArray α f.2.2.2.counts x
    (y,l.2,u.2,locate L u.1.pos.val f.2.2.1,locate L x.pos.val f.2.2.2)

def loopFee (n α L d t : ℕ) :=
  t*copyRate α L (bits (limit (Fin n))) + directoryFee d*(L+1)

set_option maxHeartbeats 800000 in
theorem emit_spec (α : ℕ) (f : Archive d vs) (t : CountTape n L)
    (ht : t.pos.val+(flatten d vs f).length < 2^L) :
    let u := emit α d vs f t
    u.1.data.toList = t.data.toList ++ flatten d vs f ∧
    u.1.pos.val = t.pos.val+(flatten d vs f).length ∧
    u.1.cost = t.cost+loopFee n α L d (flatten d vs f).length ∧
    u.2 = guide L d vs t.pos.val f := by
  induction d generalizing vs t with
  | zero =>
    simp [emit,flatten,loopFee,directoryFee,guide]
    rfl
  | succ d ih =>
    simp only [flatten,List.length_append,countLength] at ht
    let l := emit α d (left vs) f.1 t
    let u := emit α d (right vs) f.2.1 l.1
    let x := copyArray α f.2.2.1.counts u.1
    obtain ⟨el,pl,cl,gl⟩ := ih f.1 t (by omega)
    have hl : l.1.pos.val = t.pos.val + (flatten d (left vs) f.1).length := pl
    obtain ⟨eu,pu,cu,gu⟩ := ih f.2.1 l.1 (by omega)
    have hu : u.1.pos.val = t.pos.val + (flatten d (left vs) f.1).length +
        (flatten d (right vs) f.2.1).length := pu.trans (congrArg
          (· + (flatten d (right vs) f.2.1).length) hl)
    obtain ⟨ex,px,cx⟩ := copyArray_spec α f.2.2.1.counts u.1 (by omega)
    have hx : x.pos.val = u.1.pos.val + f.2.2.1.counts.size := px
    obtain ⟨ey,py,cy⟩ := copyArray_spec α f.2.2.2.counts x (by omega)
    dsimp only [x,u,l] at ey py cy ex px cx eu pu cu gu
    refine ⟨?_,?_,?_,?_⟩
    · simp only [emit,flatten,ey,ex,eu,el,List.append_assoc]
    · simp only [emit,flatten,py,px,pu,pl,List.length_append,countLength,← Nat.add_assoc]
    · simp only [emit,flatten,cy,cx,cu,cl,List.length_append,countLength,loopFee,directoryFee]
      ring
    · simp only [emit,guide,gu,gl,px,pu,pl,countLength]
      rfl

/-- Charge one descriptor length read on each pass, a sizing addition
and two directory stores per rectangle in addition to the copy loop. -/
def writerFee (n α L d t : ℕ) :=
  loopFee n α L d t + directoryFee d*(4*transfer α L + L)

/-- Both sizing policies supply the exact capacity. The price includes
the length addition on the sizing pass and the common writer. -/
def writeWithCapacity (α L d : ℕ) (vs : List (Fin n)) (f : Archive d vs) (cap : ℕ) :=
  let t : CountTape n L := ⟨Array.emptyWithCapacity cap,narrow L 0,0⟩
  let u := emit α d vs f t
  (u.1.data,u.2,u.1.cost + directoryFee d*(4*transfer α L + L))

def writeTape (α L d : ℕ) (vs : List (Fin n)) (f : Archive d vs) :=
  writeWithCapacity α L d vs f (measureCounts L d vs f 0)

theorem writeTape_spec (α : ℕ) (f : Archive d vs) (ht : (flatten d vs f).length < 2^L) :
    let u := writeTape α L d vs f
    measureCounts L d vs f 0 = u.1.size ∧
    Segment L u.1 0 (flatten d vs f) ∧
    u.2.1 = guide L d vs 0 f ∧
    u.2.2 = writerFee n α L d (flatten d vs f).length := by
  let cap := measureCounts L d vs f 0
  let t : CountTape n L := ⟨Array.emptyWithCapacity cap,narrow L 0,0⟩
  let u := emit α d vs f t
  have hz : t.pos.val = 0 := narrow_ok _ _ (by positivity)
  obtain ⟨he,_,hc,hg⟩ := emit_spec α f t (by rw [hz,zero_add]; exact ht)
  have hl : u.1.data.toList = flatten d vs f := he
  have hs := congrArg List.length hl
  rw [countLength] at hs
  rw [hz] at hg
  refine ⟨(measureCounts_spec f 0 (L := L) (by omega)).trans (by rw [zero_add]; exact hs.symm),
    ⟨by rw [zero_add]; exact ht,?_⟩,hg,?_⟩
  · intro i _
    change u.1.data[0+i]? = _
    rw [← hl,zero_add]
    simp
  · have hcost : u.1.cost = loopFee n α L d (flatten d vs f).length :=
      hc.trans (Nat.zero_add _)
    exact congrArg (· + directoryFee d*(4*transfer α L + L)) hcost

/-- Width is fixed before selection, even if the supplied proof uses r > n. -/
def tapeWidth (n d : ℕ) := cursorWidth (d*n*n)

theorem host_bound (N : Input n) (d : ℕ) (vs : List (Fin n)) :
    bounded (host N) n d vs := by
  have hcut (xs ys : List (Fin n)) :
      (cut (host N) xs.toFinset ys.toFinset).rank ≤ n := by
    simpa only [Fintype.card_fin] using
      Matrix.rank_le_card_height (cut (host N) xs.toFinset ys.toFinset)
  induction d generalizing vs with
  | zero => trivial
  | succ d ih => exact fun _ => ⟨hcut _ _,hcut _ _,ih _,ih _⟩

theorem snapshot_fits (o : Order (Fin n)) (v : Image n) (e : Ready o N v) :
    (flatten (depth o) o.vertices (snapshot v.mem (depth o) o.vertices v.root)).length <
      2^tapeWidth n (depth o) := by
  have h := (space e.tree (host_bound N _ _)).1
  rw [length_eq] at h
  exact (Nat.lt_succ_of_le h).trans_le (Nat.le_pow_clog (by decide) _)

theorem writerFee_mono (n α L d : ℕ) : Monotone (writerFee n α L d) :=
  fun _ _ h => Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_right _ h) _) _

end DyadicRank.Cache.Slots.Deferred
