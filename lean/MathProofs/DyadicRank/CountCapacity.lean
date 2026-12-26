import MathProofs.DyadicRank.CountWriter

/-! Each proper prefix of each copy points to the next unused slot
strictly below the measured capacity. This is a statement about the
array indices, independent of any runtime allocation strategy. -/
noncomputable section
namespace DyadicRank.Cache.Slots.Deferred
open Arena Route Sparse
variable {k L n d : ℕ} {vs : List (Fin n)} {N : Input n}

theorem prefix_size (α : ℕ) (src : Array (Word k)) (m : Word L) (hm : m.val = src.size)
    (j : ℕ) (i : Word L) (t : Tape k L) (hi : i.val+j ≤ src.size)
    (ht : t.pos.val+j < 2^L) :
    let u := copyLoop α src m j i t
    u.data.size = t.data.size+j ∧ u.pos.val = t.pos.val+j := by
  induction j generalizing i t with
  | zero => exact ⟨rfl,rfl⟩
  | succ j ih =>
    have h : i.val < src.size := by omega
    have ha := (advance_spec (x := i.val) (y := 1) (L := L)
      (by have := m.isLt; omega)).2
    have hb := (advance_spec (x := t.pos.val) (y := 1) (L := L) (by omega)).2
    let v : Tape k L := ⟨t.data.push (src[i.val]?.getD (narrow k 0)),(advance L t.pos.val 1).1,
      t.cost + (transfer α k + transfer L k + L + (advance L i.val 1).2 +
        (advance L t.pos.val 1).2 + 1)⟩
    have hv : v.pos.val = t.pos.val+1 := hb
    have hs : v.data.size = t.data.size+1 := by simp [v]
    obtain ⟨hd,hp⟩ := ih (advance L i.val 1).1 v
      (by rw [ha]; omega) (by rw [hv]; omega)
    simp only [copyLoop,before_spec,hm,decide_eq_true_eq,ite_eq_left h]
    exact ⟨hd.trans (by rw [hs]; omega),hp.trans (by rw [hv]; omega)⟩

def Within (α cap : ℕ) (src : Array (Word k)) (t : Tape k L) : Prop :=
  ∀ j, j < src.size →
    let u := copyLoop α src (narrow L src.size) j (narrow L 0) t
    u.data.size = u.pos.val ∧ u.pos.val < cap

theorem copy_within (α cap : ℕ) (src : Array (Word k)) (t : Tape k L)
    (he : t.data.size = t.pos.val) (hs : t.pos.val+src.size ≤ cap) (hc : cap < 2^L) :
    Within α cap src t ∧ (copyArray α src t).data.size = (copyArray α src t).pos.val ∧
      (copyArray α src t).pos.val = t.pos.val+src.size := by
  obtain ⟨hd,hp,_⟩ := copyArray_spec α src t (hs.trans_lt hc)
  refine ⟨?_,?_,hp⟩
  · intro j hj
    have hz := narrow_ok L 0 (by positivity)
    obtain ⟨ha,hb⟩ := prefix_size α src (narrow L src.size) (narrow_ok _ _ (by omega))
      j (narrow L 0) t (by rw [hz]; omega) (by omega)
    exact ⟨ha.trans (by rw [he,hb]),hb.trans_lt (by omega)⟩
  · have h := congrArg List.length hd
    rw [hp,← he]
    simpa using h

def FitsTape (α cap : ℕ) :
    (d : ℕ) → (vs : List (Fin n)) → Archive d vs → CountTape n L → Prop
  | 0, _, _, _ => True
  | d+1, vs, f, t =>
    let l := (emit α d (left vs) f.1 t).1
    let u := (emit α d (right vs) f.2.1 l).1
    let x := copyArray α f.2.2.1.counts u
    FitsTape α cap d (left vs) f.1 t ∧ FitsTape α cap d (right vs) f.2.1 l ∧
      Within α cap f.2.2.1.counts u ∧ Within α cap f.2.2.2.counts x

set_option maxHeartbeats 800000 in
theorem emit_within (α cap : ℕ) (f : Archive d vs) (t : CountTape n L)
    (he : t.data.size = t.pos.val) (hs : t.pos.val+(flatten d vs f).length ≤ cap)
    (hc : cap < 2^L) :
    FitsTape α cap d vs f t ∧
      (emit α d vs f t).1.data.size = (emit α d vs f t).1.pos.val := by
  induction d generalizing vs t with
  | zero => exact ⟨trivial,he⟩
  | succ d ih =>
    have hx : f.2.2.1.counts.toList.length = f.2.2.1.counts.size := by simp
    have hy : f.2.2.2.counts.toList.length = f.2.2.2.counts.size := by simp
    simp only [flatten,List.length_append,hx,hy] at hs
    let l := (emit α d (left vs) f.1 t).1
    let u := (emit α d (right vs) f.2.1 l).1
    let x := copyArray α f.2.2.1.counts u
    obtain ⟨al,el⟩ := ih f.1 t he (by omega)
    have pl : l.pos.val = t.pos.val+(flatten d (left vs) f.1).length :=
      (emit_spec α f.1 t (by omega)).2.1
    obtain ⟨au,eu⟩ := ih f.2.1 l el (by omega)
    have pu : u.pos.val = l.pos.val+(flatten d (right vs) f.2.1).length :=
      (emit_spec α f.2.1 l (by omega)).2.1
    obtain ⟨ax,ex,px⟩ := copy_within α cap f.2.2.1.counts u eu (by omega) hc
    have hp : x.pos.val = u.pos.val+f.2.2.1.counts.size := px
    obtain ⟨ay,ey,_⟩ := copy_within α cap f.2.2.2.counts x ex (by omega) hc
    exact ⟨⟨al,au,ax,ay⟩,ey⟩

theorem capacity_spec (o : Order (Fin n)) (v : Image n) (e : Ready o N v) (α : ℕ) :
    let d := depth o
    let L := tapeWidth n d
    let f := snapshot v.mem d o.vertices v.root
    let cap := measureCounts L d o.vertices f 0
    FitsTape α cap d o.vertices f
      (⟨Array.emptyWithCapacity cap,narrow L 0,0⟩ : CountTape n L) := by
  let d := depth o
  let L := tapeWidth n d
  let f := snapshot v.mem d o.vertices v.root
  let cap := measureCounts L d o.vertices f 0
  let t : CountTape n L := ⟨Array.emptyWithCapacity cap,narrow L 0,0⟩
  have hz : t.pos.val = 0 := narrow_ok _ _ (by positivity)
  have hs := snapshot_fits o v e
  have he : cap = (flatten d o.vertices f).length :=
    (measureCounts_spec (L := L) f 0 (by rw [zero_add]; exact hs)).trans (zero_add _)
  exact (emit_within α cap f t (by rw [hz]; rfl) (by rw [hz,zero_add]; exact he.ge)
    (he.trans_lt hs)).1

end DyadicRank.Cache.Slots.Deferred
