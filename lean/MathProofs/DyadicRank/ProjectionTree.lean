import MathProofs.DyadicRank.DirectTree

/-! Compose the projection frames in postorder. Each returned left
factor has a persistent destination outside the scratch stack. -/
noncomputable section
namespace DyadicRank.Cache.Slots.Deferred.Direct
open Arena Route Sparse Finset
open BufferStack (Plan peak steps)
variable {n d L p r : ℕ} {xs ys vs : List (Fin n)} {N : Input n} {h : Heap n}

def frames (a : Slice L xs) :=
  Shared.projectionPlan xs.toFinset.card (keys a.z.ids).card

def retained (a : Slice L xs) := xs.toFinset.card * (keys a.z.ids).card

def layout : (d : ℕ) → (vs : List (Fin n)) → Guide L d vs → Plan × ℕ
  | 0, _, _ => (.empty,0)
  | d+1, vs, g =>
    let l := layout d (left vs) g.1
    let u := layout d (right vs) g.2.1
    let x := g.2.2.1
    let y := g.2.2.2
    (.seq (.seq l.1 u.1) (.seq (frames x) (frames y)),l.2+u.2+retained x+retained y)

theorem layout_visits (g : Guide L d vs) :
    BufferStack.visits (layout d vs g).1 ≤ 3*steps (layout d vs g).1+1 := by
  induction d generalizing vs with
  | zero => exact le_refl 1
  | succ d ih =>
    have hl := ih g.1
    have hu := ih g.2.1
    have hx := Shared.projection_visits (left vs).toFinset.card (keys g.2.2.1.z.ids).card
    have hy := Shared.projection_visits (right vs).toFinset.card (keys g.2.2.2.z.ids).card
    simp only [layout,BufferStack.visits,BufferStack.steps_seq,frames]
    omega

theorem frame_bound (L start : ℕ) (t : Index h p (panel N xs ys).1)
    (hr : (cut (host N) xs.toFinset ys.toFinset).rank ≤ r) :
    let b := reference h p xs
    let a := locate L start b
    peak (frames a) ≤ Shared.capacity n r ∧ retained a = b.counts.toList.length := by
  let s := keys (chosen h p xs).ids
  have hx : s.card ≤ xs.toFinset.card := by
    simpa only [Fintype.card_coe] using card_le_univ s
  have hn : xs.toFinset.card ≤ n := by simpa using card_le_univ xs.toFinset
  have hs : s.card ≤ r := chosen_rank t hr
  constructor
  · exact (Shared.projection_peak hx).trans (Shared.capacity_mono hn hs)
  · simp [retained,locate,reference,retainCounts,counts_size]

theorem layout_spec (L start : ℕ) (t : Represents h d p (route N d vs).1)
    (hr : bounded (host N) r d vs) :
    let f := snapshot h d vs p
    let z := layout d vs (guide L d vs start f)
    peak z.1 ≤ Shared.capacity n r ∧ z.2 = (flatten d vs f).length := by
  induction d generalizing vs p start with
  | zero => exact ⟨Nat.zero_le _,rfl⟩
  | succ d ih =>
    simp only [Represents,route] at t
    obtain ⟨hx,hy,hl,hu⟩ := split_bounds hr
    let a := h.read (p-1)
    let b := h.read p
    let j := start + (flatten d (left vs) (snapshot h d (left vs) a.1)).length
    let k := j + (flatten d (right vs) (snapshot h d (right vs) a.2)).length
    obtain ⟨pl,el⟩ := ih start t.2.1 hl
    obtain ⟨pu,eu⟩ := ih j t.2.2.1 hu
    obtain ⟨px,ex⟩ := frame_bound L k t.2.2.2.1 hx
    obtain ⟨py,ey⟩ := frame_bound L (k+(reference h b.1 (left vs)).counts.size) t.2.2.2.2 hy
    simp only [snapshot,guide,layout,flatten,List.length_append]
    exact ⟨max_le (max_le pl pu) (max_le px py),
      congrArg₂ Nat.add (congrArg₂ Nat.add (congrArg₂ Nat.add el eu) ex) ey⟩

theorem frame_price (E : Shared.Engine) (B q w α : ℕ) (h : Heap n) (p : ℕ)
    (xs ys : List (Fin n)) (mem : Array (CellWord n)) (a : Slice L xs) :
    steps (frames a) * Shared.checkedRate n ≤ (openSlice E B q w α h p xs ys mem a).2 := by
  dsimp only [openSlice,sliceCharge,Shared.checkedCharge,frames]
  omega

theorem layout_price (E : Shared.Engine) (B q w α : ℕ) (v : Image n) (mem : Array (CellWord n))
    (p : ℕ) (g : Guide L d vs) :
    steps (layout d vs g).1 * Shared.checkedRate n ≤ (openTape E B q w α v mem d vs p g).2 := by
  induction d generalizing vs p with
  | zero => simp [layout,BufferStack.steps,BufferStack.code]
  | succ d ih =>
    let a := v.mem.read (p-1)
    let b := v.mem.read p
    have hl := ih a.1 g.1
    have hu := ih a.2 g.2.1
    have hx := frame_price E B q w α v.mem b.1 (left vs) (right vs) mem g.2.2.1
    have hy := frame_price E B q w α v.mem b.2 (right vs) (left vs) mem g.2.2.2
    simp only [layout,BufferStack.steps_seq,add_mul,openTape]
    exact (Nat.add_le_add (Nat.add_le_add hl hu) (Nat.add_le_add hx hy)).trans
      (by rw [← add_assoc]; exact Nat.le_add_right _ _)

/-- The actual directory determines the stack size. The bound uses
the rank hypothesis. The cursor works even if the rank bound exceeds n. -/
theorem written_layout {o : Order (Fin n)} {v : Image n} (e : Ready o N v)
    (hr : bounded (host N) r (depth o) o.vertices) (α : ℕ) :
    let d := depth o
    let f := snapshot v.mem d o.vertices v.root
    let a := writeTape α (tapeWidth n d) d o.vertices f
    let z := layout d o.vertices a.2.1
    z.2 = a.1.size ∧ z.2 + peak z.1 ≤ d*n*r + Shared.capacity n r ∧
      BufferStack.run (Shared.pointer n) (peak z.1) (BufferStack.code z.1) 0 0 =
        some (0,steps z.1 * Shared.pointer n) := by
  let d := depth o
  let L := tapeWidth n d
  let f := snapshot v.mem d o.vertices v.root
  have hf := snapshot_fits o v e
  obtain ⟨ht,_,hg,_⟩ := writeTape_spec α _ hf
  obtain ⟨hp,hrw⟩ := layout_spec L 0 e.tree hr
  have hn := (layout_spec L 0 e.tree (host_bound N _ _)).1
  have hw : Shared.capacity n n < 2^Shared.pointer n :=
    Nat.le_pow_clog (by decide) (Shared.capacity n n + 1)
  have hs := (space e.tree hr).1
  rw [length_eq] at hs
  have he : measureCounts L d o.vertices f 0 = (flatten d o.vertices f).length :=
    (measureCounts_spec (L := L) f 0 (by rw [zero_add]; exact hf)).trans (zero_add _)
  dsimp only
  rw [hg]
  exact ⟨hrw.trans (he.symm.trans ht),Nat.add_le_add (hrw.trans_le hs) hp,
    BufferStack.run_eq (hn.trans_lt hw) _ 0 (by rw [zero_add])⟩

end DyadicRank.Cache.Slots.Deferred.Direct
