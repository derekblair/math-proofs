import MathProofs.DyadicRank.ProjectionWrite

/-! One pass over the written directory. Every left factor is readable
from the final array at the offset of the corresponding count rectangle.
The tape size gives the scratch base without a rank parameter. -/
noncomputable section
namespace DyadicRank.Cache.Slots.Deferred.Direct
open Arena Route Sparse Finset
open BufferStack (steps)

variable {n L d p r : ℕ} {vs : List (Fin n)} {N : Input n} {h : Heap n}

def pass (E : Shared.Engine × Shared.Ram.Driver) (B q α : ℕ) (mem : Array (CellWord n)) :
    (d : ℕ) → (vs : List (Fin n)) → Guide L d vs → Work
  | 0, _, _ => skipWork
  | d+1, vs, g =>
    let l := pass E B q α mem d (left vs) g.1
    let u := pass E B q α mem d (right vs) g.2.1
    let x := oneWrite E B q α mem g.2.2.1
    let y := oneWrite E B q α mem g.2.2.2
    ((l.join u).join x).join y

set_option maxHeartbeats 800000 in
theorem pass_spec (B q α L start cap : ℕ) (mem : Array (CellWord n))
    (t : Represents h d p (route N d vs).1) (hr : bounded (host N) r d vs)
    (hs : start+(flatten d vs (snapshot h d vs p)).length ≤ mem.size)
    (hl : start+(flatten d vs (snapshot h d vs p)).length < 2^L)
    (hp : BufferStack.peak (layout d vs (guide L d vs start (snapshot h d vs p))).1 ≤ cap) :
    let f := snapshot h d vs p
    Runs (pass (engines n B q α) B q α mem d vs (guide L d vs start f))
      start (start+(flatten d vs f).length) (mem.size+cap) (Shared.Ram.IsResidue (side n) B q) := by
  induction d generalizing vs p start with
  | zero =>
    refine ⟨le_rfl,fun a _ => ⟨Shared.Ram.Change.refl _ _ a,?_,fun _ _ => trivial,rfl⟩⟩
    intro k hl hh
    exact (not_lt.mpr hl hh).elim
  | succ d ih =>
    simp only [Represents,route] at t
    obtain ⟨hx,hy,ha,hb⟩ := split_bounds hr
    let a := h.read (p-1)
    let b := h.read p
    let j := start+(flatten d (left vs) (snapshot h d (left vs) a.1)).length
    let k := j+(flatten d (right vs) (snapshot h d (right vs) a.2)).length
    let m := k+(reference h b.1 (left vs)).counts.toList.length
    simp only [snapshot,flatten,List.length_append,← Nat.add_assoc] at hs hl
    simp only [snapshot,guide,layout,BufferStack.peak,max_le_iff] at hp
    obtain ⟨⟨pl,pu⟩,px,py⟩ := hp
    have hj : j ≤ k := Nat.le_add_right _ _
    have hk : k ≤ m := Nat.le_add_right _ _
    have hm : m ≤ m+(reference h b.2 (right vs)).counts.toList.length := Nat.le_add_right _ _
    have ku := hk.trans hm
    have ju := hj.trans ku
    have l := ih start t.2.1 ha (ju.trans hs) (ju.trans_lt hl) pl
    have u := ih j t.2.2.1 hb (ku.trans hs) (ku.trans_lt hl) pu
    have x := reference_write B q α L k cap mem t.2.2.2.1 hx (hm.trans hs) (ku.trans_lt hl) px
    have y := reference_write B q α L m cap mem t.2.2.2.2 hy hs (hm.trans_lt hl) py
    simp only [snapshot,guide,pass,flatten,List.length_append,← Nat.add_assoc]
    exact ((l.join u).join x).join y

theorem write_charge (E : Shared.Engine × Shared.Ram.Driver) (B q w α : ℕ) (h : Heap n)
    (p : ℕ) (xs ys : List (Fin n)) (mem : Array (CellWord n)) (a : Slice L xs) :
    (oneWrite E B q α mem a).price () + steps (frames a)*Shared.checkedRate n ≤
      (openSlice E.1 B q w α h p xs ys mem a).2 := by
  dsimp only [oneWrite,openSlice,sliceCharge,Shared.checkedCharge,frames]
  omega

theorem pass_charge (E : Shared.Engine × Shared.Ram.Driver) (B q w α : ℕ) (v : Image n)
    (mem : Array (CellWord n)) (p : ℕ) (g : Guide L d vs) :
    (pass E B q α mem d vs g).price () + steps (layout d vs g).1*Shared.checkedRate n ≤
      (openTape E.1 B q w α v mem d vs p g).2 := by
  induction d generalizing vs p with
  | zero => simp [pass,skipWork,layout,steps,BufferStack.code]
  | succ d ih =>
    let a := v.mem.read (p-1)
    let b := v.mem.read p
    have hl := ih a.1 g.1
    have hu := ih a.2 g.2.1
    have hx := write_charge E B q w α v.mem b.1 (left vs) (right vs) mem g.2.2.1
    have hy := write_charge E B q w α v.mem b.2 (right vs) (left vs) mem g.2.2.2
    simp only [pass,Work.join,layout,BufferStack.steps_seq,add_mul,openTape]
    dsimp only [a,b] at hl hu hx hy
    omega

/-- The required length depends only on the written directory. -/
def required (mem : Array (CellWord n)) (g : Guide L d vs) :=
  mem.size + BufferStack.peak (layout d vs g).1

def addressWidth (n d : ℕ) := Nat.clog 2 (d*n*n + Shared.capacity n n + 1)

theorem directory_bound {o : Order (Fin n)} {v : Image n} (e : Ready o N v)
    (hr : bounded (host N) r (depth o) o.vertices) (α : ℕ) :
    let d := depth o
    let u := writeTape α (tapeWidth n d) d o.vertices (snapshot v.mem d o.vertices v.root)
    required u.1 u.2.1 ≤ d*n*r + Shared.capacity n r ∧
      required u.1 u.2.1 < 2^addressWidth n d := by
  obtain ⟨er,hr',_⟩ := written_layout e hr α
  obtain ⟨en,hn,_⟩ := written_layout e (host_bound N _ _) α
  rw [er] at hr'
  rw [en] at hn
  have hw : depth o*n*n + Shared.capacity n n < 2^addressWidth n (depth o) :=
    Nat.le_pow_clog (by decide : 1 < 2) (depth o*n*n + Shared.capacity n n + 1)
  exact ⟨hr',hn.trans_lt hw⟩

theorem directory_pass {o : Order (Fin n)} {v : Image n} (e : Ready o N v) (B q α : ℕ) :
    let d := depth o
    let u := writeTape α (tapeWidth n d) d o.vertices (snapshot v.mem d o.vertices v.root)
    Runs (pass (engines n B q α) B q α u.1 d o.vertices u.2.1)
      0 u.1.size (required u.1 u.2.1) (Shared.Ram.IsResidue (side n) B q) := by
  let d := depth o
  let L := tapeWidth n d
  let f := snapshot v.mem d o.vertices v.root
  let u := writeTape α L d o.vertices f
  have hf := snapshot_fits o v e
  obtain ⟨ht,_,hg,_⟩ := writeTape_spec α _ hf
  have he : 0+(flatten d o.vertices f).length = u.1.size :=
    (measureCounts_spec (L := L) f 0 (by rw [zero_add]; exact hf)).symm.trans ht
  have hrun := pass_spec B q α L 0 _ u.1 e.tree (host_bound N _ _) he.le
    (by rw [zero_add]; exact hf) le_rfl
  dsimp only at hrun ⊢
  rw [he] at hrun
  rw [hg]
  exact hrun

/-- The predicate is a conjunction over every directed slice. The
price sums the inverse and grid charges, excluding count preparation
and right factors, which the opening charges separately. -/
theorem written_pass {o : Order (Fin n)} {v : Image n} (e : Ready o N v)
    (hr : bounded (host N) r (depth o) o.vertices) (B q w α : ℕ) (a : Shared.Ram.Mem)
    (ha : depth o*n*r + Shared.capacity n r ≤ a.size) :
    let d := depth o
    let f := snapshot v.mem d o.vertices v.root
    let u := writeTape α (tapeWidth n d) d o.vertices f
    let p := pass (engines n B q α) B q α u.1 d o.vertices u.2.1
    let b := p.run a
    b.1.size = a.size ∧ p.check (rawWord b.1) ∧ b.2 = p.price () ∧
      b.2 + steps (layout d o.vertices u.2.1).1*Shared.checkedRate n ≤
        (openTape (opener n B q α) B q w α v u.1 d o.vertices v.root u.2.1).2 := by
  let d := depth o
  let u := writeTape α (tapeWidth n d) d o.vertices (snapshot v.mem d o.vertices v.root)
  have hs := (directory_bound e hr α).1.trans ha
  obtain ⟨eb,_,rb,cb⟩ := (directory_pass e B q α).2 a hs
  have hp := pass_charge (engines n B q α) B q w α v u.1 v.root u.2.1
  exact ⟨eb.size,rb _ (fun _ _ _ => rfl),cb,
    (congrArg (· + steps (layout d o.vertices u.2.1).1*Shared.checkedRate n) cb).trans_le hp⟩

theorem control_directory {o : Order (Fin n)} {v : Image n}
    (e : Ready o N v) (α : ℕ) :
    let d := depth o
    let u := writeTape α (tapeWidth n d) d o.vertices (snapshot v.mem d o.vertices v.root)
    let p := (layout d o.vertices u.2.1).1
    BufferStack.control (Shared.pointer n) (BufferStack.peak p) p =
      some (0,BufferStack.controlCost (Shared.pointer n) p) ∧
      ∀ m ∈ BufferStack.code p, BufferStack.payload m < 2^Shared.pointer n := by
  let d := depth o
  let f := snapshot v.mem d o.vertices v.root
  let u := writeTape α (tapeWidth n d) d o.vertices f
  let p := (layout d o.vertices u.2.1).1
  have hp : BufferStack.peak p ≤ Shared.capacity n n := by
    have he := (writeTape_spec α f (snapshot_fits o v e)).2.2.1
    dsimp only [p,u]
    rw [he]
    exact (layout_spec (tapeWidth n d) 0 e.tree (host_bound N _ _)).1
  have hw : Shared.capacity n n < 2^Shared.pointer n :=
    Nat.le_pow_clog (by decide) (Shared.capacity n n + 1)
  exact ⟨BufferStack.control_spec (hp.trans_lt hw) p le_rfl,fun m h =>
    (BufferStack.payload_le p m h).trans_lt (hp.trans_lt hw)⟩

/-- At a screened prime the exact stack checks and the returned
product charge together fit the direct opening, including setup. -/
theorem checked_pass {o : Order (Fin n)} {v : Image n} (e : Ready o N v)
    (hr : bounded (host N) r (depth o) o.vertices)
    {b q : ℕ} [Fact q.Prime] (hb : q ≤ 2^b) (w α : ℕ)
    (hg : q.Coprime (divisors (depth o) o.vertices (boards 0 o v)))
    (a : Shared.Ram.Mem) (ha : depth o*n*r + Shared.capacity n r ≤ a.size) :
    let d := depth o
    let B := MomentGrid.bits (side n) b
    let f := snapshot v.mem d o.vertices v.root
    let u := writeTape α (tapeWidth n d) d o.vertices f
    let p := pass (engines n B q α) B q α u.1 d o.vertices u.2.1
    let z := (layout d o.vertices u.2.1).1
    let c := BufferStack.controlCost (Shared.pointer n) z
    p.check (rawWord (p.run a).1) ∧
      BufferStack.control (Shared.pointer n) (BufferStack.peak z) z = some (0,c) ∧
      MomentGrid.setup (side n) B + ((p.run a).2+c) ≤ opening n b w α r d := by
  let d := depth o
  let L := tapeWidth n d
  let B := MomentGrid.bits (side n) b
  let f := snapshot v.mem d o.vertices v.root
  let u := writeTape α L d o.vertices f
  let z := (layout d o.vertices u.2.1).1
  obtain ⟨_,hc,_,ht⟩ := written_pass e hr B q w α a ha
  have hu := (openWritten_spec e hb w α hr hg).2.2
  have hcost : BufferStack.controlCost (Shared.pointer n) z ≤ steps z*Shared.checkedRate n+2 :=
    BufferStack.control_le _ z (layout_visits u.2.1)
  refine ⟨hc,(control_directory e α).1,?_⟩
  refine le_trans ?_ hu
  rw [add_assoc _ _ 2]
  apply Nat.add_le_add_left
  exact (Nat.add_le_add_left hcost _).trans
    ((add_assoc _ _ _).symm.trans_le (Nat.add_le_add_right ht _))

end DyadicRank.Cache.Slots.Deferred.Direct
