import MathProofs.DyadicRank.ProjectionRead

/-! Pass the final array to a signed query. The fee for counts, right
factors and leaves depends only on the dimensions and directory. No
reference projection is evaluated to obtain a cost. -/
noncomputable section
namespace DyadicRank.Cache.Slots.Deferred.Direct
open Arena Route Sparse Hier Finset
open BufferStack (steps peak control controlCost)

variable {n L d : ℕ} {xs vs : List (Fin n)}

def otherSlice (B w α : ℕ) (ys : List (Fin n)) (a : Slice L xs) :=
  let s := (keys a.z.ids).card
  2*transfer α L + xs.toFinset.card*s*cellFee n B α L +
    s*transfer α (height n) + s*(ys.toFinset.card*binaryFee n B w α)

def otherWork (B w α : ℕ) : (d : ℕ) → (vs : List (Fin n)) → Guide L d vs → ℕ
  | 0, vs, _ => vs.toFinset.card*(vs.toFinset.card*binaryFee n B w α)
  | d+1, vs, g =>
    otherWork B w α d (left vs) g.1 + otherWork B w α d (right vs) g.2.1 +
      otherSlice B w α (right vs) g.2.2.1 + otherSlice B w α (left vs) g.2.2.2 + 2*traffic w

theorem slice_split (E : Shared.Engine × Shared.Ram.Driver) (B q w α : ℕ) (h : Heap n)
    (p : ℕ) (ys : List (Fin n)) (mem : Array (CellWord n)) (a : Slice L xs) :
    (openSlice E.1 B q w α h p xs ys mem a).2 =
      (oneWrite E B q α mem a).price () + steps (frames a)*Shared.checkedRate n +
        otherSlice B w α ys a := by
  dsimp only [oneWrite,openSlice,sliceCharge,Shared.checkedCharge,frames,otherSlice]
  omega

theorem tape_split (E : Shared.Engine × Shared.Ram.Driver) (B q w α : ℕ) (v : Image n)
    (mem : Array (CellWord n)) (p : ℕ) (g : Guide L d vs) :
    (openTape E.1 B q w α v mem d vs p g).2 =
      (pass E B q α mem d vs g).price () + steps (layout d vs g).1*Shared.checkedRate n +
        otherWork B w α d vs g := by
  induction d generalizing vs p with
  | zero =>
    simp [openTape,wordProbe_spec,pass,skipWork,layout,steps,BufferStack.code,
      otherWork,binaryFee]
  | succ d ih =>
    simp only [openTape,ih,slice_split E,pass,Work.join,layout,BufferStack.steps_seq,
      add_mul,otherWork]
    ring

/-- Charge at least enough address bits for the writable projection
array, without requiring the rank as part of the input. -/
def ramWidth (n d α : ℕ) := max α (addressWidth n d)

theorem ramWidth_le (o : Order (Fin n)) (α : ℕ) :
    ramWidth n (depth o) α ≤ max α (10+3*Nat.clog 2 n) := by
  unfold ramWidth
  apply max_le_max le_rfl
  rw [depth,length_eq,addressWidth]
  apply Nat.clog_le_of_le_pow
  let u : ℕ := 2^Nat.clog 2 n
  have hn : n ≤ u := Nat.le_pow_clog (by decide) _
  have hd : Nat.clog 2 n ≤ u :=
    (Nat.clog_le_of_le_pow (show n ≤ 2^n from (Nat.lt_two_pow_self).le)).trans hn
  have hu : 1 ≤ u := by change 0 < 2^Nat.clog 2 n; positivity
  have h₁ : 1 ≤ u*u := (one_mul (1:ℕ)).symm.trans_le (Nat.mul_le_mul hu hu)
  have h₂ : u*u ≤ u*u*u := Nat.le_mul_of_pos_right _ hu
  have h₃ : Nat.clog 2 n*n*n ≤ u*u*u := Nat.mul_le_mul (Nat.mul_le_mul hd hn) hn
  have h₄ : n*n ≤ u*u := Nat.mul_le_mul hn hn
  rw [pow_add,mul_comm 3,pow_mul,Shared.capacity,mul_assoc 522]
  change _ ≤ 1024*u^3
  rw [pow_succ u 2,sq]
  omega

theorem ramWidth_fits {o : Order (Fin n)} {N : Input n} {v : Image n}
    (e : Ready o N v) (α : ℕ) :
    let d := depth o
    let w := ramWidth n d α
    let u := writeTape w (tapeWidth n d) d o.vertices (snapshot v.mem d o.vertices v.root)
    required u.1 u.2.1 < 2^w := by
  let w := ramWidth n (depth o) α
  exact (directory_bound e (host_bound N _ _) w).2.trans_le
    (Nat.pow_le_pow_right (by decide) (le_max_right α _))

def ramLimit (n b w α r d : ℕ) :=
  opening n b w α r d + (d*n*r+Shared.capacity n r)*transfer α (MomentGrid.bits (side n) b)

/-- The directory gives the exact capacity before initialization.
On a rejected program there is no store to pass to the query. -/
def ramOpen (B q w α : ℕ) (v : Image n) (mem : Array (CellWord n))
    (g : Guide L d vs) : Option (Store (Fin n) (ZMod q) d × ℕ) :=
  let plan := (layout d vs g).1
  let cap := peak plan
  match control (Shared.pointer n) cap plan with
  | none => none
  | some c =>
    let size := mem.size+cap
    let a := Array.replicate size 0
    let u := (pass (engines n B q α) B q α mem d vs g).run a
    let t := storedTree q v u.1 d vs v.root g
    let fee := MomentGrid.setup (side n) B + (u.2+c.2+otherWork B w α d vs g)
    some (t,fee+size*transfer α B)

theorem control_directory {o : Order (Fin n)} {N : Input n} {v : Image n}
    (e : Ready o N v) (α : ℕ) :
    let d := depth o
    let u := writeTape α (tapeWidth n d) d o.vertices (snapshot v.mem d o.vertices v.root)
    let p := (layout d o.vertices u.2.1).1
    control (Shared.pointer n) (peak p) p = some (0,controlCost (Shared.pointer n) p) ∧
      ∀ m ∈ BufferStack.code p, BufferStack.payload m < 2^Shared.pointer n := by
  let d := depth o
  let f := snapshot v.mem d o.vertices v.root
  let u := writeTape α (tapeWidth n d) d o.vertices f
  let p := (layout d o.vertices u.2.1).1
  have hp : peak p ≤ Shared.capacity n n := by
    have he := (writeTape_spec α f (snapshot_fits o v e)).2.2.1
    dsimp only [p,u]
    rw [he]
    exact (layout_spec (tapeWidth n d) 0 e.tree (host_bound N _ _)).1
  have hw : Shared.capacity n n < 2^Shared.pointer n :=
    Nat.le_pow_clog (by decide) (Shared.capacity n n + 1)
  exact ⟨BufferStack.control_spec (hp.trans_lt hw) p le_rfl,fun m h =>
    (BufferStack.payload_le p m h).trans_lt (hp.trans_lt hw)⟩

theorem pass_total (E : Shared.Engine × Shared.Ram.Driver) (B q w α : ℕ)
    (v : Image n) (mem : Array (CellWord n)) (g : Guide L d vs) (a : Shared.Ram.Mem)
    (hr : ((pass E B q α mem d vs g).run a).2 = (pass E B q α mem d vs g).price ()) :
    let p := (layout d vs g).1
    ((pass E B q α mem d vs g).run a).2 + controlCost (Shared.pointer n) p +
      otherWork B w α d vs g ≤ (openTape E.1 B q w α v mem d vs v.root g).2 + 2 := by
  dsimp only
  rw [hr,tape_split E]
  have h : controlCost (Shared.pointer n) (layout d vs g).1 ≤
      steps (layout d vs g).1*Shared.checkedRate n+2 :=
    BufferStack.control_le _ _ (layout_visits g)
  omega

set_option maxHeartbeats 1600000 in
theorem ramOpen_spec {o : Order (Fin n)} {N : Input n} {v : Image n} (e : Ready o N v)
    {r b q : ℕ} [Fact q.Prime] (hb : q ≤ 2^b) (w α : ℕ)
    (hr : bounded (host N) r (depth o) o.vertices)
    (hg : q.Coprime (divisors (depth o) o.vertices (boards 0 o v))) :
    let d := depth o
    let B := MomentGrid.bits (side n) b
    let u := writeTape α (tapeWidth n d) d o.vertices (snapshot v.mem d o.vertices v.root)
    ∃ t c, ramOpen B q w α v u.1 u.2.1 = some (t,c) ∧ Holds (edge (ZMod q) N) d o.vertices t ∧
      Fits r d t ∧ c ≤ ramLimit n b w α r d := by
  let d := depth o
  let B := MomentGrid.bits (side n) b
  let u := writeTape α (tapeWidth n d) d o.vertices (snapshot v.mem d o.vertices v.root)
  let E := engines n B q α
  let a : Shared.Ram.Mem := Array.replicate (required u.1 u.2.1) 0
  let p := pass E B q α u.1 d o.vertices u.2.1
  have ha : required u.1 u.2.1 ≤ a.size := by simp [a]
  obtain ⟨_,hc,hcost⟩ := (directory_pass e B q α).2 a ha
  have he := storedTree_eq E B q w α v u.1 v.root u.2.1 (p.run a).1
    (hc _ (Shared.Ram.Change.refl _ _ _))
  have hfee := pass_total E B q w α v u.1 u.2.1 a hcost
  obtain ⟨hh,hf,ht⟩ := openWritten_spec e hb w α hr hg
  have hctrl := (control_directory e α).1
  dsimp only [ramOpen]
  rw [hctrl]
  refine ⟨_,_,rfl,?_,?_,?_⟩
  · change Holds (edge (ZMod q) N) d o.vertices (storedTree q v (p.run a).1 d o.vertices v.root u.2.1)
    rw [he]
    exact hh
  · change Fits r d (storedTree q v (p.run a).1 d o.vertices v.root u.2.1)
    rw [he]
    exact hf
  refine Nat.add_le_add ?_ (Nat.mul_le_mul_right _ (directory_bound e hr α).1)
  exact (Nat.add_le_add_left hfee _).trans ((add_assoc _ _ _).symm.trans_le ht)

end DyadicRank.Cache.Slots.Deferred.Direct
