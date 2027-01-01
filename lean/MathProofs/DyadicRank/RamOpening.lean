import MathProofs.DyadicRank.ProjectionAnswers
import MathProofs.DyadicRank.ProjectionSurvey

/-! Pass the compact answer array to a signed query. The fee for counts, right
factors and leaves depends only on the dimensions and directory. No
reference projection is evaluated to obtain a cost. -/
noncomputable section
namespace DyadicRank.Cache.Slots.Deferred.Direct
open Arena Route Sparse Hier Finset
open BufferStack (steps controlCost)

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
    simp only [openTape,wordProbe_spec,sum_const,Nat.nsmul_eq_mul,pass,skipWork,layout,
      steps,BufferStack.code,List.length_nil,otherWork,binaryFee,zero_mul,zero_add]
  | succ d ih =>
    simp only [openTape,ih,slice_split E,pass,Work.join,layout,BufferStack.steps_seq,
      add_mul,otherWork]
    ring

/-- Charge at least enough address bits for the writable projection
array, without requiring the rank as part of the input. -/
def ramWidth (n d α : ℕ) := max α (addressWidth n d)

theorem ramWidth_le (o : Order (Fin n)) (α : ℕ) :
    ramWidth n (depth o) α ≤ max α (9+3*Nat.clog 2 n) := by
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
  rw [pow_add,mul_comm 3,pow_mul,Shared.capacity,mul_assoc 256]
  change _ ≤ 512*u^3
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

/-- Payload bits for the packed host, both forms of the counts, shared
descriptors, directory offsets and one prime's compact left factors.
The temporary projection array is accounted for separately in words. -/
def retainedBits (n m r d B : ℕ) :=
  (2*Arena.setup n m+3)*word n m + jointBits n r d + d*n*r*B

/-- The copy invariant allows slack above the plan's exact peak. -/
theorem answer_space_at {o : Order (Fin n)} {N : Input n} {v : Image n} (e : Ready o N v)
    {r b q : ℕ} [Fact q.Prime] (hb : q ≤ 2^b) (α : ℕ)
    (hr : bounded (host N) r (depth o) o.vertices) :
    let d := depth o
    let addr := ramWidth n d α
    let B := MomentGrid.bits (side n) b
    let L := tapeWidth n d
    let f := snapshot v.mem d o.vertices v.root
    let u := writeTape addr L d o.vertices f
    ∀ size, required u.1 u.2.1 ≤ size → size ≤ d*n*r+Shared.capacity n r → size < 2^addr →
    let a : Shared.Ram.Mem := Array.replicate size 0
    let z := (pass (engines n B q addr) B q addr u.1 d o.vertices u.2.1).run a
    let out := (packAnswers B addr L u.1.size z.1).1
    z.1.size = size ∧ out.size = u.1.size ∧ out.size ≤ d*n*r ∧
      z.1.size+out.size ≤ 2*(d*n*r)+Shared.capacity n r ∧
      z.1.size < 2^addr ∧ out.size < 2^addr ∧
      sizeBits (Arena.save (word n (Arena.entries N)) v) +
        (payloadTotal d o.vertices f + u.1.size*bits (limit (Fin n)) + directoryFee d*(2*L)) +
        out.size*B ≤ retainedBits n (Arena.entries N) r d B := by
  intro d addr B L f u size hlo hhi hw a z out
  have ha : a.size = size := by simp [a]
  have hfit := hlo.trans_eq ha.symm
  have hz : z.1.size = size := ((directory_pass e B q addr).2 a hfit).1.size.trans ha
  have he : out.size = u.1.size := (directory_answers e hb addr a hfit).2.1
  have hl : out.size ≤ d*n*r := he.trans_le (answer_length e hr addr).1
  have hm : out.size ≤ size := he.trans_le ((Nat.le_add_right _ _).trans hlo)
  have hs := hz.trans_le hhi
  refine ⟨hz,he,hl,?_,hz.trans_lt hw,hm.trans_lt hw,?_⟩
  · exact (Nat.add_le_add hs hl).trans_eq (by ring)
  · exact Nat.add_le_add (Nat.add_le_add (packed_size e) (jointBits_le o v e hr addr))
      (Nat.mul_le_mul_right B hl)

theorem answer_space {o : Order (Fin n)} {N : Input n} {v : Image n} (e : Ready o N v)
    {r b q : ℕ} [Fact q.Prime] (hb : q ≤ 2^b) (α : ℕ)
    (hr : bounded (host N) r (depth o) o.vertices) :
    let d := depth o
    let addr := ramWidth n d α
    let B := MomentGrid.bits (side n) b
    let L := tapeWidth n d
    let f := snapshot v.mem d o.vertices v.root
    let u := writeTape addr L d o.vertices f
    let a : Shared.Ram.Mem := Array.replicate (required u.1 u.2.1) 0
    let z := (pass (engines n B q addr) B q addr u.1 d o.vertices u.2.1).run a
    let out := (packAnswers B addr L u.1.size z.1).1
    z.1.size = required u.1 u.2.1 ∧ out.size = u.1.size ∧ out.size ≤ d*n*r ∧
      z.1.size+out.size ≤ 2*(d*n*r)+Shared.capacity n r ∧
      z.1.size < 2^addr ∧ out.size < 2^addr ∧
      sizeBits (Arena.save (word n (Arena.entries N)) v) +
        (payloadTotal d o.vertices f + u.1.size*bits (limit (Fin n)) + directoryFee d*(2*L)) +
        out.size*B ≤ retainedBits n (Arena.entries N) r d B :=
  answer_space_at e hb α hr _ le_rfl (directory_bound e hr (ramWidth n (depth o) α)).1
    (ramWidth_fits e α)

def ramLimit (n b w α r d : ℕ) :=
  let B := MomentGrid.bits (side n) b
  opening n b w α r d + (d*n*r+Shared.capacity n r)*transfer α B +
    answerFee B α (tapeWidth n d) (d*n*r)

/-- The data pass accepts any sufficient reservation. The control
charge is zero when sizing has been paid before the prime loop. -/
def openSized (B q w α : ℕ) (v : Image n) (mem : Array (CellWord n))
    (g : Guide L d vs) (size charge : ℕ) : Store (Fin n) (ZMod q) d × ℕ :=
  let a := Array.replicate size 0
  let u := (pass (engines n B q α) B q α mem d vs g).run a
  let out := packAnswers B α L mem.size u.1
  let t := storedTree q v (answerWord out.1) d vs v.root g
  let fee := MomentGrid.setup (side n) B + (u.2+charge+otherWork B w α d vs g)
  (t,fee+size*transfer α B+out.2)

/-- The original exact survey remains available when allocating the
smallest array for this plan is preferable. -/
def ramOpen (B q w α : ℕ) (v : Image n) (mem : Array (CellWord n))
    (g : Guide L d vs) : Option (Store (Fin n) (ZMod q) d × ℕ) :=
  match surveyDirectory g with
  | none => none
  | some c => some (openSized B q w α v mem g (mem.size+c.1) c.2)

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
theorem openSized_spec {o : Order (Fin n)} {N : Input n} {v : Image n} (e : Ready o N v)
    {r b q : ℕ} [Fact q.Prime] (hb : q ≤ 2^b) (w α : ℕ)
    (hr : bounded (host N) r (depth o) o.vertices)
    (hg : q.Coprime (divisors (depth o) o.vertices (boards 0 o v))) :
    let d := depth o
    let B := MomentGrid.bits (side n) b
    let u := writeTape α (tapeWidth n d) d o.vertices (snapshot v.mem d o.vertices v.root)
    ∀ size charge, required u.1 u.2.1 ≤ size → size ≤ d*n*r+Shared.capacity n r →
      charge ≤ controlCost (Shared.pointer n) (layout d o.vertices u.2.1).1 →
      let z := openSized B q w α v u.1 u.2.1 size charge
      Holds (edge (ZMod q) N) d o.vertices z.1 ∧ Fits r d z.1 ∧ z.2 ≤ ramLimit n b w α r d := by
  intro d B u size charge hlo hhi hcst z
  let E := engines n B q α
  let a : Shared.Ram.Mem := Array.replicate size 0
  let p := pass E B q α u.1 d o.vertices u.2.1
  have ha : required u.1 u.2.1 ≤ a.size := by simpa [a] using hlo
  let out := packAnswers B α (tapeWidth n d) u.1.size (p.run a).1
  obtain ⟨_,_,hc,hcost,hcopy⟩ := directory_answers e hb α a ha
  have he := storedTree_eq E B q w α v u.1 v.root u.2.1 (answerWord out.1) hc
  have hfee := (Nat.add_le_add_right (Nat.add_le_add_left hcst (p.run a).2)
    (otherWork B w α d o.vertices u.2.1)).trans (pass_total E B q w α v u.1 u.2.1 a hcost)
  obtain ⟨hh,hf,ht⟩ := openWritten_spec e hb w α hr hg
  refine ⟨?_,?_,?_⟩
  · change Holds (edge (ZMod q) N) d o.vertices
      (storedTree q v (answerWord out.1) d o.vertices v.root u.2.1)
    rw [he]
    exact hh
  · change Fits r d
      (storedTree q v (answerWord out.1) d o.vertices v.root u.2.1)
    rw [he]
    exact hf
  have hp : out.2 ≤ answerFee B α (tapeWidth n d) (d*n*r) :=
    hcopy.trans_le (Nat.add_le_add_right
      (Nat.mul_le_mul_right _ (answer_length e hr α).1) _)
  refine Nat.add_le_add (Nat.add_le_add ?_ (Nat.mul_le_mul_right _ hhi)) hp
  exact (Nat.add_le_add_left hfee _).trans ((add_assoc _ _ _).symm.trans_le ht)

theorem ramOpen_spec {o : Order (Fin n)} {N : Input n} {v : Image n} (e : Ready o N v)
    {r b q : ℕ} [Fact q.Prime] (hb : q ≤ 2^b) (w α : ℕ)
    (hr : bounded (host N) r (depth o) o.vertices)
    (hg : q.Coprime (divisors (depth o) o.vertices (boards 0 o v))) :
    let d := depth o
    let B := MomentGrid.bits (side n) b
    let u := writeTape α (tapeWidth n d) d o.vertices (snapshot v.mem d o.vertices v.root)
    ∃ t c, ramOpen B q w α v u.1 u.2.1 = some (t,c) ∧ Holds (edge (ZMod q) N) d o.vertices t ∧
      Fits r d t ∧ c ≤ ramLimit n b w α r d := by
  intro d B u
  let c := controlCost (Shared.pointer n) (layout d o.vertices u.2.1).1
  let z := openSized B q w α v u.1 u.2.1 (required u.1 u.2.1) c
  have h := openSized_spec e hb w α hr hg (required u.1 u.2.1) c le_rfl
    (directory_bound e hr α).1 le_rfl
  refine ⟨z.1,z.2,?_,h⟩
  simp only [ramOpen,surveyDirectory_spec,z,c,required]

end DyadicRank.Cache.Slots.Deferred.Direct
