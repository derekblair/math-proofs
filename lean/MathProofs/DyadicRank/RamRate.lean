import MathProofs.DyadicRank.ProjectionReuse
import MathProofs.DyadicRank.WorkspaceInit

/-! Separate the rank dependence of the complete opening charge.
The three coefficients depend on widths and logarithms of the host
size. This concerns the returned ledger for a single screened prime. -/
noncomputable section
namespace DyadicRank.Cache.Slots.Deferred.Direct
open Arena Route Sparse Hier

theorem side_bound (n : ℕ) : side n ≤ 2*(n+1) :=
  (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.clog_mono_right 2 (Nat.le_succ n))).trans
    (Fermat.two_pow_clog_lt (Nat.succ_pos n)).le

theorem directory_bound_linear (n : ℕ) : directoryFee (Nat.clog 2 n) ≤ 4*(n+1) := by
  have h := side_bound n
  unfold side at h
  have e := directory_fee (Nat.clog 2 n)
  omega

/-- Divide out the host factor even from the auxiliary prime search.
At n = 0 the factor is one. -/
def setupUnit (n B : ℕ) :=
  let N := searchLimit (side n+18)
  168*(Nat.clog 2 (side n+19)+1) *
    (2*PrimeTable.width N*(Nat.clog 2 N+2)+(B+1)) + (B+1) + Rank48.setupCost B

theorem setup_le_units (n B : ℕ) :
    MomentGrid.setup (side n) B ≤ (n+1)*setupUnit n B := by
  let N := searchLimit (side n+18)
  let u := 168*(Nat.clog 2 (side n+19)+1)
  let v := 2*PrimeTable.width N*(Nat.clog 2 N+2)+(B+1)
  let w := (B+1)+Rank48.setupCost B
  have hn : N ≤ (n+1)*u := by
    have h := side_bound n
    have a : 8*(side n+19) ≤ (n+1)*168 := by omega
    dsimp only [u,N,searchLimit]
    rw [← mul_assoc (n+1)]
    exact Nat.mul_le_mul_right _ a
  calc
    MomentGrid.setup (side n) B = N*v+w := by
      dsimp only [MomentGrid.setup,PrimeTable.searchColumns,N,v,w]
      ring
    _ ≤ (n+1)*u*v+(n+1)*w :=
      Nat.add_le_add (Nat.mul_le_mul_right _ hn) (Nat.le_mul_of_pos_left _ (Nat.succ_pos n))
    _ = (n+1)*setupUnit n B := by
      dsimp only [setupUnit,N,u,v,w]
      ring

def liveFixed (n B w α : ℕ) :=
  let d := Nat.clog 2 n
  setupUnit n B + binaryFee n B w α + d*transfer α (height n) +
    4*(constantFee n B α (tapeWidth n d) + traffic w) + 2

def liveLinear (n B w α : ℕ) :=
  let d := Nat.clog 2 n
  d*(cellFee n B α (tapeWidth n d) + binaryFee n B w α)

def fixedUnit (n B w α : ℕ) :=
  liveFixed n B w α + transfer α B + (tapeWidth n (Nat.clog 2 n)+1)

def linearUnit (n B w α : ℕ) :=
  let d := Nat.clog 2 n
  liveLinear n B w α + (d+256)*transfer α B +
    d*answerRate B α (tapeWidth n d)

def productUnit (n B α : ℕ) :=
  Nat.clog 2 n * (4*(8*B+148000)*SevenWords.price B * MomentGrid.factor B (α+Shared.checkedRate n))

/-- The signed loop pays for the pass and probes at each prime.
Initialization is now outside this estimate. -/
theorem opening_rows (n b w α r : ℕ) :
    let B := MomentGrid.bits (side n) b
    opening n b w α r (Nat.clog 2 n) ≤ (n+1) *
      (liveFixed n B w α + r*liveLinear n B w α + growth r*productUnit n B α) := by
  let d := Nat.clog 2 n
  let B := MomentGrid.bits (side n) b
  let L := tapeWidth n d
  have hn := Nat.le_succ n
  have ht : treeLimit n B w α L r d n ≤
      (n+1)*binaryFee n B w α + d*(n+1)*(sourceFee n B α L r + targetFee n B w α r) +
        4*(n+1)*(constantFee n B α L + traffic w) :=
    Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right _ hn)
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left d hn)))
      (Nat.mul_le_mul_right _ (directory_bound_linear n))
  have h₂ : 2 ≤ (n+1)*2 := Nat.le_mul_of_pos_left _ (Nat.succ_pos n)
  refine (Nat.add_le_add (Nat.add_le_add (setup_le_units n B) ht) h₂).trans_eq ?_
  dsimp only [liveFixed,liveLinear,productUnit,sourceFee,targetFee,rowWork,L,d,B]
  ring

/-- The compact variant adds the initialization and answer copy. -/
theorem ramLimit_rows (n b w α r : ℕ) :
    let B := MomentGrid.bits (side n) b
    ramLimit n b w α r (Nat.clog 2 n) ≤ (n+1) *
      (fixedUnit n B w α + r*linearUnit n B w α + growth r*productUnit n B α) := by
  let d := Nat.clog 2 n
  let B := MomentGrid.bits (side n) b
  let L := tapeWidth n d
  have hn := Nat.le_succ n
  have hi : d*n*r+Shared.capacity n r ≤ d*(n+1)*r+((n+1)+256*(n+1)*r) :=
    Nat.add_le_add (Nat.mul_le_mul_right r (Nat.mul_le_mul_left d hn))
      (Nat.add_le_add (Nat.succ_pos n) (Nat.mul_le_mul_right r (Nat.mul_le_mul_left 256 hn)))
  have hc : answerFee B α L (d*n*r) ≤ d*(n+1)*r*answerRate B α L + (n+1)*(L+1) :=
    Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right r (Nat.mul_le_mul_left d hn)))
      (Nat.le_mul_of_pos_left _ (Nat.succ_pos n))
  have hbase := Nat.add_le_add (opening_rows n b w α r)
    (Nat.mul_le_mul_right (transfer α B) hi)
  refine (Nat.add_le_add hbase hc).trans_eq ?_
  dsimp only [fixedUnit,linearUnit,L,d,B]
  ring

def liveRate (n b w α r : ℕ) : ℝ :=
  let B := MomentGrid.bits (side n) b
  (n+1 : ℝ) * ((liveFixed n B w α : ℝ) + r*(liveLinear n B w α : ℝ) +
    (2*(r:ℝ))^(9/5:ℝ)*(productUnit n B α : ℝ))

theorem opening_exponent (n b w α r : ℕ) (hr : 0 < r) :
    (opening n b w α r (Nat.clog 2 n) : ℝ) ≤ liveRate n b w α r := by
  have h := (Nat.cast_le (α := ℝ)).mpr (opening_rows n b w α r)
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_one] at h
  dsimp only [liveRate]
  refine h.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (by positivity))
  exact mul_le_mul_of_nonneg_right (growth_le r hr) (Nat.cast_nonneg _)

def openingRate (n b w α r : ℕ) : ℝ :=
  let B := MomentGrid.bits (side n) b
  (n+1 : ℝ) * ((fixedUnit n B w α : ℝ) + r*(linearUnit n B w α : ℝ) +
    (2*(r:ℝ))^(9/5:ℝ)*(productUnit n B α : ℝ))

theorem ramLimit_exponent (n b w α r : ℕ) (hr : 0 < r) :
    (ramLimit n b w α r (Nat.clog 2 n) : ℝ) ≤ openingRate n b w α r := by
  have h := (Nat.cast_le (α := ℝ)).mpr (ramLimit_rows n b w α r)
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_one] at h
  dsimp only [openingRate]
  refine h.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (by positivity))
  exact mul_le_mul_of_nonneg_right (growth_le r hr) (Nat.cast_nonneg _)

theorem ramOpen_exponent {n : ℕ} {o : Order (Fin n)} {N : Input n} {v : Image n}
    (e : Ready o N v) {r b q : ℕ} [Fact q.Prime] (hb : q ≤ 2^b) (w α : ℕ)
    (hr : bounded (host N) r (depth o) o.vertices) (hp : 0 < r)
    (hg : q.Coprime (divisors (depth o) o.vertices (boards 0 o v))) :
    let d := depth o
    let B := MomentGrid.bits (side n) b
    let a := ramWidth n d α
    let u := writeTape a (tapeWidth n d) d o.vertices (snapshot v.mem d o.vertices v.root)
    ∃ t c, ramOpen B q w a v u.1 u.2.1 = some (t,c) ∧ Holds (edge (ZMod q) N) d o.vertices t ∧
      Fits r d t ∧ required u.1 u.2.1 < 2^a ∧ (c:ℝ) ≤ openingRate n b w a r := by
  let a := ramWidth n (depth o) α
  obtain ⟨t,c,he,hh,hf,hc⟩ := ramOpen_spec e hb w a hr hg
  refine ⟨t,c,he,hh,hf,ramWidth_fits e α,?_⟩
  have hd : depth o = Nat.clog 2 n := by rw [depth,length_eq]
  have ht : ramLimit n b w a r (depth o) = ramLimit n b w a r (Nat.clog 2 n) :=
    congrArg (ramLimit n b w a r) hd
  exact ((Nat.cast_le (α := ℝ)).mpr (hc.trans_eq ht)).trans (ramLimit_exponent n b w a r hp)

/-- This cost is paid once, even when no prime is requested. -/
theorem reservationFee_le (n α L : ℕ) :
    reservationFee α L (Nat.clog 2 n) ≤ (n+1)*(8*(L+1)+α+transfer α α) := by
  have h := Nat.mul_le_mul_right (2*(L+1)) (directory_bound_linear n)
  have ha := Nat.le_mul_of_pos_left α (Nat.succ_pos n)
  have ht := Nat.le_mul_of_pos_left (transfer α α) (Nat.succ_pos n)
  rw [Nat.succ_eq_add_one] at ha ht
  refine (Nat.add_le_add (Nat.add_le_add h ha) ht).trans_eq ?_
  ring

/-- The separate compact opening reads the reservation once per prime. -/
theorem reserved_exponent {n : ℕ} {o : Order (Fin n)} {N : Input n} {v : Image n}
    (e : Ready o N v) {r b q : ℕ} [Fact q.Prime] (hb : q ≤ 2^b) (w α : ℕ)
    (hr : bounded (host N) r (depth o) o.vertices) (hp : 0 < r)
    (hg : q.Coprime (divisors (depth o) o.vertices (boards 0 o v))) :
    let d := depth o
    let B := MomentGrid.bits (side n) b
    let a := ramWidth n d α
    let s := reserveTape a (tapeWidth n d) d o.vertices (snapshot v.mem d o.vertices v.root)
    let t := openSized B q w a v s.1.1 s.1.2.1 s.2.1.val 0
    Holds (edge (ZMod q) N) d o.vertices t.1 ∧ Fits r d t.1 ∧
      required s.1.1 s.1.2.1 ≤ s.2.1.val ∧ s.2.1.val < 2^a ∧
      ((t.2+transfer a a : ℕ) : ℝ) ≤ openingRate n b w a r + transfer a a := by
  intro d B a s
  obtain ⟨he,_,_,hl,hu⟩ := reserveTape_spec e hr α
  have ha : s.1 = writeTape a (tapeWidth n d) d o.vertices
      (snapshot v.mem d o.vertices v.root) := he
  obtain ⟨hh,hf,hc⟩ := openSized_spec e hb w a hr hg s.2.1.val 0 hl hu (Nat.zero_le _)
  have hd : d = Nat.clog 2 n := by unfold d; rw [depth,length_eq]
  have hrate := ramLimit_exponent n b w a r hp
  have hlimit := congrArg (ramLimit n b w a r) hd
  have hcost := ((Nat.cast_le (α := ℝ)).mpr (hc.trans_eq hlimit)).trans hrate
  rw [ha]
  refine ⟨hh,hf,hl,s.2.1.isLt,?_⟩
  rw [Nat.cast_add]
  exact add_le_add hcost le_rfl

/-- Apply the smaller coefficients to any previous workspace of the
reserved length. No dependence on the preceding prime is needed. -/
theorem liveOpen_exponent {n : ℕ} {o : Order (Fin n)} {N : Input n} {v : Image n}
    (e : Ready o N v) {r b q : ℕ} [Fact q.Prime] (hb : q ≤ 2^b) (w α : ℕ)
    (hr : bounded (host N) r (depth o) o.vertices) (hp : 0 < r)
    (hg : q.Coprime (divisors (depth o) o.vertices (boards 0 o v))) (a : Shared.Ram.Mem) :
    let d := depth o
    let B := MomentGrid.bits (side n) b
    let addr := ramWidth n d α
    let s := reserveTape addr (tapeWidth n d) d o.vertices (snapshot v.mem d o.vertices v.root)
    let z := liveOpen B q w addr v s.1.1 s.1.2.1 a
    a.size = s.2.1.val →
      Holds (edge (ZMod q) N) d o.vertices z.1.1 ∧ Fits r d z.1.1 ∧
      (z.1.2 : ℝ) ≤ liveRate n b w addr r := by
  intro d B addr s z ha
  obtain ⟨he,_,_,hl,_⟩ := reserveTape_spec e hr α
  let u := writeTape addr (tapeWidth n d) d o.vertices (snapshot v.mem d o.vertices v.root)
  have hs : s.1 = u := he
  have hz : z.1 = modelOpen B q w addr v u.1 u.2.1 := by
    dsimp only [z]
    rw [hs]
    exact (liveOpen_eq e B q w addr a (hl.trans_eq ha.symm)).1
  obtain ⟨hh,hf,hc⟩ := modelOpen_spec e hb w addr hr hg
  have hd : d = Nat.clog 2 n := by unfold d; rw [depth,length_eq]
  have ht := hc.trans_eq (congrArg (opening n b w addr r) hd)
  rw [hz]
  exact ⟨hh,hf,((Nat.cast_le (α := ℝ)).mpr ht).trans (opening_exponent n b w addr r hp)⟩

/-- Three old size reads and fills already cover the new single fill,
including the cursor. This estimate does not use the saved copies. -/
theorem fillFee_lt (B α z k : ℕ) (hk : 3 ≤ k) :
    fillFee B α z < k*(z*transfer α B+transfer α α) := by
  have ht : fillRate B α ≤ 3*transfer α B := by unfold fillRate transfer; omega
  have hr := Nat.mul_le_mul_left z ht
  rw [← mul_assoc z 3,mul_comm z 3,mul_assoc 3] at hr
  have hd : transfer α α + (α+1) < 3*transfer α α := by unfold transfer; omega
  refine lt_of_lt_of_le ?_ (Nat.mul_le_mul_right _ hk)
  rw [fillFee,mul_add 3]
  omega

theorem reuse_lt (n b w α r d k : ℕ) (hk : 3 ≤ k) :
    let B := MomentGrid.bits (side n) b
    fillFee B α (d*n*r+Shared.capacity n r) + k*opening n b w α r d <
      k*(ramLimit n b w α r d + transfer α α) := by
  intro B
  have h := fillFee_lt B α (d*n*r+Shared.capacity n r) k hk
  refine lt_of_lt_of_le (Nat.add_lt_add_right h (k*opening n b w α r d)) ?_
  rw [← mul_add]
  apply Nat.mul_le_mul_left
  dsimp only [ramLimit,B]
  omega

private theorem short_requests {n M : ℕ} (hn : 0 < n) (hm : 0 < M) (p : ℕ)
    (hk : Radix.requests (WordSieve.bound n M p) < 3) :
    n = 1 ∧ 2 ≤ Radix.requests (WordSieve.bound n M p) := by
  let R := WordSieve.bound n M p
  let k := Radix.requests R
  have hR : n ≤ R := by
    have h := Nat.pow_le_pow_right (Nat.mul_pos hn hm) (show 1 ≤ 2+p by omega)
    rw [pow_one] at h
    exact (Nat.le_mul_of_pos_right n hm).trans h
  have h : 2*R+1 ≤ 2^k := Nat.le_pow_clog (by decide) _
  have hu : 2*R+1 ≤ 2^2 := h.trans (Nat.pow_le_pow_right (by decide) (Nat.le_of_lt_succ hk))
  refine ⟨by omega,?_⟩
  by_contra! hs
  have hl : 2*R+1 ≤ 2^1 := h.trans (Nat.pow_le_pow_right (by decide) (Nat.le_of_lt_succ hs))
  omega

/-- At the actual reservation even the two-request case saves work.
Its host has just one vertex, so the workspace consists of a single
slot. The loose rank-based budget need not reflect that fact. -/
theorem signed_fill_lt {n : ℕ} {o : Order (Fin n)} {N : Input n} {v : Image n}
    (e : Ready o N v) {M : ℕ} (hn : 0 < n) (hm : 0 < M) (p B α : ℕ) :
    let d := depth o
    let L := tapeWidth n d
    let addr := ramWidth n d α
    let s := reserveTape addr L d o.vertices (snapshot v.mem d o.vertices v.root)
    let k := Radix.requests (WordSieve.bound n M p)
    fillFee B addr s.2.1.val <
      k*(s.2.1.val*transfer addr B + transfer addr addr + answerFee B addr L s.1.1.size) := by
  intro d L addr s k
  by_cases hk : 3 ≤ k
  · exact (fillFee_lt B addr s.2.1.val k hk).trans_le
      (Nat.mul_le_mul_left k (Nat.le_add_right _ _))
  obtain ⟨hn',hk'⟩ := short_requests hn hm p (lt_of_not_ge hk)
  have hd : d = 0 :=
    (Arena.depth_eq o).trans ((congrArg Route.height hn').trans (by simp [Route.height]))
  let f := snapshot v.mem d o.vertices v.root
  let u := writeTape addr L d o.vertices f
  have hzero : d*n*n = 0 := by rw [hd,zero_mul,zero_mul]
  have hr := host_bound N d o.vertices
  have ht : u.1.size ≤ 0 := (answer_length e hr addr).1.trans_eq hzero
  have hl : longest d o.vertices f ≤ 0 :=
    (longest_le f).trans ((space e.tree hr).1.trans_eq (by rw [length_eq]; exact hzero))
  have hs : s.2.1.val = u.1.size + (1+256*longest d o.vertices f) :=
    (reserveTape_spec e hr α).2.2.1
  have hz : s.2.1.val = 1 := by omega
  refine lt_of_lt_of_le ?_ (Nat.mul_le_mul_right _ hk')
  simp only [hz,fillFee,one_mul]
  unfold fillRate transfer answerFee
  omega

end DyadicRank.Cache.Slots.Deferred.Direct
