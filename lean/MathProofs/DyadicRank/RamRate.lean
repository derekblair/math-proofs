import MathProofs.DyadicRank.ProjectionReserve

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

def fixedUnit (n B w α : ℕ) :=
  let d := Nat.clog 2 n
  setupUnit n B + binaryFee n B w α + d*transfer α (height n) +
    4*(constantFee n B α (tapeWidth n d) + traffic w) + 2 + transfer α B + (tapeWidth n d+1)

def linearUnit (n B w α : ℕ) :=
  let d := Nat.clog 2 n
  d*(cellFee n B α (tapeWidth n d) + binaryFee n B w α) + (d+256)*transfer α B +
    d*answerRate B α (tapeWidth n d)

def productUnit (n B α : ℕ) :=
  Nat.clog 2 n * (4*(8*B+148000)*SevenWords.price B * MomentGrid.factor B (α+Shared.checkedRate n))

/-- Count reduction, right-factor probes, array initialization and
answer copying are linear in r. Only products use the rank-48 factor. -/
theorem ramLimit_rows (n b w α r : ℕ) :
    let B := MomentGrid.bits (side n) b
    ramLimit n b w α r (Nat.clog 2 n) ≤ (n+1) *
      (fixedUnit n B w α + r*linearUnit n B w α + growth r*productUnit n B α) := by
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
  have hi : d*n*r+Shared.capacity n r ≤ d*(n+1)*r+((n+1)+256*(n+1)*r) :=
    Nat.add_le_add (Nat.mul_le_mul_right r (Nat.mul_le_mul_left d hn))
      (Nat.add_le_add (Nat.succ_pos n) (Nat.mul_le_mul_right r (Nat.mul_le_mul_left 256 hn)))
  have h₂ : 2 ≤ (n+1)*2 := Nat.le_mul_of_pos_left _ (Nat.succ_pos n)
  have hc : answerFee B α L (d*n*r) ≤ d*(n+1)*r*answerRate B α L + (n+1)*(L+1) :=
    Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right r (Nat.mul_le_mul_left d hn)))
      (Nat.le_mul_of_pos_left _ (Nat.succ_pos n))
  have hbase := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (setup_le_units n B) ht) h₂)
    (Nat.mul_le_mul_right (transfer α B) hi)
  refine (Nat.add_le_add hbase hc).trans_eq ?_
  dsimp only [fixedUnit,linearUnit,productUnit,sourceFee,targetFee,rowWork,L,d,B]
  ring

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
  refine (Nat.add_le_add (Nat.add_le_add h ha) ht).trans_eq ?_
  ring

/-- The signed oracle uses this reservation at each screened prime.
Include one read of the size word, separately from the one-time store. -/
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

end DyadicRank.Cache.Slots.Deferred.Direct
