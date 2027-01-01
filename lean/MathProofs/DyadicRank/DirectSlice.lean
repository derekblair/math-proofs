import MathProofs.DyadicRank.ProjectionCursor

/-! Open one directed slice without constructing an intermediate array
of counts or loading its signed divisor. The reduced rectangle is shared
between the restricted Gram view and the rectangular grid. -/
noncomputable section
namespace DyadicRank.Cache.Slots.Deferred.Direct
open Arena Route Sparse Hier Finset
variable {n B q L p r start : ℕ} {xs ys : List (Fin n)} {h : Heap n} {N : Input n}

def side (n : ℕ) := 2^Nat.clog 2 n

def cellFee (n B α L : ℕ) :=
  let k := bits (limit (Fin n))
  L + transfer L k + 4*(B+1)*k + transfer α B

def sliceCharge (n B w α L x y s products : ℕ) :=
  products + Shared.checkedCharge n x s + 2*transfer α L + x*s*cellFee n B α L +
    s*transfer α (height n) + s*(y*binaryFee n B w α)

def sliceFee (n B w α L x y s : ℕ) :=
  sliceCharge n B w α L x y s (Shared.projectCost B (B+α+1) x s)

def constantFee (n B α L : ℕ) :=
  2*Shared.checkedRate n + fixedWork B (α+Shared.checkedRate n) + 2*transfer α L

def sourceFee (n B α L r : ℕ) :=
  rowWork B r * MomentGrid.factor B (α+Shared.checkedRate n) + r*cellFee n B α L + transfer α (height n)

theorem sliceFee_le (w α L : ℕ) (hb : 1 ≤ B) (xs ys : List (Fin n))
    (s : ℕ) (hx : s ≤ xs.toFinset.card) (hr : s ≤ r) :
    sliceFee n B w α L xs.toFinset.card ys.toFinset.card s ≤
      constantFee n B α L + xs.length*sourceFee n B α L r + ys.length*targetFee n B w α r := by
  have ha := xs.toFinset_card_le
  have hc := (Shared.checked_rows n B α _ _ _ hb hx hr).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ ha) _)
  refine (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_right hc _)
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul ha hr))) (Nat.mul_le_mul_right _ (hx.trans ha)))
    (Nat.mul_le_mul hr (Nat.mul_le_mul_right _ ys.toFinset_card_le))).trans_eq ?_
  unfold constantFee sourceFee targetFee
  ring

def opener (n B q α : ℕ) := Shared.prepare (side n) B q (B+α+1)

def openSlice (E : Shared.Engine) (B q w α : ℕ) (h : Heap n) (p : ℕ)
    (xs ys : List (Fin n)) (mem : Array (CellWord n)) (a : Slice L xs) :
    Strip (Fin n) (ZMod q) × ℕ :=
  let s := keys a.z.ids
  let z := Shared.projectBlock E B q (B+α+1) (bits (limit (Fin n))) s (viewCounts mem a)
  let cols := (univ : Finset s).toList.map fun j =>
    (fun x => if hx : x ∈ xs.toFinset then z.1 ⟨x,hx⟩ j else 0,
     fun y => ((wordProbe h p j.val.val y).1 : ZMod q))
  (cols,sliceCharge n B w α L xs.toFinset.card ys.toFinset.card s.card z.2)

variable [hq : Fact q.Prime]

theorem projectSlice_eq (B α : ℕ) (mem : Array (CellWord n)) (a : Slice L xs) :
    let s := keys a.z.ids
    let k := bits (limit (Fin n))
    Shared.projectBlock (opener n B q α) B q (B+α+1) k s (viewCounts mem a) =
      (project (side n) B q k s (viewCounts mem a),
        Shared.projectCost B (B+α+1) xs.toFinset.card s.card) := by
  let s := keys a.z.ids
  have hx : s.card ≤ xs.toFinset.card := by
    simpa only [Fintype.card_coe] using card_le_univ s
  have hn : xs.toFinset.card ≤ n := by simpa using card_le_univ xs.toFinset
  have hpad : 2^Nat.clog 2 s.card ≤ side n :=
    Nat.pow_le_pow_right (by decide) (Nat.clog_mono_right 2 (hx.trans hn))
  simpa only [Fintype.card_coe,opener] using
    Shared.projectBlock_eq (q := q) B (B+α+1) (bits (limit (Fin n))) s (viewCounts mem a) hpad

set_option maxHeartbeats 800000 in
theorem openSlice_spec (hb : q ≤ 2^B) (hl : searchLimit (side n+18) ≤ 2^B)
    (w α : ℕ) (t : Index h p (panel N xs ys).1)
    (hr : (cut (host N) xs.toFinset ys.toFinset).rank ≤ r)
    (hg : q.Coprime (readInt (chosenRun 0 h p xs).1.divisor).natAbs)
    {mem : Array (CellWord n)} (hs : Segment L mem start (reference h p xs).counts.toList) :
    let z := openSlice (opener n B q α) B q w α h p xs ys mem (locate L start (reference h p xs))
    z.1 = reopen (ZMod q) h p xs (chosenRun 0 h p xs).1 ∧
    z.2 ≤ constantFee n B α L + xs.length*sourceFee n B α L r + ys.length*targetFee n B w α r := by
  let a := (chosenRun 0 h p xs).1
  let s := keys a.z.ids
  let R := support N xs.toFinset ys.toFinset
  have hx : s.card ≤ xs.toFinset.card := by
    simpa only [Fintype.card_coe] using card_le_univ s
  have hnrows : xs.toFinset.card ≤ n := by simpa using card_le_univ xs.toFinset
  have hS : s.card ≤ side n := (hx.trans hnrows).trans (Nat.le_pow_clog (by decide) _)
  have hB : 1 ≤ B := by
    by_contra! he
    rw [show B = 0 by omega,pow_zero] at hb
    have := hq.out.two_le
    omega
  constructor
  · have hd : readInt a.divisor = (gram R s).det := (chosenRun_read 0 t).2.1
    have hm : readBoard xs a.z a.coeffs = numerator R s :=
      (chosenRun_read 0 t).2.2.trans (table_eq _ _)
    have hn : ((gram R s).det : ZMod q) ≠ 0 := by
      rw [← hd]
      exact int_cast_ne_zero hq.out hg
    have hv := viewCounts_eq (start := start) (L := L) (mem := mem) t a hs
    have he := project_ok hb hl R s hS hn
    dsimp only [s,R] at he hm hd
    change (openSlice (opener n B q α) B q w α h p xs ys mem
      (locate L start (retainCounts h p xs a))).1 = reopen (ZMod q) h p xs a
    simp only [openSlice,projectSlice_eq]
    rw [hv]
    dsimp only [locate,retainCounts,reopen,render]
    apply List.map_congr_left
    intro j _
    apply Prod.ext
    · funext x
      by_cases hx : x ∈ xs.toFinset
      · simp only [dite_eq_left hx,he,hm,hd]
      · simp only [dite_eq_right hx]
    · funext y
      simp only [wordProbe_spec,indicator]
  · simp only [openSlice,projectSlice_eq]
    exact sliceFee_le w α L hB xs ys s.card hx (chosen_rank t hr)

end DyadicRank.Cache.Slots.Deferred.Direct
