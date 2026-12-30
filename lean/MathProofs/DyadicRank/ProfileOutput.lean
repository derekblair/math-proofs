import MathProofs.DyadicRank.ProfileSolve
import MathProofs.DyadicRank.CountCapacity
import MathProofs.DyadicRank.SignedArray

/-! Dense output for all role images, including skipped zeros.
The signed encoding uses the existing shape equivalence. The transfer
loop starts from a staged array and writes to a separate destination. -/
noncomputable section
namespace DyadicRank.Cache.Slots.Deferred.Direct
open Arena Route Sparse Hier Sieve
open Sieve.Pinned (Rows Role)
variable {n p r M k : ℕ}

def outputStart (k m : ℕ) : Tape k (cursorWidth m) :=
  ⟨Array.emptyWithCapacity m,narrow (cursorWidth m) 0,0⟩

def sendWords (src : Words k) :=
  copyArray (cursorWidth src.size) src (outputStart k src.size)

def sendFee (k m : ℕ) :=
  let L := cursorWidth m
  m*copyRate L L k + (L+1)

theorem sendWords_spec (src : Words k) :
    let L := cursorWidth src.size
    let t := sendWords src
    Within L src.size src (outputStart k src.size) ∧ t.data = src ∧
      t.pos.val = src.size ∧ t.cost = sendFee k src.size := by
  let L := cursorWidth src.size
  let a := outputStart k src.size
  have hz : a.pos.val = 0 := narrow_ok L 0 (by positivity)
  have hl : src.size < 2^L := Nat.le_pow_clog (by decide : 1 < 2) (src.size+1)
  have he : a.pos.val+src.size = src.size := by rw [hz,Nat.zero_add]
  obtain ⟨hw,_,hp⟩ := copy_within L src.size src a (by rw [hz]; rfl) he.le hl
  obtain ⟨hd,_,hc⟩ := copyArray_spec L src a (he.trans_lt hl)
  refine ⟨hw,Array.ext' ?_,hp.trans he,?_⟩
  · exact hd.trans (List.nil_append _)
  · exact hc.trans (congrArg (· + (L+1)) (Nat.zero_add _))

def outputBits (n M p : ℕ) := Nat.clog 2 (WordSieve.bound n M p+1)

theorem entry_lt (o : Order (Fin n)) (N : Input n) (hn : ∀ x, x ∉ N x)
    (w : Rows n p) (hm : 1 ≤ M) (hw : ∀ j, small M (w j)) (s : Role p) (a : Fin n) :
    |Pinned.entry N w s a| < ((2^outputBits n M p : ℕ) : ℤ) := by
  have h := Pinned.small_pin hw s a
  have hb := WordSieve.radius o N hn M _ _ _ hm (h (.inl false)) (h (.inl true))
    (fun i : Fin p => h (.inr i))
  rw [Fintype.card_fin] at hb
  have hl : WordSieve.bound n M p < 2^outputBits n M p :=
    Nat.le_pow_clog (by decide : 1 < 2) (WordSieve.bound n M p+1)
  rw [← Pinned.pin_eq o N hn w hm hw s a]
  exact hb.trans_lt (Int.ofNat_lt.mpr hl)

def sendProfile (M : ℕ) (y : (Coordinate n p → ℤ) × ℕ) :=
  let m : Matrix (Role p) (Fin n) ℤ := Matrix.of fun i j => y.1 (i,j)
  let t := sendWords (saveInts (outputBits n M p) m)
  (t.data,y.2+t.cost)

theorem sendProfile_spec (o : Order (Fin n)) (N : Input n) (hn : ∀ x, x ∉ N x)
    (w : Rows n p) (hm : 1 ≤ M) (hw : ∀ j, small M (w j))
    (y : (Coordinate n p → ℤ) × ℕ) (saving budget : ℕ)
    (hy : y.1 = (fun j => Pinned.entry N w j.1 j.2) ∧ y.2 + saving ≤ budget) :
    let t := sendProfile M y
    readInts (Role p) (Fin n) t.1 = Matrix.of (Pinned.entry N w) ∧
      t.1.size = (2+p)*n ∧
      t.2 + saving ≤ budget + sendFee (outputBits n M p+1) ((2+p)*n) := by
  let m : Matrix (Role p) (Fin n) ℤ := Matrix.of (Pinned.entry N w)
  let src := saveInts (outputBits n M p) m
  have hs : src.size = (2+p)*n := by
    simp only [src,save_size,Role,Fintype.card_sum,Fintype.card_bool,Fintype.card_fin]
  obtain ⟨he,hc⟩ := hy
  obtain ⟨_,hd,_,hf⟩ := sendWords_spec src
  have ha : (sendWords src).cost = sendFee (outputBits n M p+1) ((2+p)*n) :=
    hf.trans (congrArg (sendFee _) hs)
  have hv := read_save (outputBits n M p) m (entry_lt o N hn w hm hw)
  dsimp only [sendProfile]
  rw [he]
  refine ⟨(congrArg (readInts (Role p) (Fin n)) hd).trans hv,
    (congrArg Array.size hd).trans hs,?_⟩
  rw [Nat.add_right_comm]
  exact Nat.add_le_add hc ha.le

def writeProfile (σ : PrimeTable.Screening) (A α : ℕ) (o : Order (Fin n)) (N : Input n)
    (hr : bounded (host N) r (depth o) o.vertices) (hp : 1 ≤ r)
    (M : ℕ) (w : Rows n p) (old : BankWord n M p) :=
  sendProfile M (jointProfile σ A α o N hr hp M w old)

set_option maxHeartbeats 1000000 in
theorem writeProfile_spec (σ : PrimeTable.Screening) (A α : ℕ) (o : Order (Fin n)) (N : Input n)
    (hr : bounded (host N) r (depth o) o.vertices) (hp : 1 ≤ r) (hn : ∀ x, x ∉ N x)
    (M : ℕ) (w : Rows n p) (hm : 1 ≤ M) (hw : ∀ j, small M (w j))
    (old : BankWord n M p) :
    let t := writeProfile σ A α o N hr hp M w old
    let s := supportSize w
    readInts (Role p) (Fin n) t.1 = Matrix.of (Pinned.entry N w) ∧
      t.1.size = (2+p)*n ∧
      t.2 + (s-1)*sharedFee σ A α o N r M p ≤
        probeLimit n p α M + s*rowLimit σ A α o N r M p +
          sendFee (outputBits n M p+1) ((2+p)*n) := by
  exact sendProfile_spec o N hn w hm hw _ _ _ (jointProfile_spec σ A α o N hr hp hn M w hm hw old)

def writeCompact (σ : PrimeTable.Screening) (A α : ℕ) (o : Order (Fin n)) (N : Input n)
    (hr : bounded (host N) r (depth o) o.vertices) (hp : 1 ≤ r)
    (M : ℕ) (w : Rows n p) (old : BankWord n M p) :=
  sendProfile M (compactProfile σ A α o N hr hp M w old)

set_option maxHeartbeats 1000000 in
theorem writeCompact_spec (σ : PrimeTable.Screening) (A α : ℕ) (o : Order (Fin n)) (N : Input n)
    (hr : bounded (host N) r (depth o) o.vertices) (hp : 1 ≤ r) (hn : ∀ x, x ∉ N x)
    (M : ℕ) (w : Rows n p) (hm : 1 ≤ M) (hw : ∀ j, small M (w j))
    (old : BankWord n M p) :
    let t := writeCompact σ A α o N hr hp M w old
    let s := compactSize M w
    readInts (Role p) (Fin n) t.1 = Matrix.of (Pinned.entry N w) ∧
      t.1.size = (2+p)*n ∧
      t.2 + (s-1)*sharedFee σ A α o N r M p ≤
        frontLimit α M w + s*rowLimit σ A α o N r M p +
          sendFee (outputBits n M p+1) ((2+p)*n) := by
  exact sendProfile_spec o N hn w hm hw _ _ _ (compactProfile_spec σ A α o N hr hp hn M w hm hw old)

end DyadicRank.Cache.Slots.Deferred.Direct
