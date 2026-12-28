import MathProofs.DyadicRank.PanelBuild
import MathProofs.DyadicRank.WordStrips

/-! Reopen the selected panels once per modulus. The left factor
uses the actual packed words, the right factor uses arena searches.
The counter includes transfers to the two arrays on their own shores. -/
noncomputable section
namespace DyadicRank.Cache.Slots
open Arena Route Sparse Hier Finset
variable {n p d r b q : ℕ} {h : Heap n} {N : Input n} {xs ys vs : List (Fin n)}

/-- Allow the most negative code as well. -/
theorem readInt_fits {k : ℕ} (x : Word (k+1)) : (readInt x).natAbs < 2^(k+1) := by
  have hx : x.val < 2^(k+1) := x.isLt
  have hk : 0 < 2^k := by positivity
  have hd : (2 : ℕ)^(k+1) = 2^k * 2 := pow_succ _ _
  unfold readInt
  omega

/-- Charge both trie paths and the row descriptor, including null reads. -/
def wordProbe (h : Heap n) (p : ℕ) (x y : Fin n) : ℤ × ℕ :=
  let a := h.seek (height n) x.val p
  let z := h.seek (height n) y.val (h.read a.1).2
  (if decide (z.1 ≠ 0) then 1 else 0,a.2+1+z.2)

theorem wordProbe_spec (h : Heap n) (p : ℕ) (x y : Fin n) :
    wordProbe h p x y = (if test h (get h p x).2 y then 1 else 0,height n+1+height n) := by
  apply Prod.ext
  · rfl
  · simp only [wordProbe,Heap.seek_ticks]

def transfer (α k : ℕ) := k+α+1

def binaryFee (n b w α : ℕ) :=
  (height n+1+height n)*traffic w + transfer α b

def numeratorFee (b α k : ℕ) :=
  4*(b+1)*k + Bits.productCost b + transfer α k + transfer α b

def reciprocalFee (b α k : ℕ) :=
  4*(b+1)*k + 2*b*Bits.productCost b + transfer α k

/-- Reduce a signed numerator and multiply it by the already available inverse. -/
def readRatio (b q α inv : ℕ) {k : ℕ} (x : Word (k+1)) :=
  let a := Bits.reduce b q (k+1) (readInt x)
  let z := Bits.times b q a.1 b inv
  ((z.1 : ZMod q),a.2+z.2+transfer α (k+1)+transfer α b)

variable [hq : Fact q.Prime]

theorem readRatio_spec (hb : q ≤ 2^b) (α : ℕ) (D : ℤ) {k : ℕ} (x : Word (k+1)) :
    readRatio b q α ((D : ZMod q)⁻¹).val x =
      ((readInt x : ZMod q)/D,numeratorFee b α (k+1)) := by
  simp only [readRatio,Bits.reduce_spec b hb _ _ (readInt_fits x),Bits.times_spec b hb,
    ZMod.natCast_zmod_val,div_eq_mul_inv,numeratorFee,Bits.productCost]

def openPanel (b q w α : ℕ) [Fact q.Prime] (h : Heap n) (p : ℕ)
    (xs ys : List (Fin n)) (a : Panel xs) : Strip (Fin n) (ZMod q) × ℕ :=
  let s := keys a.z.ids
  let k := spanBits n s.card
  let inv := inverseWord b (k+1) q Fact.out (readInt a.divisor)
  let m := Cache.unpack (rowOrder xs) (winnerOrder a.z) (bias k 0) a.coeffs
  let l := fun i j => readRatio b q α inv.1 (m i j)
  let u := fun (j : s) y => wordProbe h p j.val.val y
  let cols := (univ : Finset s).toList.map fun j =>
    (fun x => if hx : x ∈ xs.toFinset then (l ⟨x,hx⟩ j).1 else 0,
     fun y => ((u j y).1 : ZMod q))
  (cols,inv.2+transfer α (k+1) + s.card*transfer α (height n) +
    (∑ i : xs.toFinset, ∑ j : s, (l i j).2) +
    ∑ j, ∑ y ∈ ys.toFinset, ((u j y).2*traffic w + transfer α b))

def panelCharge (n b w α x y s : ℕ) :=
  let k := spanBits n s+1
  reciprocalFee b α k + s*transfer α (height n) +
    x*(s*numeratorFee b α k) + s*(y*binaryFee n b w α)

set_option maxHeartbeats 800000 in
theorem openPanel_spec (hb : q ≤ 2^b) (w α : ℕ) (h : Heap n) (p : ℕ)
    (xs ys : List (Fin n)) (a : Panel xs) (hg : q.Coprime (readInt a.divisor).natAbs) :
    openPanel b q w α h p xs ys a =
      (reopen (ZMod q) h p xs a,
       panelCharge n b w α xs.toFinset.card ys.toFinset.card (keys a.z.ids).card) := by
  have hi := inverseWord_spec b _ q hb _ (readInt_fits a.divisor) (int_cast_ne_zero hq.out hg)
  have hr := readRatio_spec hb α (readInt a.divisor) (k := spanBits n (keys a.z.ids).card)
  apply Prod.ext
  · dsimp only [openPanel,reopen,render]
    rw [hi]
    apply List.map_congr_left
    intro j _
    apply Prod.ext
    · funext x
      by_cases hx : x ∈ xs.toFinset
      · simp only [dite_eq_left hx,hr,readBoard,Matrix.map_apply]
      · simp only [dite_eq_right hx]
    · funext y
      simp only [wordProbe_spec,indicator]
  · simp only [openPanel,hi,hr,wordProbe_spec,sum_const,card_univ,Fintype.card_coe,
      Nat.nsmul_eq_mul,panelCharge,reciprocalFee,binaryFee]

theorem reopen_length (K : Type) [Field K] (h : Heap n) (p : ℕ)
    (xs : List (Fin n)) (a : Panel xs) :
    (reopen K h p xs a).length = (keys a.z.ids).card := by
  simp only [reopen,render,List.length_map,length_toList,card_univ,Fintype.card_coe]

/-- Rate on the source shore, rate on the target shore and fixed fee. -/
def sourceFee (n b α r : ℕ) :=
  transfer α (height n) + r*numeratorFee b α (spanBits n r+1)

def targetFee (n b w α r : ℕ) := r*binaryFee n b w α

def openFixed (n b α r : ℕ) := reciprocalFee b α (spanBits n r+1)

theorem panelCharge_le (b w α : ℕ) (xs ys : List (Fin n)) (a : Panel xs)
    (hr : (keys a.z.ids).card ≤ r) :
    panelCharge n b w α xs.toFinset.card ys.toFinset.card (keys a.z.ids).card ≤
      openFixed n b α r + xs.length*sourceFee n b α r + ys.length*targetFee n b w α r := by
  let s := keys a.z.ids
  have ha : s.card ≤ xs.length :=
    (card_le_univ _).trans (by rw [Fintype.card_coe]; exact List.toFinset_card_le _)
  have hk : spanBits n s.card ≤ spanBits n r := span_mono n hr
  have hi : reciprocalFee b α (spanBits n s.card+1) ≤ openFixed n b α r := by
    unfold openFixed reciprocalFee transfer
    gcongr
  have hm : numeratorFee b α (spanBits n s.card+1) ≤ numeratorFee b α (spanBits n r+1) := by
    unfold numeratorFee transfer
    gcongr
  refine (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hi (Nat.mul_le_mul_right _ ha))
    (Nat.mul_le_mul xs.toFinset_card_le (Nat.mul_le_mul hr hm)))
    (Nat.mul_le_mul hr (Nat.mul_le_mul_right _ ys.toFinset_card_le))).trans_eq ?_
  unfold sourceFee targetFee
  ring

/-- Width of this selection, without identifying it with a different basis. -/
theorem capture_fits (K : Type) [Field K] (α : ℕ) (v : Image n)
    (t : Represents v.mem d p (route N d vs).1) (hr : bounded (host N) r d vs) :
    Fits r d (factors K v d vs p (capture α v.mem d vs p)) := by
  induction d generalizing vs p with
  | zero => trivial
  | succ d ih =>
    simp only [Represents,route] at t
    obtain ⟨hx,hy,hl,hu⟩ := split_bounds hr
    simp only [capture,factors,Fits,reopen_length]
    exact ⟨chosen_rank t.2.2.2.1 hx,chosen_rank t.2.2.2.2 hy,ih t.2.1 hl,ih t.2.2.1 hu⟩

end DyadicRank.Cache.Slots
