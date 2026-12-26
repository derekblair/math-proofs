import MathProofs.DyadicRank.Rank48
import MathProofs.DyadicRank.PrimeFlags

/-! Generate the three coefficient families on residue words and select
an auxiliary characteristic for binary products from the marked sieve. -/
namespace DyadicRank.Rank48
open SevenProduct SevenWords Bits Finset
variable {p b n : ℕ} [Fact p.Prime]

def generate (b p : ℕ) : Tables :=
  let c := fun z => (reduce b p 5 z).1
  let inv := (reciprocal b p (c 16)).1
  ⟨fun r a => c (left r a),fun r a => c (right r a),
    fun r a => (times b p (c (post r a)) b inv).1⟩

def setupCost (b : ℕ) :=
  let c := 4*(b+1)*5
  c + 2*b*Bits.productCost b + 48*(16*(c+c+c+Bits.productCost b))

private theorem bounds (r : ℕ) (a : Ix) :
    (left r a).natAbs < 2^5 ∧ (right r a).natAbs < 2^5 ∧ (post r a).natAbs < 2^5 := by
  unfold left right post
  omega

theorem generate_eq (hp : p ≤ 2^b) (hn : (16:ZMod p) ≠ 0) :
    generate b p = tables p := by
  have h : reduce b p 5 16 = ((16:ZMod p).val,4*(b+1)*5) := by
    simpa using reduce_spec b hp 5 16 (by decide)
  unfold generate tables
  simp only [h,reciprocal_spec b hp _ hn]
  congr 1
  · funext r a
    rw [reduce_spec b hp _ _ (bounds r a).1]
  · funext r a
    rw [reduce_spec b hp _ _ (bounds r a).2.1]
  · funext r a
    rw [reduce_spec b hp _ _ (bounds r a).2.2,times_spec b hp,div_eq_mul_inv]

def auxiliary (n : ℕ) :=
  ((PrimeTable.scan (searchLimit (n+18))).find? fun q => decide (n+16 < q)).getD 0

theorem auxiliary_spec (n : ℕ) :
    (auxiliary n).Prime ∧ n+16 < auxiliary n ∧ auxiliary n ≤ searchLimit (n+18) := by
  unfold auxiliary
  rw [PrimeTable.scan_sorted]
  cases he : ((Nat.primesLE (searchLimit (n+18))).sort (· ≤ ·)).find?
      (fun q => decide (n+16 < q)) with
  | none =>
    have hs : Nat.primesLE (searchLimit (n+18)) ⊆ range (n+17) := by
      intro x hx
      have ht := List.find?_eq_none.mp he x (by simpa using hx)
      simp at ht
      exact mem_range.mpr (by omega)
    have h := card_le_card hs
    rw [card_range,Nat.primesLE_card_eq_primeCounting] at h
    have := enough_primes (n+18)
    omega
  | some q =>
    have h := List.mem_of_find?_eq_some he
    rw [mem_sort] at h
    exact ⟨Nat.prime_of_mem_primesLE h,(by simpa using List.find?_some he),
      Nat.le_of_mem_primesLE h⟩

def binaryProduct (A B : Sq ℕ n) :=
  let q := auxiliary n
  let k := Nat.clog 2 q
  binary k q (generate k q) A B

theorem binaryProduct_ok (A B : Sq (ZMod 2) n) :
    binaryProduct (SevenWords.words A) (SevenWords.words B) = SevenWords.words (A*B) := by
  obtain ⟨hq,hl,_⟩ := auxiliary_spec n
  let : Fact (auxiliary n).Prime := ⟨hq⟩
  have hp := Nat.le_pow_clog (show 1 < 2 by decide) (auxiliary n)
  have hn : (16:ZMod (auxiliary n)) ≠ 0 := by
    have ht : ((16:ℕ) : ZMod (auxiliary n)).val = 16 := by
      rw [ZMod.val_natCast,Nat.mod_eq_of_lt (by omega)]
    norm_num at ht
    intro h
    rw [h,ZMod.val_zero] at ht
    contradiction
  simp only [binaryProduct,generate_eq hp hn,binary_ok hp hn (by omega : n < auxiliary n)]

end DyadicRank.Rank48
