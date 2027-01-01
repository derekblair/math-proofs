import MathProofs.DyadicRank.SlabWindow
import MathProofs.DyadicRank.WordSum

/-! Compact a stream of hit flags into absolute column starts. The
input order can be any supplied order of the candidate rows. Only
the specification materializes the list of selected addresses. -/
namespace DyadicRank.StoredHit
open Arena (narrow)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank put load)
variable {I : Type}

/-- In addition to each bit transfer, allow A columns for the address
and A for advancing inside the word. -/
def port (A probes : ℕ) := probes * (2*A+1)

def pushFee (A : ℕ) := port A A + A + A

def offsets (stride : ℕ) (hit : I → Bool) : List I → ℕ → List ℕ
  | [], _ => []
  | i::is, c =>
    let t := offsets stride hit is (c+stride)
    if hit i then c::t else t

def Packed (A : ℕ) (s : Bank) : ℕ → List ℕ → Prop
  | _, [] => True
  | k, c::cs => (load A k s).val = c ∧ Packed A s (k+A) cs

/-- The first adder advances the matrix cursor on every flag.
On a hit, advance the scratch cursor and increment the returned count. -/
def emit (A stride : ℕ) (hit : I → Bool) : List I → ℕ → ℕ → Bank → Bank × ℕ × ℕ
  | [], _, _, s => (s,0,0)
  | i::is, c, k, s =>
    let u := Bits.adc A c stride 0
    if hit i then
      let z := put A k (narrow A c) s
      let v := Bits.adc A k A 0
      let r := emit A stride hit is u.1 v.1 z.1
      let h := Bits.adc A r.2.1 1 0
      (r.1,h.1,u.2+1+(port A z.2+v.2+h.2)+r.2.2)
    else
      let r := emit A stride hit is u.1 k s
      (r.1,r.2.1,u.2+1+r.2.2)

theorem offsets_length (stride : ℕ) (hit : I → Bool) (xs : List I) (c : ℕ) :
    (offsets stride hit xs c).length = (xs.filter hit).length := by
  induction xs generalizing c with
  | nil => rfl
  | cons i is ih =>
    cases h : hit i <;> simp [offsets,h,ih]

end DyadicRank.StoredHit
