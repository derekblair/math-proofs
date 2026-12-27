import MathProofs.DyadicRank.PackedRecovery
import MathProofs.DyadicRank.TemplatePorts

/-! The change in the price of one pass is independent of the
register and frame widths. The two sources charge different ports.
Keep this difference separate from the one-time saving in sizing. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Packed
open Template
open Cache.Slots (transfer)
open Cache.Slots.Deferred (cursorWidth)
open Route (Input)
variable {n p : ℕ} {N : Input n} {js : List (Job n)}

def premium (n : ℕ) (code : List (Block p)) (e u : ℕ) :=
  let g := cursorWidth n
  2*g+11*g*e+loops code*((6*g+1)*u+2*g*e)

theorem passCost_eq (h : Covers N p js) (code : List (Block p)) :
    passCost n code js.length (contents js).length =
      passFee code (js.map turn) + premium n code js.length (contents js).length := by
  rw [passFee,arrayFee_eq code _ h.buckets_fit]
  simp only [reads,instructions,jobSpace,imageTotal,List.length_map,List.map_map,
    Function.comp_def,turn,reversePush_size,contents_length]
  unfold passCost premium headRate reverseRate readRate headBits headWidth dataWidth transfer
  ring

/-- Adding a charge to the common opening pays it once per requested
prime for the whole output array. -/
theorem opening_add (σ : PrimeTable.Screening) (n M p H C d : ℕ) :
    feedLimit σ n M p (H+d) C = feedLimit σ n M p H C +
      Radix.requests (WordSieve.bound n M p)*d := by
  dsimp only [feedLimit,Radix.Joint.limit]
  ring

theorem packedLimit_split (σ : PrimeTable.Screening) (N : Input n) (M p : ℕ) :
    let b := primeWidth (WordSieve.bound n M p)
    let e := (eligible N p).card
    let u := imageCount N p
    let k := Radix.requests (WordSieve.bound n M p)
    packedLimit σ N M p + measureFee N p =
      Discovery.limit N p + programLimit σ N M p + records (program p) +
        packCost n (stackWidth n p) e u + k*passCost n (program p) e u := by
  dsimp only [packedLimit,runCost,stockCost,initialCost,programLimit,setupFee,programOpening]
  let b := primeWidth (WordSieve.bound n M p)
  rw [← Nat.add_assoc (initFee n p b) (b+2+programBody b N p)
    (passCost n (program p) (eligible N p).card (imageCount N p)),opening_add]
  ring

end DyadicRank.Sieve.Pinned.Discovery.Packed
