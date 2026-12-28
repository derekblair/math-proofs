import MathProofs.DyadicRank.TemplateRecovery

/-! Separate the positive-arity template budget into a base charge
and a price per distinct two-step walk. The program and prime loop
supply all roles together, with one sweep per prime. -/
noncomputable section
namespace DyadicRank.MomentTail
open Sieve.Pinned
open Route (Input height)
open Cache.Slots.Deferred (cursorWidth)
open Tape.Ram (deliveredRate)
variable {n p : ℕ}

def scanBase (n e d : ℕ) :=
  (n+e)*(3*(d+1)+1) + n*(d+2) + 1 + n*(d+6) + e*(d+4)

def slope (p d h b a L t : ℕ) :=
  (4*(d+1)+8) + (2*(d+1)+p+6) + 4 +
    2*coefficient p*((1+t)*(2+Discovery.Template.readRate h) +
      setupRate b a L + t*deliveredRate b a L)

def perWalk (n M p : ℕ) :=
  let B := WordSieve.bound n M p
  slope p (height n) (cursorWidth n) (primeWidth B) (regWidth n p)
    (stackWidth n p) (Radix.requests B)

def base (σ : PrimeTable.Screening) (n e M p : ℕ) :=
  let b := primeWidth (WordSieve.bound n M p)
  scanBase n e (height n) + 3*coefficient p + (stackWidth n p+2) +
    feedLimit σ n M p (initFee n p b + (b+2+1)) (segmentPoint n p b M)

theorem feed_add (σ : PrimeTable.Screening) (n M p H C x : ℕ) :
    feedLimit σ n M p (H+x) C = feedLimit σ n M p H C +
      Radix.requests (WordSieve.bound n M p)*x := by
  dsimp only [feedLimit,Radix.Joint.limit]
  rw [Nat.mul_add _ H x]
  omega

set_option maxHeartbeats 800000 in
theorem template_affine (σ : PrimeTable.Screening) (N : Input n) (M : ℕ) (hp : 0 < p) :
    templateBudget σ N M p = base σ n (Arena.entries N) M p + walks N * perWalk n M p := by
  have he : Discovery.rawCount N = Arena.entries N := rfl
  have ha (i b k : ℕ) : i + (b+2+(k+1)) = i + (b+2+1) + k := by omega
  dsimp only [templateBudget,programBudget]
  rw [Discovery.limit,ite_eq_right hp.ne',he,ha (initFee _ _ _),feed_add]
  dsimp only [base,perWalk,scanBase,slope,Discovery.walkRate,Discovery.testRate,
    Route.step,templatePasses]
  ring

end DyadicRank.MomentTail
