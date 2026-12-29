import MathProofs.DyadicRank.StoredChainPrice
import MathProofs.DyadicRank.StoredTrafficVary

/-! Both paths now start from the same external weight bank and
update the same packed CRT interval. Setup and execution are kept
separate from the candidate and table counts. -/
noncomputable section
namespace DyadicRank.StoredChain
open Radix
open StoredFast (oddBits oddWide OddBank)
open StoredTraffic (premium cost)
open StoredCover (base)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
variable {n : ℕ}

def run (N : Route.Input n) (p M U C l : ℕ) (u : Bank) (d : Bank × Bank × Bank)
    (r : ℕ) (scratch : Bank) (old : OddBank 2 (WordSieve.bound n M p)) (j : ℕ) (a : Bank) :=
  let L := U*C
  match select N p U with
  | some P =>
    let v := StoredTraffic.packed M L P l u d r scratch old j a
    (v.1,v.2 + setup N p U)
  | none =>
    let v := StoredTraffic.vary M L (StoredSynth.dispatch N p L) l u d r scratch old j a
    (v.1,v.2 + (StoredSynth.prepare N p + setup N p U))

def bill (n M p U C j l r src : ℕ) :=
  let B := WordSieve.bound n M p
  let t := requests B
  base n M p U C j + src + cost l n M p (oddBits 2 B) t + premium r n p (oddWide 2 B) t

theorem add_setup {x y z c h a b : ℕ} (hx : x+c+h ≤ y) (ha : a ≤ b) (hz : z = x+a) :
    z+c+h ≤ y+b := by omega

end DyadicRank.StoredChain
