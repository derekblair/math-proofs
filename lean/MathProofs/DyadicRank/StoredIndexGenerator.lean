import MathProofs.DyadicRank.StoredIndexLaunch

/-! Debit one vector read on each request. The common multiplier
allows a physical probe step for every logical unit, including all
reserved path positions. This overpays the non-directory work. -/
noncomputable section
namespace DyadicRank.StoredIndex
open StoredDispatch (Ready Work)
open StoredIssue (Generator Issues)
open MomentLocal (quota)
open StoredNet (coefficient)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
variable {n e p b r : ℕ} {N : Route.Input n} {g d : Bank} {s : Space}

def multiplier (n e : ℕ) := StoredTrie.node (address n e) + 1

def priced (e : ℕ) (a : Machine n p) : Generator n p Work :=
  fun q x =>
    let z := a.run q x
    (z.1,z.2.1,z.2.2*multiplier (n+n) (e+2*n)+a.roots)

def budget (n e h p b r Q w : ℕ) :=
  StoredDispatch.budget n e h p b r Q w * multiplier (n+n) (e+2*n) +
    rootFee (n+n) (e+2*n)

theorem issues (o : Order (Fin n)) (hn : ∀ x, x ∉ N x) (hr : 1 ≤ r) (hp : 3 ≤ p)
    (ha : bounded (Sparse.host N) r (depth o) o.vertices)
    (hg : MomentStream.Encoded N g) (hd : StoredDispatch.space n (Arena.entries N) ≤ d.size)
    (hs : Fits (n+n) (Arena.entries N+2*n) s) (b w : ℕ) :
    let e := Arena.entries N
    let Q := quota n e r p
    let a := prepare o e p b r w g d s
    Issues (Ready (n+n) b r) N b (Q*coefficient n p b)
      (budget n e (depth o) p b r Q w) (priced e a) := by
  intro e Q a q hq ho x hx
  obtain ⟨he,_,ht⟩ := prepare_spec o p b r w hg d hs
  have hv := StoredDispatch.issues o hn hr hp ha hg hd b w q hq ho x hx
  change a.run = _ at he
  dsimp only [priced]
  rw [he]
  exact ⟨hv.1,hv.2.1,Nat.add_le_add (Nat.mul_le_mul_right _ hv.2.2) ht⟩

end DyadicRank.StoredIndex
