import MathProofs.DyadicRank.StoredCutScale
import MathProofs.DyadicRank.StoredDagGap

/-! Use a stricter rank cap only above the direct threshold.
The rank-two example also has a length bound for arbitrary orders
with no dependence on the number of eligible endpoint pairs. -/
noncomputable section
namespace DyadicRank.StoredCut
open MomentGrid (rankScale)
open MomentLocal (quota)
open Sieve.Pinned (Rows)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
variable {n p M r a : ℕ} {N : Fin n → List (Fin n)}

def test (o : Order (Fin n)) (N : Fin n → List (Fin n)) (a r p : ℕ) :=
  Coarse N a ((depth o+2)*r) ((depth o+2)^p*rankScale r p) (depth o) o.vertices

theorem coarse_mass (o : Order (Fin n)) (hr : 1 ≤ r) (hp : 3 ≤ p)
    (hb : bounded (Sparse.host N) r (depth o) o.vertices)
    (ha : 1 ≤ a) (hs : a^p ≤ rankScale r p) (hc : test o N a r p) :
    mass o N p ≤ quota n (Arena.entries N) r p*stretch (depth o) p := by
  let d := depth o
  let H := (d+2)^p*rankScale r p
  have hh : 1 ≤ H := Nat.mul_pos (pow_pos (by omega : 0 < d+2) p) (MomentGrid.scale_pos hr hp)
  have hw : ((d+2)*a)^p ≤ H := by rw [mul_pow]; exact Nat.mul_le_mul_left _ hs
  have hd (i : ℕ) (hi : 1 ≤ i) : 0+(d+1)*i+1 ≤ (d+2)*i := by
    rw [Nat.succ_mul (d+1)]
    omega
  have he := coarse_load d o.vertices o.nodup hb (hd r hr) hc (Or.inl (hd a ha)) hh hw
  rw [Arena.length_eq] at he
  have hx : 2*d*n+6*2^d ≤ (n+1)*(2*d+12) := by
    have ht : 2^d ≤ (n+1)*2 := MomentShore.tree_rows o
    rw [show (n+1)*(2*d+12) = 2*d*n+2*d+12*(n+1) by ring]
    omega
  calc
    _ ≤ (2*d*n+6*2^d)*H := (Nat.le_add_right _ _).trans he
    _ ≤ (n+1)*(2*d+12)*H := Nat.mul_le_mul_right _ hx
    _ = (n+1)*rankScale r p*stretch (depth o) p := by unfold stretch H d; ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_add_left _ _)

theorem coarse_profile (σ : PrimeTable.Screening) (o : Order (Fin n)) (hn : ∀ x, x ∉ N x)
    (w : Rows n p) (hm : 1 ≤ M) (hw : ∀ j, Sieve.small M (w j))
    (hr : 1 ≤ r) (hp : 3 ≤ p) (hb : bounded (Sparse.host N) r (depth o) o.vertices)
    (ha : 1 ≤ a) (hs : a^p ≤ rankScale r p) (hc : test o N a r p)
    (d : Bank) (hd : spaceFor o M p (quota n (Arena.entries N) r p) ≤ d.size)
    (old : StoredJet.Bank n M p) :
    Recovers σ o N M (quota n (Arena.entries N) r p) w d old :=
  fast σ o hn w hm hw hr hp hb (coarse_mass o hr hp hb ha hs hc) d hd old

theorem bipartite (σ : PrimeTable.Screening) (o : Order (Fin n)) (S : Finset (Fin n))
    (w : Rows n p) (hm : 1 ≤ M) (hw : ∀ j, Sieve.small M (w j)) (hp : 1 ≤ p)
    (d : Bank) (hd : spaceFor o M p (4*S.card*Sᶜ.card+(n+1)*2^p) ≤ d.size)
    (old : StoredJet.Bank n M p) :
    Recovers σ o (StoredDag.across S) M (4*S.card*Sᶜ.card+(n+1)*2^p) w d old := by
  have h : budget n (Arena.entries (StoredDag.across S)) 2 p ≤ 4*S.card*Sᶜ.card+(n+1)*2^p := by
    rw [budget,StoredDag.entries]
    exact Nat.add_le_add (by apply le_of_eq; ring) (Nat.mul_le_mul_left _ (min_le_left _ _))
  have ha := StoredDag.rank_two S (depth o) o.vertices
  obtain ⟨hq,hc⟩ := room_of_volume o (by decide : 1 ≤ 2) ha h hp
  exact recover σ o (StoredDag.no_loops S) w hm hw (by decide : 1 ≤ 2) ha hq hc d hd old

end DyadicRank.StoredCut
