import MathProofs.DyadicRank.StoredRetainedProgram
import MathProofs.DyadicRank.StoredRetainedGrouped

/-! Evaluate the emitted code on the very doubled ports of the
collision controller. This identifies both coordinates, even on
inputs with zero entries and when a collision coefficient vanishes. -/
noncomputable section
namespace DyadicRank.StoredRetained
open StoredNet StoredBody StoredBit
open StoredJet (Site)
variable {n p q b r : ℕ}

def sites (p n : ℕ) (m : ℕ → PairMod q) : Site (n+n) p → Coeff q
  | (.inl false,x) => portRow m 0 x
  | (.inl true,x) => portRow m 1 x
  | (.inr i,x) => portRow m (i.val+2) x

theorem sites_terms (m : ℕ → PairMod q) (G : Route.Input (n+n)) (x y : Fin (n+n)) :
    terms G (sites p n m) x y = pairValue m p G x y := by
  simp only [terms,StoredJet.ends,sites,pairValue,StoredBuild.walk,Hier.kernel,
    List.finRange,List.map_ofFn,Function.comp_apply,Fin.prod_ofFn,ite_mul,zero_mul]

variable [Fact q.Prime] {G : Route.Input (n+n)} {o : Order (Fin (n+n))}
    {A : Hier.Store (Fin (n+n)) (ZMod q) (depth o)}

theorem result (hq : q ≤ 2^b) (ho : (16 : ZMod q) ≠ 0) (hr : 1 ≤ r) (hp : 3 ≤ p)
    (ha : Hier.Holds (Sparse.edge (ZMod q) G) (depth o) o.vertices A)
    (hf : Hier.Fits r (depth o) A) (m : ℕ → PairMod q) (R : ℕ) :
    StoredSynth.result (emit p b o G A) (sites p n m) = contraction p R o A m := by
  rw [(emitted hq ho hr hp o G A ha hf).1,contraction_eq _ _ _ ha]
  simp only [rect,sites_terms]

theorem emit_grouped {N : Pattern.Host n} {a : Fin n} {u : List ℕ}
    (hq : q ≤ 2^b) (ho : (16 : ZMod q) ≠ 0) (hr : 1 ≤ r) (hp : 3 ≤ p)
    (ha : Hier.Holds (Sparse.edge (ZMod q) (StoredPad.hostList N a)) (depth o) o.vertices A)
    (hf : Hier.Fits r (depth o) A) (hu : u ∈ partitions p)
    (z : Pattern.Weight p n) (j : Pattern.Role p × Fin n) :
    let c := StoredSynth.result (emit p b o (StoredPad.hostList N a) A)
      (sites p n (markedLoad q z j a u))
    c.fst = ((Raw.mass (Pattern.grouped (Pattern.loose p N) u) z : ℤ) : ZMod q) ∧
    c.snd = ((Raw.mass (Pattern.grouped (Pattern.atSite N j) u) z : ℤ) : ZMod q) := by
  dsimp only
  rw [result hq ho hr hp ha hf _ 0]
  exact grouped 0 z j ha (by omega) hu

end DyadicRank.StoredRetained
