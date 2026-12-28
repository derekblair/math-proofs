import MathProofs.DyadicRank.StoredJetPairs
import MathProofs.DyadicRank.StoredDual

/-! At each terminal call, use one stored contraction with a
single internal weight for each surviving role. The host and the
choice of characteristic are independent of the weights. -/
noncomputable section
namespace DyadicRank.StoredJet
open Finset Sieve.Pinned
variable {n p : ℕ} {K : Type} [CommRing K]

theorem step (N : Fin n → List (Fin n)) (hn : ∀ x, x ∉ N x)
    (z : Fin n → K) (x y : Fin n) :
    Hier.kernel (Sparse.edge K N) [z] x y = ∑ a, restrictRow (allowed N x y) z a := by
  simp only [Hier.kernel]
  refine sum_congr rfl fun a _ => ?_
  have he : a ∈ allowed N x y ↔ a ∈ N x ∧ y ∈ N a := by
    rw [mem_allowed]
    exact ⟨fun h => h.2.2,fun h =>
      ⟨fun e => hn x (e ▸ h.1),fun e => hn y (e ▸ h.2),h⟩⟩
  by_cases hx : a ∈ N x <;> by_cases hy : y ∈ N a <;>
    simp [restrictRow,Sparse.edge,he,hx,hy]

def leaf (q : ℕ) [Fact q.Prime] (o : Order (Fin n)) (N : Fin n → List (Fin n))
    (R : ℕ) (v : Role p × Fin n → DualNumber (ZMod q))
    (zs : List (Fin n → DualNumber (ZMod q))) :=
  Hier.count R false (zs.map fun z => [z]) (fun x => v (.inl false,x))
    (fun y => v (.inl true,y)) (depth o) o.vertices (Hier.stored o (Hier.dualHost q o N))

theorem leaf_eq (q : ℕ) [Fact q.Prime] (o : Order (Fin n)) (N : Fin n → List (Fin n))
    (hn : ∀ x, x ∉ N x) (hg : q.Coprime (Sparse.common N (depth o) o.vertices))
    (R : ℕ) (v : Role p × Fin n → DualNumber (ZMod q))
    (zs : List (Fin n → DualNumber (ZMod q))) :
    leaf q o N R v zs = ∑ x, ∑ y, ends v x y * independent (allowed N x y) zs := by
  rw [leaf,Hier.dual_count q o N hg]
  simp only [List.map_map,Function.comp_def,step N hn,Bool.false_eq_true,false_or,
    ends,independent,ite_mul,zero_mul]

end DyadicRank.StoredJet
