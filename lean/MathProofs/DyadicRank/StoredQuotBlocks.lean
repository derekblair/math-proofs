import MathProofs.DyadicRank.StoredQuotCount
import MathProofs.DyadicRank.StoredCutPolynomial

/-! Looplessness lets a pair use its representatives' entire
intersection. Equality of actual endpoints will be removed later. -/
noncomputable section
namespace DyadicRank.StoredQuot
open Finset
open Route (Input)
open MomentTwin (Maps)
open StoredJet (Site restrictRow mids)
open Sieve.Pinned (allowed mem_allowed sources)
variable {n p : ℕ} {N : Input n} {C : Maps n} {R : Type} [CommRing R]

theorem common (hn : ∀ x, x ∉ N x) (x y a : Fin n) :
    a ∈ allowed N x y ↔ a ∈ N x ∧ y ∈ N a := by
  rw [mem_allowed]
  exact ⟨fun h => h.2.2,fun h =>
    ⟨fun e => hn x (e ▸ h.1),fun e => hn y (e ▸ h.2),h⟩⟩

theorem transport (hn : ∀ x, x ∉ N x) (hc : C.Valid N) (x y : Fin n) :
    allowed N x y = allowed N (C.left x) (C.right y) := by
  ext a
  have hr (i : Fin n) : i ∈ N a ↔ a ∈ sources N i := by simp [sources]
  rw [common hn,common hn,← List.mem_toFinset,hc.1 x,List.mem_toFinset,
    hr y,hc.2 y,← hr (C.right y)]

def middle (v : Site n p → R) (s : Finset (Fin n)) :=
  injSum (fun i => restrictRow s (mids v i))

theorem empty_middle (hp : 0 < p) (v : Site n p → R) : middle v ∅ = 0 := by
  rw [middle,injSum]
  refine sum_eq_zero fun f _ => ?_
  split
  · exact prod_eq_zero (mem_univ (⟨0,hp⟩ : Fin p)) (by simp [restrictRow])
  · rfl

def raw (N : Input n) (v : Site n p → R) (x y : Fin n) :=
  v (.inl false,x) * v (.inl true,y) * middle v (allowed N x y)

def weight (v : Site n p → R) (b : Bool) (f : Fin n → Fin n) (i : Fin n) :=
  ∑ x ∈ univ.filter (fun x => f x = i), v (.inl b,x)

def block (N : Input n) (C : Maps n) (v : Site n p → R) (x y : Fin n) :=
  weight v false C.left x * weight v true C.right y * middle v (allowed N x y)

end DyadicRank.StoredQuot
