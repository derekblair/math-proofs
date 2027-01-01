import MathProofs.DyadicRank.StoredCutWalk
import MathProofs.DyadicRank.StoredDual

/-! Use the screened host's own columns. The price includes a binary
formula for every field element used in the two directed strips. -/
noncomputable section
namespace DyadicRank.StoredCut
open Finset Hier Sparse
variable {I : Type} {n b q : ℕ} [Fact q.Prime]

abbrev RingAt (I : Type) (q : ℕ) := Scalar I (DualNumber (ZMod q))

def liftField (I : Type) (q : ℕ) : ZMod q →+* RingAt I q where
  toFun z := fun _ => algebraMap (ZMod q) (DualNumber (ZMod q)) z
  map_one' := by funext; exact map_one (algebraMap (ZMod q) (DualNumber (ZMod q)))
  map_zero' := by funext; exact map_zero (algebraMap (ZMod q) (DualNumber (ZMod q)))
  map_mul' x y := by funext; exact map_mul (algebraMap (ZMod q) (DualNumber (ZMod q))) x y
  map_add' x y := by funext; exact map_add (algebraMap (ZMod q) (DualNumber (ZMod q))) x y

def rank (N : Fin n → List (Fin n)) (s t : Finset (Fin n)) := (cut (host N) s t).rank

theorem host_low (I : Type) (hq : q ≤ 2^b) (N : Fin n → List (Fin n))
    (s t : Finset (Fin n))
    (he : ∀ x ∈ s, ∀ y ∈ t, entry (asStrip (ZMod q) N s t) x y = edge (ZMod q) N x y) :
    Low s t (fun _ => 4*b+1) (rank N s t) (edge (RingAt I q) N) := by
  refine ⟨mapStrip (liftField I q) (asStrip (ZMod q) N s t),
    by rw [mapStrip,List.length_map]; exact strip_size _ _ _ _,?_,?_⟩
  · intro a ha
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp ha
    exact ⟨fun x _ => constant ∅ hq (u.1 x),fun y _ => constant ∅ hq (u.2 y)⟩
  · intro x hx y hy
    rw [map_entry,he x hx y hy]
    simp [edge,apply_ite (liftField I q)]

theorem split_host (I : Type) (hq : q ≤ 2^b) (N : Fin n → List (Fin n))
    (d : ℕ) (vs : List (Fin n)) (hg : q.Coprime (common N (d+1) vs)) :
    let s := (left vs).toFinset
    let t := (right vs).toFinset
    q.Coprime (common N d (left vs)) ∧ q.Coprime (common N d (right vs)) ∧
    Low s t (fun _ => 4*b+1) (rank N s t) (edge (RingAt I q) N) ∧
    Low t s (fun _ => 4*b+1) (rank N t s) (edge (RingAt I q) N) := by
  have he := build_mod N (d+1) vs q hg
  simp only [common,Nat.coprime_mul_iff_right] at hg
  exact ⟨hg.1.1,hg.1.2,host_low I hq N _ _ he.2.2.1,host_low I hq N _ _ he.2.2.2⟩

end DyadicRank.StoredCut
