import MathProofs.DyadicRank.StoredBuildSplit
import MathProofs.DyadicRank.StoredBuildCache

/-! Suppress the full-length call before any rectangle is built.
The missing term needs only independent middle roles. -/
noncomputable section
namespace DyadicRank.StoredBuild
open Tape.Formula (value)
open Route (Input)
open StoredJet (Site)
open Sieve.Pinned (middleInputs)
open Radix.PrimeTape (Entry)
variable {n p b : ℕ} {N : Input n}

def correction (o : Order (Fin n)) (N : Input n) (p b : ℕ) (q : Entry) :=
  letI : Fact q.val.Prime := ⟨q.property⟩
  let F := compileCuts (p := p) q.val b N (prepare N).1 (depth o) o.vertices 0 (fun _ => [])
  sieve p (middleInputs n p) fun zs => if zs.length < p then F zs else .zero

def freeTerm (N : Input n) {K : Type} [CommRing K] (v : Site n p → K) :=
  StoredCut.leafSum N v ((freeRows p (middleInputs n p)).map fun z x => value v (z x))

theorem correction_eq (o : Order (Fin n)) (hn : ∀ x, x ∉ N x)
    (q : Entry) (hq : q.val ≤ 2^b) (v : Site n p → DualNumber (ZMod q.val)) :
    freeTerm N v + Block.eval v (correction o N p b q) =
      StoredCut.polynomial N p (DualNumber (ZMod q.val)) v := by
  let : Fact q.val.Prime := ⟨q.property⟩
  let F := tree (p := p) q.val b N
  let f := fun zs => F zs (depth o) o.vertices 0 (fun _ => [])
  let g := fun zs : List (Row n (Site n p)) => if zs.length < p then f zs else Block.zero
  have hc : correction o N p b q = sieve p (middleInputs n p) g := by
    simp only [correction,compileCuts_eq,g,f,F]
  have he : Outside N v o.vertices.toFinset 0 (fun _ => []) := by
    rw [o.covers]
    intro z
    refine ⟨le_rfl,?_⟩
    intro x _ y _
    simp [Hier.entry,readCols,walk]
  have hh := sole v p (middleInputs n p) f g (fun zs hl => by simp only [g,ite_eq_left hl])
  have hz : g (freeRows p (middleInputs n p)) = .zero := by
    simp only [g,freeRows_length,lt_self_iff_false,ite_false]
  have ht : Block.eval v (f (freeRows p (middleInputs n p))) = freeTerm N v := by
    unfold f F freeTerm
    rw [tree_eq hq N v _ (depth o) o.vertices 0 (fun _ => []) o.nodup
      (Nat.le_pow_clog (by decide) _) he,o.covers,pairs_eq hn]
  have hu := literal o hn p 1 q hq v
  change StoredSynth.result (build o N p b q).program v = _ at hu
  rw [Block.program_eq] at hu
  change Block.eval v (sieve p (middleInputs n p) f) = _ at hu
  rw [hu,hz,Block.eval,sub_zero,ht] at hh
  rw [hc,← hh,sub_add_cancel]

end DyadicRank.StoredBuild
