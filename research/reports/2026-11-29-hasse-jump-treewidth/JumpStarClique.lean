import JumpStarOracle
import MathProofs.HasseStarForest.CliqueNetworkQuerySize

/-! # Reconstructing clique counts from minimum-jump counts

Joint check with PR #194 at 69bc78a14908. The prime choices and the
enumeration of the finite network are mathematical objects. This
statement charges neither operation to the machine.
-/

namespace JumpStar
open HasseJump HasseJump.AnchorOrder HasseStarForest
open HasseStarForest.CliqueNetwork HasseStarForest.ChineseRemainder HasseStarForest.PartiteClique

section Network
variable {k : ℕ} {G : PartiteGraph k} (net : Network k G)

noncomputable def family : Family (1 + 2 * net.m + k) net.Item := ⟨net.src,net.dst,net.d⟩

def shift := net.W * (net.H + 2 * net.m) + net.U

theorem forward_family : (family net).Forward := by
  intro e j hj
  change net.dst e = some j at hj
  have h : (net.src e).val < (Cut.dstNode net.dst e).val := forward net.sh e
  rw [Cut.dstNode_eq_castSucc.2 hj] at h
  exact h

noncomputable def ask (p : ℕ) :=
  (family net).lifted (Fintype.equivFin net.Item) p (shift net)

theorem ask_count (p : ℕ) :
    Modulator.countTarget (ask net p) =
      OracleResidue.extensionCount net.src net.dst net.d net.T p :=
  query_count (family net) p (shift net) (Fintype.equivFin net.Item) (forward_family net)

theorem ask_size (p : ℕ) : (ask net p).val.1.code.N = 2 * oracleSize net p :=
  query_size (family net) p (shift net) (Fintype.equivFin net.Item)

theorem ask_param (p : ℕ) :
    Modulator.forests.param (ask net p) = 2 * (1 + 2 * net.m + k) :=
  (family net).lifted_param (Fintype.equivFin net.Item) p (shift net)

theorem ask_four (p : ℕ) :
    let y := (ask net p).val
    FourAfter (HasseTreedepth.HasseAdj y.1.code.rel) (deletionSet y.1.code.N y.2.1) := by
  obtain ⟨_,_,_,_,_,four,_⟩ := query_spec
    ((family net).data (Fintype.equivFin net.Item) p (shift net))
  exact four

end Network

/-- The k calls supply exactly the integers consumed by the companion
decoder. The target type also promises the optimum and the private pairs. -/
theorem clique_from_jumps {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    {k : ℕ} (hk : 2 ≤ k) :
    let net := mkNetwork (ofSimpleGraph H k) hk
    let S := scale k (Fintype.card V)
    ∃ (p : Fin k → ℕ) (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p),
      (∀ i, primeBound net < p i) ∧ (∀ i, p i ≤ 2 ^ k * S ^ 56) ∧
      (∀ i, Modulator.forests.param (ask net (p i)) = 2 * (k ^ 2 + 1)) ∧
      (∀ i, (ask net (p i)).val.1.code.N < 2 * (2 ^ k * S ^ 59)) ∧
      k.factorial * kcliqueCount H k =
        crtLift p (fun i => @decoder k (ofSimpleGraph H k) net (p i) ⟨hp i⟩
          (Modulator.countTarget (ask net (p i)))) hp hinj := by
  obtain ⟨p,hp,hinj,hlo,hhi,hK,hsize,hcrt⟩ := cliqueCount_reduction H hk
  refine ⟨p,hp,hinj,hlo,hhi,?_,?_,?_⟩
  · intro i
    rw [ask_param,hK]
  · intro i
    rw [ask_size]
    exact Nat.mul_lt_mul_of_pos_left (hsize i) (by decide)
  · simpa only [ask_count] using hcrt

#check clique_from_jumps
#print axioms family
#print axioms forward_family
#print axioms ask
#print axioms ask_count
#print axioms ask_size
#print axioms ask_param
#print axioms ask_four
#print axioms clique_from_jumps

end JumpStar
