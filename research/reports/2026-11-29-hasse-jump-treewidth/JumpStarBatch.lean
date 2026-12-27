import JumpStarClique
import MathProofs.HasseJump.AnchorBatchSize
import MathProofs.HasseJump.AnchorReplies

/-! # The actual calls used for clique reconstruction

Joint check with PR #194 at 69bc78a14908. The tags and the queries
below are read from the list output by the machine. The scan uses
Bertrand's postulate directly.
-/

namespace JumpStar
open HasseJump HasseJump.AnchorOrder HasseStarForest
open HasseStarForest.CliqueNetwork HasseStarForest.ChineseRemainder HasseStarForest.PartiteClique
open HasseTreedepth.Param

section
variable {k : ℕ} {G : PartiteGraph k} (net : Network k G)

noncomputable def input := (family net).packet (Fintype.equivFin net.Item)
  k (primeBound net) (shift net)

theorem input_size :
    csize (input net) ≤ primeBound net * (3 * primeBound net + 6) + 4 * primeBound net + 9 := by
  apply (family net).packet_size (Fintype.equivFin net.Item) k (primeBound net) (shift net)
  · unfold primeBound
    omega
  · unfold primeBound
    omega
  · unfold primeBound shift
    omega
  · exact d_pos net
  · change ∑ e, net.d e ≤ primeBound net
    unfold primeBound
    omega

theorem list_length : (Batch.calls (input net)).length = k := Batch.length_calls _

noncomputable def call (i : Fin k) :=
  (Batch.calls (input net)).get ⟨i.val,by rw [list_length]; exact i.isLt⟩

theorem call_eq (i : Fin k) :
    call net i = (selected k (primeBound net) i,ask net (selected k (primeBound net) i)) :=
  (family net).packet_at (Fintype.equivFin net.Item) k (primeBound net) (shift net) i

noncomputable def tag (i : Fin k) := (call net i).1

theorem target (i : Fin k) : (call net i).2 = ask net (tag net i) := by
  unfold tag
  rw [call_eq]

noncomputable def response (i : Fin k) := (Batch.answers (input net)).getD i.val (0,0)

theorem response_eq (i : Fin k) :
    response net i = (tag net i,Modulator.countTarget (call net i).2) := by
  have h : i.val < (Batch.answers (input net)).length := by
    rw [Batch.answers_eq,List.length_map,list_length]
    exact i.isLt
  rw [response,List.getD_eq_getElem _ _ h]
  simp only [Batch.answers_eq,List.getElem_map,tag,call,List.get_eq_getElem]

theorem tags :
    (∀ i, (tag net i).Prime) ∧ Function.Injective (tag net) ∧
    (∀ i, primeBound net < tag net i) ∧ (∀ i, tag net i ≤ 2^k * primeBound net) := by
  have eq : tag net = selected k (primeBound net) := by
    funext i
    exact congrArg Prod.fst (call_eq net i)
  rw [eq]
  exact selected_spec k (by unfold primeBound; omega)

end

theorem input_param {k : ℕ} (G : PartiteGraph k) (hk : 2 ≤ k) :
    Batch.counting.param (input (mkNetwork G hk)) = k + (k^2 + 1) := by
  change k + (1 + 2 * (mkNetwork G hk).m + k) = _
  rw [anchorCount_mkNetwork G hk]

theorem call_bounds {k : ℕ} (G : PartiteGraph k) (hk : 2 ≤ k) (i : Fin k) :
    let net := mkNetwork G hk
    let y := (call net i).2
    tag net i ≤ 2^k * (scale k G.N)^56 ∧
    Modulator.forests.param y = 2 * (k^2 + 1) ∧
    y.val.1.code.N < 2 * (2^k * (scale k G.N)^59) ∧
    FourAfter (HasseTreedepth.HasseAdj y.val.1.code.rel)
      (deletionSet y.val.1.code.N y.val.2.1) := by
  let net := mkNetwork G hk
  have hi := ((tags net).2.2.2 i).trans
    (Nat.mul_le_mul_left _ (primeBound_mkNetwork_le G hk))
  dsimp only
  rw [target]
  refine ⟨hi,?_,?_,ask_four net _⟩
  · rw [ask_param,anchorCount_mkNetwork]
  · rw [ask_size]
    exact Nat.mul_lt_mul_of_pos_left (oracleSize_mkNetwork_lt G hk ((tags net).2.2.1 i) hi)
      (by decide)

theorem clique_from_batch {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    {k : ℕ} (hk : 2 ≤ k) :
    let G := ofSimpleGraph H k
    let net := mkNetwork G hk
    k.factorial * kcliqueCount H k =
      crtLift (tag net) (fun i => @decoder k G net (tag net i) ⟨(tags net).1 i⟩
        (response net i).2) (tags net).1 (tags net).2.1 := by
  let G := ofSimpleGraph H k
  let net := mkNetwork G hk
  have h := mcliqueCount_eq_crtLift_of_decoder net (by omega) (mkNetwork_U_pos G hk)
    (tag net) (tags net).1 (tags net).2.1 (tags net).2.2.1
  simpa only [response_eq,target,ask_count] using ((mcliqueCount_ofSimpleGraph H k).symm.trans h.symm)

/-- The network fixes the prime at each index. Only the returned counts
are read from the argument. This is an equality of natural numbers,
with no machine cost assigned to the arithmetic. -/
noncomputable def recover {k : ℕ} {G : PartiteGraph k} (net : Network k G)
    (xs : List (ℕ × ℕ)) : ℕ :=
  crtLift (tag net) (fun i => @decoder k G net (tag net i) ⟨(tags net).1 i⟩
    (xs.getD i.val (0,0)).2) (tags net).1 (tags net).2.1 / k.factorial

theorem recover_answers {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    {k : ℕ} (hk : 2 ≤ k) :
    let net := mkNetwork (ofSimpleGraph H k) hk
    recover net (Batch.answers (input net)) = kcliqueCount H k := by
  have h := congrArg (fun n => n / k.factorial) (clique_from_batch H hk).symm
  exact h.trans (Nat.mul_div_cancel_left _ (Nat.factorial_pos k))

#check clique_from_batch
#check recover_answers
#print axioms input_size
#print axioms input_param
#print axioms list_length
#print axioms call_eq
#print axioms target
#print axioms response_eq
#print axioms tags
#print axioms call_bounds
#print axioms clique_from_batch
#print axioms recover
#print axioms recover_answers

end JumpStar
