import MathProofs.PolyspacePoset.LeafBudget

/-! A physical transition word. Test the first-entry gates,
return zero if one fails, otherwise construct n! and divide it
by the computed positive degree. -/
namespace PolyspacePoset.Store.Physical.Builder
open Machine Serial
open Volume Division

theorem leaf_degree (l : Leaf) : 0 < l.degree ∧ l.degree ≤ 2*l.order.n := by
  have a : (insert l.vertex l.seen.toFinset).card ≤ l.order.n := by
    rw [← points_size l.order,← List.toFinset_card_of_nodup (distinct_points _)]
    apply Finset.card_le_card
    intro i _
    exact numbered_all _ i
  have b : prefixCount l.form (insert l.vertex l.seen.toFinset) ≤ l.order.n := by
    apply (List.length_filter_le _ _).trans
    simpa only [Leaf.form,TermData.form,List.length_map] using l.factors
  have g : 0 < (insert l.vertex l.seen.toFinset).card :=
    Finset.card_pos.mpr ⟨l.vertex,Finset.mem_insert_self ..⟩
  unfold Leaf.degree degree
  omega

variable {X : Type} {W : Scope X} {l : X → Leaf} {n : X → ℕ}

theorem Makes.precision (h : Makes W n) : Makes W (fun x => Volume.precision (n x)) :=
  (((Makes.const _ 4).mul h).add (h.digits.mul (h.add (.const _ 2)))).succ

theorem Makes.factorialFields (h : Makes W n) :
    Marked W (fun x => rawFactors (factorialTape (n x))) := by
  apply (h.reverseLoop (fun _ i => Physical.address (i+1)) (fun _ hb =>
    (h.reverseIndex hb).succ.address)).eq
  intro x
  dsimp only
  induction n x with
  | zero => rfl
  | succ k ih =>
    rw [backs,List.range_succ,List.reverse_append,List.reverse_singleton,List.singleton_append,
      List.flatMap_cons]
    simp only [backs,rawFactors,factorialTape,List.flatMap_cons,List.map_append] at ih ⊢
    rw [ih]; rfl

theorem LeafRows.quotient (h : LeafRows W l) :
    Marked W (fun x => binary (digits (precision (l x).order.n))
      ((l x).order.n.factorial/(l x).degree)) := by
  have a := divide_printed (l := fun x => factorialTape (l x).order.n)
    (r := fun x => [(l x).degree]) h.size.precision.digits h.size.factorialFields
    (by simpa [rawFactors] using h.degree.marked) (by
      intro x
      rw [(factorial_tape _).1]
      refine ⟨Nat.factorial_pos _,?_⟩
      have g := precision_ge (l x).order.n
      apply lt_of_lt_of_le ((Nat.le_mul_of_pos_left _ (by positivity : 0 < 2^(l x).order.n)).trans_lt
        (count_bits _))
      exact Nat.pow_le_pow_right (by decide) (Nat.add_le_add_right
        (Nat.add_le_add g (Nat.mul_le_mul g g)) _)) (by
      intro x
      simp only [List.prod_singleton]
      obtain ⟨m,k⟩ := leaf_degree (l x)
      refine ⟨m,Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right (by decide) ?_)⟩
      unfold digits precision
      omega)
  simpa only [(factorial_tape _).1,List.prod_singleton] using a

theorem LeafRows.weight (h : LeafRows W l) :
    Marked W (fun x => binary (digits (precision (l x).order.n)) (l x).weight) := by
  have z : Marked W (fun x => binary (digits (precision (l x).order.n)) 0) := by
    simp only [Marked,blank_bits,List.map_replicate]
    exact h.size.precision.digits.repeat (.bit false)
  apply (Makes.printIf h.accept h.quotient z).eq
  intro x
  change (if 0 < (l x).accepted.toNat then _ else _) = _
  unfold Leaf.weight transition
  cases g : (l x).accepted <;> unfold Leaf.accepted at g <;> simp [g,Leaf.degree]

end PolyspacePoset.Store.Physical.Builder
