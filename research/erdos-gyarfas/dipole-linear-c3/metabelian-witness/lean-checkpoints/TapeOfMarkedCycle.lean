import NormalTwoDescent

namespace MetabelianSchreier
open FiberDyadicLaps TwoShoreAction
variable {G C : Type*} [Group G]

theorem rc_represented (H : Subgroup G) (x : RC H) :
    ∃ g : G, mk H g = x := by
  refine Quotient.inductionOn x ?_
  intro g
  exact ⟨g,rfl⟩

/-- Read an indexed, labelled simple dyadic graph cycle as a proper tape,
rotating by one position if its initial vertex is on the right shore. -/
theorem tape_of_marked_cycle (H : Subgroup G) (marks : C → G)
    (cycle : HasMarkedDyadic H marks) : Tape H marks := by
  obtain ⟨cs,k,m,hn,p,inj,edges⟩ := cycle
  let n : Nat := 2^k
  have h3 : 3 ≤ n := hn
  have hp : 0 < n := by omega
  let atIndex : Nat → Fin n := fun i => ⟨i % n, Nat.mod_lt _ hp⟩
  have next (i : Nat) : (atIndex (i+1)).val = ((atIndex i).val+1)%n :=
    (Nat.mod_add_mod i n 1).symm
  have hstep (i : Nat) :
      matchPerm (rightPerm H (marks (cs ((atIndex i).val % m)))) (p (atIndex i)) =
      p (atIndex (i+1)) := by
    have he := edges (atIndex i)
    have same : (⟨((atIndex i).val+1)%n,Nat.mod_lt _ hp⟩ : Fin n) =
        atIndex (i+1) := Fin.ext (next i).symm
    exact he.trans (congrArg p same)
  have start : ∃ off : Nat, off ≤ 1 ∧ ∃ r : G,
      p (atIndex off) = Sum.inl (mk H r) := by
    generalize he : p (atIndex 0) = z
    cases z with
    | inl x =>
      obtain ⟨r,hr⟩ := rc_represented H x
      exact ⟨0,by decide,r,he.trans (congrArg Sum.inl hr.symm)⟩
    | inr x =>
      have h1 := hstep 0
      rw [he] at h1
      let y := right H (marks (cs ((atIndex 0).val % m)))⁻¹ x
      change Sum.inl y = p (atIndex 1) at h1
      obtain ⟨r,hr⟩ := rc_represented H y
      exact ⟨1,by decide,r,h1.symm.trans (congrArg Sum.inl hr.symm)⟩
  obtain ⟨off,hoff,r,hr⟩ := start
  let ds : Nat → C := fun j => cs ((atIndex (off+j)).val % m)
  have run (j : Nat) :
      markedPrefix (fun c => matchPerm (rightPerm H (marks c))) ds j
        (Sum.inl (mk H r)) = p (atIndex (off+j)) := by
    induction j with
    | zero => exact hr.symm
    | succ j ih =>
      rw [markedPrefix, Equiv.Perm.mul_apply, ih]
      exact hstep (off+j)
  have hk : 0 < k := by
    cases k with
    | zero => have := h3; simp [n] at this
    | succ k => omega
  refine ⟨ds,r,k,hk,?_,?_,?_⟩
  · intro he
    subst k
    have := h3
    simp [n] at this
  · change markedPrefix (fun c => matchPerm (rightPerm H (marks c))) ds n
        (Sum.inl (mk H r)) = Sum.inl (mk H r)
    rw [run]
    have he : atIndex (off+n) = atIndex off := Fin.ext (Nat.add_mod_right off n)
    rw [he,hr]
  · intro s t hs ht he
    rw [run, run] at he
    have h := congrArg Fin.val (inj _ _ he)
    change (off+s)%n = (off+t)%n at h
    have hs0 : off+s ≤ n := by omega
    have ht0 : off+t ≤ n := by omega
    by_cases hs' : off+s < n
    · rw [Nat.mod_eq_of_lt hs'] at h
      by_cases ht' : off+t < n
      · rw [Nat.mod_eq_of_lt ht'] at h
        omega
      · rw [show off+t=n by omega, Nat.mod_self] at h
        omega
    · rw [show off+s=n by omega, Nat.mod_self] at h
      by_cases ht' : off+t < n
      · rw [Nat.mod_eq_of_lt ht'] at h
        omega
      · omega

/-- Plain least-graph form: the smaller proper quotient is asked only for
an actual graph cycle, not for a tape in a particular gauge. -/
theorem no_normal_two_of_graph_minimal [Finite (RC H)] (N : Subgroup G) [N.Normal]
    (hp : IsPGroup 2 N) (marks : C → G) (proper : ProperMarks H marks)
    (faith : Function.Injective (permRep H))
    (nd : ¬HasMarkedDyadic H marks)
    (smaller : Nat.card (RC (H⊔N)) < Nat.card (RC H) →
      ProperMarks (H⊔N) marks → HasMarkedDyadic (H⊔N) marks) :
    N = ⊥ :=
  no_nontrivial_normal_two N hp marks proper faith nd
    (fun hs hp' => tape_of_marked_cycle _ _ (smaller hs hp'))

#print axioms tape_of_marked_cycle
#print axioms no_normal_two_of_graph_minimal
end MetabelianSchreier

