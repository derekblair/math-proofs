import URMIncFollow

namespace URMForestLift.Reduction.Graph
open Finset Summary.Bits Summary.Bits.Program Numbering URMTreewidth
noncomputable section
variable {V : Type} [LinearOrder V] [Fintype V] [LinearOrder (Sym2 V)]
    {G : SimpleGraph V} {t : ℕ} {td l r : NiceTD V} {M : Finset (Sym2 V)}
    {f : V → Fin (t+1)} {ρ σ : V → ℚ} {u v : V}
    {w : Sym2 V → ℤ} {p q : Bundle (t+1)}

/-- Forgetting names and ranks recovers a real program member.
This direction only uses the stored steps, without a prior membership
or readiness assumption. -/
theorem Lineage.member {H : Finset (Sym2 V)} (tree : Lineage G t M w ρ td f p H) :
    p ∈ guided M w td f := by
  induction tree with
  | leaf => simp [guided]
  | @idle td f p u a _ miss free ih =>
    rw [guided]
    refine List.mem_flatMap.mpr ⟨p,ih,?_⟩
    simp only [Blocks.keep,List.mem_filter,decide_eq_true_eq,Bundle.add,free,
      Bool.false_eq_true,if_false]
    exact ⟨List.mem_cons.mpr (.inl rfl),
      iff_of_false (fun bit => Bool.false_ne_true (free.symm.trans bit)) miss⟩
  | @add td f p u a _ hit free c η pin fresh ih =>
    have mem : c ∈ insertCodes p.state.2.2 := by
      simp only [insertCodes,enumerate,mem_sort,mem_attach]
    rw [guided]
    refine List.mem_flatMap.mpr ⟨p,ih,?_⟩
    simp only [Blocks.keep,List.mem_filter,decide_eq_true_eq,Bundle.add,free,
      Bool.false_eq_true,if_false]
    refine ⟨List.mem_cons_of_mem _ (List.mem_map.mpr ⟨c,mem,rfl⟩),iff_of_true ?_ hit⟩
    change activity (key (Introduce.activate p.state.2.2 (f u) c)) (f u) = true
    rw [key_active]
    simp [Introduce.activate]
  | @drop td f g p u z a _ slots pass ih =>
    subst g
    rw [guided]
    exact List.mem_flatMap.mpr ⟨p,ih,List.mem_map.mpr ⟨z,by rw [pass] <;> simp,rfl⟩⟩
  | skip _ _ _ step ih =>
    rw [guided]
    exact List.mem_flatMap.mpr ⟨_,ih,step⟩
  | edge _ _ _ _ step _ _ _ _ _ _ ih =>
    rw [guided]
    exact List.mem_flatMap.mpr ⟨_,ih,step⟩
  | @join l r f p q z H a d _ _ valid c η lpin rpin pass bits copy pl pr il ir =>
    have mem : c ∈ joinCodes p.state.2.2 q.state.2.2 := by
      simp only [joinCodes,enumerate,mem_sort,mem_attach]
    rw [guided]
    exact List.mem_flatMap.mpr ⟨p,il,List.mem_flatMap.mpr ⟨q,ir,
      List.mem_filterMap.mpr ⟨c,mem,Option.map_eq_some_iff.mpr ⟨z,pass,rfl⟩⟩⟩⟩

theorem Linked.forced (h : td.RootValid G t) (hm : IsMatching G M)
    (tree : Linked G M w ρ td (fun _ => 0) p) : p ∈ fixedRuns td t w M := by
  rw [← guided_root h hm w]
  obtain ⟨_,below⟩ := tree
  exact below.member

/-- For a specified output bundle, the masked expansion and the
existence of a named derivation describe exactly the same membership.
The predicate on the right does not mention the expansion list. -/
theorem bundle_iff_linked (h : td.RootValid G t) {a : Input V}
    (req : (↑a.required : Set (Sym2 V)) ⊆ G.edgeSet) :
    p ∈ Bundle.expand (instructions a t td) ↔
      ∃ M ∈ maskedFamily G a, ∃ ρ, Linked G M a.weight ρ td (fun _ => 0) p := by
  constructor
  · intro hp
    obtain ⟨M,mem,_,_,_,ρ,_,tree⟩ := bundle_incidence h req hp
    exact ⟨M,mem,ρ,tree⟩
  · rintro ⟨M,mem,ρ,tree⟩
    apply (partition_runs h req).mem_iff.mpr
    exact List.mem_flatMap.mpr ⟨M,mem_toList.mpr mem,tree.forced h (masked_mem.mp mem).1⟩

end
end URMForestLift.Reduction.Graph
#print axioms URMForestLift.Reduction.Graph.Lineage.member
#print axioms URMForestLift.Reduction.Graph.Linked.forced
#print axioms URMForestLift.Reduction.Graph.bundle_iff_linked
