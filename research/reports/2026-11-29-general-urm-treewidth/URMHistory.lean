import URMSelection

namespace URMChoice
variable {K R : Type} [CommRing R]

theorem split_bind {xs : Rows K R} {g : K → Rows K R} {p : K × Value R}
    (hp : p ∈ bindRows xs g) :
    ∃ x ∈ xs, ∃ y ∈ g x.1, p = (y.1,times x.2 y.2) := by
  obtain ⟨x,hx,hp⟩ := List.mem_flatMap.mp hp
  obtain ⟨y,hy,eq⟩ := List.mem_map.mp hp
  exact ⟨x,hx,y,hy,eq.symm⟩

end URMChoice

namespace URMForestLift.Reduction.Summary.Bits.Program
open URMTreewidth Finset URMChoice

variable {V R : Type} [LinearOrder V] [Fintype V] [CommRing R] {t : ℕ}
    {G : SimpleGraph V} {td : NiceTD V}

/-- Every position in the expanded list has a matching on actual graph
edges with exactly the stored weight, cardinality exponent and boundary
coverage. This assertion does not assume a successful full forest lift. -/
theorem history_selection (a : Input V) (X : R) (valid : td.SubtreeValid G t)
    (f : V → Fin (t+1)) (fit : InjectiveOnBag td.bag f) (p : State (t+1) × Value R)
    (hp : p ∈ histories (compile X (schedule a td f))) :
    ∃ M, Selection G a X td f p M := by
  induction td generalizing f p with
  | leaf =>
    rw [schedule,compile,histories,List.mem_singleton] at hp
    subst p
    exact ⟨∅,Selection.empty G a X f⟩
  | introV x c ih =>
    rw [schedule,compile,histories] at hp
    obtain ⟨u,hu,z,hz,rfl⟩ := split_bind hp
    have child : InjectiveOnBag c.bag f := fun i hi j hj =>
      fit i (mem_insert_of_mem hi) j (mem_insert_of_mem hj)
    obtain ⟨M,hM⟩ := ih valid.2.2 f child u hu
    exact ⟨M,hM.add valid (intro_contribution _ _ hz)⟩
  | forgetV x c ih =>
    simp only [schedule,compile,histories] at hp
    obtain ⟨u,hu,z,hz,rfl⟩ := split_bind hp
    let g := restore (c.bag.erase x) f x
    have child : InjectiveOnBag c.bag g := restore_fits _ x f valid.1 (NiceTD.bag_card_le valid.2) fit
    obtain ⟨M,hM⟩ := ih valid.2 g child u hu
    exact ⟨M,hM.drop child valid.1 (fun y hy => if_neg (mem_erase.mp hy).1)
      (drop_contribution _ _ hz)⟩
  | introE x y c ih =>
    rw [schedule,compile,histories] at hp
    obtain ⟨u,hu,z,hz,rfl⟩ := split_bind hp
    obtain ⟨M,hM⟩ := ih valid.2.2.2.2 f fit u hu
    rcases edge_contribution X _ _ _ _ _ _ hz with ⟨free,step⟩|⟨allow,hx,hy,step⟩
    · exact ⟨M,hM.skip (of_decide_eq_false free) step⟩
    · exact ⟨_,hM.choose valid fit (of_decide_eq_true allow) hx hy step⟩
  | join l r hl hr =>
    rw [schedule,compile,histories] at hp
    obtain ⟨u,hu,y,hy,rfl⟩ := split_bind hp
    obtain ⟨v,hv,z,hz,rfl⟩ := split_bind hy
    have other : InjectiveOnBag r.bag f := by rw [← valid.1]; exact fit
    obtain ⟨M,hM⟩ := hl valid.2.2.2.1 f fit u hu
    obtain ⟨N,hN⟩ := hr valid.2.2.2.2 f other v hv
    obtain ⟨test,step⟩ := join_contribution _ _ hz
    exact ⟨M ∪ N,hM.merge hN valid fit test step⟩

/-- A present result, including one with vanishing coefficient, is
attained by a matching satisfying both masks. Requirements must be graph
edges since no instruction can enforce a requirement on a nonedge. -/
theorem solve_matching (a : Input V) (X : R) (valid : td.RootValid G t)
    (req : (↑a.required : Set (Sym2 V)) ⊆ G.edgeSet) {v : Value R}
    (h : solve X (instructions a t td) = some v) :
    ∃ M, IsMatching G M ∧ a.required ⊆ M ∧ M ⊆ a.allowed ∧ signedWeight a.weight M = v.1 := by
  obtain ⟨p,hp,_,eq⟩ := ((solve_spec X (instructions a t td)).2 v h).1
  obtain ⟨M,hM⟩ := history_selection a X valid.1 _ (root_fits valid) p hp
  refine ⟨M,hM.matched,?_,hM.allowed,hM.score.symm.trans eq⟩
  intro e he
  apply hM.required e _ he
  change e ∈ (↑td.introEdges : Set (Sym2 V))
  rw [valid.2.2]
  exact req he

end URMForestLift.Reduction.Summary.Bits.Program
#print axioms URMChoice.split_bind
#print axioms URMForestLift.Reduction.Summary.Bits.Program.history_selection
#print axioms URMForestLift.Reduction.Summary.Bits.Program.solve_matching
