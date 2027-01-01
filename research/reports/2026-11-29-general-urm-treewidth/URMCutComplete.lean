import URMCutFollow

namespace URMForestLift.Reduction.Cut
open Finset Summary.Bits Summary.Bits.Program URMTreewidth
open scoped Classical
variable {V : Type} [LinearOrder V] [Fintype V] {G : SimpleGraph V}
    {t : ℕ} {td : NiceTD V} {M : Finset (Sym2 V)} {ρ : V → ℚ}

def HasRun (M : Finset (Sym2 V)) (w : Sym2 V → ℤ) (td : NiceTD V)
    (f : V → Fin (t+1)) (ρ : V → ℚ) :=
  ∃ p ∈ guided M w td f, Ready M td f p.state.2.2 ∧
    Covers td.bag f (M ∩ td.introEdges) p.state.2.2.2.1 ∧ ∃ φ, Rep M td f p.state.2.2 ρ φ

theorem has_run (hm : IsMatching G M) (h : td.SubtreeValid G t)
    {O : Set (Sym2 V)} (ctx : td.CtxValid G O)
    (outside : G.edgeSet ⊆ (↑td.introEdges : Set (Sym2 V)) ∪ O)
    {w : Sym2 V → ℤ} {f : V → Fin (t+1)} (fit : InjectiveOnBag td.bag f)
    (p : Bundle (t+1)) (hp : p ∈ guided M w td f)
    (a : ∃ φ, Rep M td f p.state.2.2 ρ φ) : HasRun M w td f ρ :=
  ⟨p,hp,guided_ready hm h ctx outside fit hp,guided_bits hm h ctx outside fit hp,a⟩

/-- Use the same original vertex ranks at every node. The child
coverage facts come from membership, not from a forest edge count. -/
theorem follow (cert : IsRankCert G M ρ) (w : Sym2 V → ℤ) (h : td.SubtreeValid G t)
    {O : Set (Sym2 V)} (ctx : td.CtxValid G O)
    (outside : G.edgeSet ⊆ (↑td.introEdges : Set (Sym2 V)) ∪ O)
    (f : V → Fin (t+1)) (fit : InjectiveOnBag td.bag f) : HasRun M w td f ρ := by
  induction td generalizing O f with
  | leaf =>
    obtain ⟨σ,φ,rep⟩ := realize_leaf M f
    refine has_run cert.1 h ctx outside fit (Bundle.start _) (by simp [guided]) ?_
    exact ⟨φ,rep.replace h (by simp [Graph.ground,NiceTD.allVerts])⟩
  | introV u c ih =>
    have sub : InjectiveOnBag c.bag f := fun i hi j hj =>
      fit i (mem_insert_of_mem hi) j (mem_insert_of_mem hj)
    obtain ⟨p,hp,a,_,φ,rep⟩ := ih h.2.2 (NiceTD.ctxValid_introV h ctx) outside f sub
    obtain ⟨q,hq,bit,parent⟩ := follow_intro (p := p) h fit a rep
    refine has_run cert.1 h ctx outside fit q ?_ parent
    rw [guided]
    exact List.mem_flatMap.mpr ⟨p,hp,List.mem_filter.mpr ⟨hq,@decide_eq_true _ (Classical.propDecidable _) bit⟩⟩
  | forgetV u c ih =>
    let g := Summary.Bits.Program.restore (c.bag.erase u) f u
    have child : InjectiveOnBag c.bag g := restore_fits _ u f h.1 (NiceTD.bag_card_le h.2) fit
    obtain ⟨p,hp,a,cov,φ,rep⟩ := ih h.2 (NiceTD.ctxValid_forgetV ctx) outside g child
    have loc (y) (hy : s(u,y) ∈ M) : s(u,y) ∈ c.introEdges :=
      (outside (cert.1.1 _ hy)).resolve_right (NiceTD.forgetV_no_outside_edge h ctx y)
    obtain ⟨q,hq,parent⟩ := follow_drop (f := f) (p := p) h child
      (fun _ hi => if_neg (mem_erase.mp hi).1) a rep cov cert.1 loc
    refine has_run cert.1 h ctx outside fit q ?_ parent
    rw [guided]
    exact List.mem_flatMap.mpr ⟨p,hp,hq⟩
  | introE u v c ih =>
    have loc : G.edgeSet ⊆ (↑c.introEdges : Set (Sym2 V)) ∪ insert s(u,v) O := by
      intro e he
      rcases outside he with old|out
      · rcases mem_insert.mp old with eq|old
        · exact .inr (.inl eq)
        · exact .inl old
      · exact .inr (.inr out)
    obtain ⟨p,hp,a,cov,φ,rep⟩ := ih h.2.2.2.2 (NiceTD.ctxValid_introE h ctx) loc f fit
    obtain ⟨q,hq,parent⟩ := follow_edge (p := p) h fit a rep cov cert (w s(u,v))
    refine has_run cert.1 h ctx outside fit q ?_ parent
    rw [guided]
    exact List.mem_flatMap.mpr ⟨p,hp,hq⟩
  | join l r il ir =>
    have other : InjectiveOnBag r.bag f := by rw [← h.1]; exact fit
    have locL : G.edgeSet ⊆ (↑l.introEdges : Set (Sym2 V)) ∪ (O ∪ ↑r.introEdges) := by
      intro i hi
      have hit := outside hi
      simp only [NiceTD.introEdges,coe_union,Set.mem_union] at hit ⊢
      tauto
    have locR : G.edgeSet ⊆ (↑r.introEdges : Set (Sym2 V)) ∪ (O ∪ ↑l.introEdges) := by
      intro i hi
      have hit := outside hi
      simp only [NiceTD.introEdges,coe_union,Set.mem_union] at hit ⊢
      tauto
    obtain ⟨p,hp,a,lc,φ,A⟩ := il h.2.2.2.1 (NiceTD.ctxValid_join_left h ctx) locL f fit
    obtain ⟨q,hq,d,rc,ψ,D⟩ := ir h.2.2.2.2 (NiceTD.ctxValid_join_right h ctx) locR f other
    obtain ⟨z,hz,parent⟩ := follow_join (p := p) (q := q) h fit a A d D lc rc cert
    refine has_run cert.1 h ctx outside fit z ?_ parent
    rw [guided]
    exact List.mem_flatMap.mpr ⟨p,hp,List.mem_flatMap.mpr ⟨q,hq,hz⟩⟩

end URMForestLift.Reduction.Cut
#print axioms URMForestLift.Reduction.Cut.has_run
#print axioms URMForestLift.Reduction.Cut.follow
