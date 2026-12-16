import MathProofs.C10StrongClique.Range
import MathProofs.C10StrongClique.Cubic

/-! Shrink a hypothetical counterexample first to the first violating
edge count, then to the vertices used by those edges. Each matched
edge contributes two vertices and each other edge adds at most one. -/

namespace C10Profile
open Finset SimpleGraph C8MaxMatching

namespace Exchange

theorem support_size {V : Type} [Fintype V] {H : SimpleGraph V} [DecidableRel H.Adj]
    {k : ℕ} {c : I k ↪ V} (m : Maximum H c) :
    Fintype.card H.support ≤ H.edgeFinset.card + k := by
  classical
  let u (i : Fin k) := s(c (i,false),c (i,true))
  let F := univ.image u
  let P := univ.map c
  have sub : F ⊆ H.edgeFinset := by
    intro e he
    obtain ⟨i,_,rfl⟩ := mem_image.mp he
    exact mem_edgeFinset.mpr (H.mem_edgeSet.mpr (m.edges i))
  have fc : F.card = k := by
    have inj : Function.Injective u := by
      intro i j e
      rcases Sym2.eq_iff.mp e with a|a <;> exact congrArg Prod.fst (c.injective a.1)
    rw [show F = univ.image u from rfl,card_image_of_injective _ inj,card_univ,Fintype.card_fin]
  have pc : P.card = k*2 := by
    simp [P,I]
  let D (e : Sym2 V) := e.toFinset \ P
  let T := (H.edgeFinset \ F).biUnion D
  have out (x) (h : x ∉ P) : Out c x :=
    fun i e => h (mem_map.mpr ⟨i,mem_univ _,e.symm⟩)
  have t : T.card ≤ (H.edgeFinset \ F).card*1 := by
    apply card_biUnion_le_card_mul
    intro e
    induction e using Sym2.inductionOn with
    | _ x y =>
      intro he
      have xy := H.mem_edgeSet.mp (mem_edgeFinset.mp (mem_sdiff.mp he).1)
      have hit : x ∈ P ∨ y ∈ P := by
        by_contra! a; exact (basic m).1 _ _ xy (out _ a.1) (out _ a.2)
      apply card_le_one.mpr
      intro v hv w hw
      simp only [D,mem_sdiff,Sym2.toFinset_mk_eq,mem_insert,mem_singleton] at hv hw
      grind
  have incl : H.support.toFinset ⊆ P ∪ T := by
    intro x hx
    obtain ⟨y,xy⟩ := Set.mem_toFinset.mp hx
    by_cases px : x ∈ P
    · exact mem_union_left _ px
    have notF : s(x,y) ∉ F := by
      intro h
      obtain ⟨i,_,eq⟩ := mem_image.mp h
      rcases Sym2.eq_iff.mp eq with a|a
      · exact px (mem_map.mpr ⟨_,mem_univ _,a.1⟩)
      · exact px (mem_map.mpr ⟨_,mem_univ _,a.2⟩)
    exact mem_union_right _ (mem_biUnion.mpr ⟨s(x,y),mem_sdiff.mpr
      ⟨mem_edgeFinset.mpr (H.mem_edgeSet.mpr xy),notF⟩,
      mem_sdiff.mpr ⟨by simp [Sym2.toFinset_mk_eq],px⟩⟩)
  have b := (card_le_card incl).trans (card_union_le _ _)
  rw [Set.toFinset_card] at b
  rw [card_sdiff_of_subset sub,fc] at t
  have := card_le_card sub
  omega

end Exchange

/-- A concrete finite obstruction, with no unused vertices. -/
def Obstruction (d k : ℕ) : Prop :=
  ∃ (V : Type) (_ : Fintype V) (G H : SimpleGraph V)
    (_ : DecidableRel G.Adj) (_ : DecidableRel H.Adj) (c : Exchange.I k ↪ V),
    Exchange.Maximum H c ∧ H ≤ G ∧ StrongEdges G H ∧ Free G ∧ (∀ x, G.degree x ≤ d) ∧
    H.edgeFinset.card = target d + 1 ∧ (∀ x, ∃ y, H.Adj x y) ∧
    Fintype.card V ≤ target d + 1 + k ∧ Fintype.card V ≤ 62

theorem compress {V : Type} [Fintype V] {G H : SimpleGraph V} [DecidableRel G.Adj]
    [DecidableRel H.Adj] {d : ℕ} (lo : 4 ≤ d) (hi : d ≤ 10)
    (sub : H ≤ G) (strong : StrongEdges G H) (free : Free G) (cap : ∀ x, G.degree x ≤ d)
    (big : target d < H.edgeFinset.card) : ∃ k, window d k ∧ Obstruction d k := by
  classical
  obtain ⟨K,_,s,sz⟩ := Cubic.restrict H (show target d + 1 ≤ H.edgeFinset.card by omega)
  let A := G.induce K.support
  let B := K.induce K.support
  have inc : B ≤ A := fun _ _ h => sub (s h)
  have st : StrongEdges A B := by
    intro a b x y e f
    rcases strong (s e) (s f) with h|h|h|h|h|h|h|h
    · exact .inl (Subtype.ext h)
    · exact .inr (.inl (Subtype.ext h))
    · exact .inr (.inr (.inl (Subtype.ext h)))
    · exact .inr (.inr (.inr (.inl (Subtype.ext h))))
    · exact .inr (.inr (.inr (.inr (.inl h))))
    · exact .inr (.inr (.inr (.inr (.inr (.inl h)))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl h))))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr h))))))
  have no := free.pull A (Function.Embedding.subtype _) (fun _ _ h => h)
  have deg (v : K.support) : A.degree v ≤ d := Barrier.induced_cap cap _ v
  have count : B.edgeFinset.card = target d + 1 := K.card_edgeFinset_induce_support.trans sz
  have used (v : K.support) : ∃ w, B.Adj v w := by
    obtain ⟨y,a⟩ := v.property
    exact ⟨⟨y,_,a.symm⟩,a⟩
  obtain ⟨k,e,inj,edges,maximum⟩ := exists_maximum_indexed B
  let c : Exchange.I k ↪ K.support := ⟨fun p => e p.1 p.2,inj⟩
  have m : Exchange.Maximum B c := ⟨edges,maximum⟩
  have w := Range.necessary lo hi inc st no deg count m
  have size : Fintype.card K.support ≤ target d + 1 + k := by
    have b := Exchange.support_size m
    rw [Fintype.card_eq_nat_card,Nat.card_coe_set_eq,show B.support = Set.univ from Set.eq_univ_of_forall used,Set.ncard_univ,Nat.card_eq_fintype_card,count] at b
    exact b
  have t : target d ≤ 54 := by interval_cases d <;> decide
  have ub := w.2.2.2.1
  exact ⟨k,w,_,inferInstance,A,B,inferInstance,inferInstance,c,m,inc,st,no,deg,count,
    used,size,by omega⟩

end C10Profile
