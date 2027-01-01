import URMActiveReverse
import URMPullback

namespace URMForestLift.Reduction.Summary.Bits.Program
open Finset URMTreewidth
noncomputable section
variable {V : Type} [LinearOrder V] [Fintype V] {t : ℕ}
    {td : NiceTD V} {G : SimpleGraph V} {M : Finset (Sym2 V)}

/-- Follow a fixed matching on the original graph. At each introduction
retain only the decision prescribed by its saturated vertex set. -/
def guided (M : Finset (Sym2 V)) (w : Sym2 V → ℤ) :
    NiceTD V → (V → Fin (t+1)) → List (Bundle (t+1))
  | .leaf, _ => [Bundle.start (t+1)]
  | .introV x c, f =>
    (guided M w c f).flatMap fun p =>
      Blocks.keep (fun q : Bundle (t+1) => activity q.state (f x) = true ↔ x ∈ satVerts M)
        (Bundle.add (f x) p)
  | .forgetV x c, f =>
    let g := restore (c.bag.erase x) f x
    (guided M w c g).flatMap (Bundle.drop (g x))
  | .introE x y c, f =>
    let take := decide (s(x,y) ∈ M)
    (guided M w c f).flatMap (Bundle.insertEdge (f x) (f y) take take (w s(x,y)))
  | .join l r, f =>
    (guided M w l f).flatMap fun p => (guided M w r f).flatMap (Bundle.merge p)

/-- The only constraint needed at a cut is agreement on its current
bag. There is no filtering by names of vertices outside this piece. -/
theorem guided_eq (hm : IsMatching G M) (w : Sym2 V → ℤ)
    (h : td.SubtreeValid G t) {O : Set (Sym2 V)} (ctx : td.CtxValid G O)
    (all : G.edgeSet ⊆ (↑td.introEdges : Set (Sym2 V)) ∪ O)
    (f : V → Fin (t+1)) (fit : InjectiveOnBag td.bag f) :
    guided M w td f = Blocks.keep (Aligned M td.bag f)
      (Bundle.expand (schedule (fixedInput w M) td f)) := by
  induction td generalizing O f with
  | leaf =>
    rw [guided,schedule,Bundle.expand]
    symm
    apply Blocks.keep_all
    simp [Aligned,NiceTD.bag]
  | introV x c ih =>
    have child : InjectiveOnBag c.bag f := fun i hi j hj =>
      fit i (mem_insert_of_mem hi) j (mem_insert_of_mem hj)
    have fresh : x ∉ c.bag := fun hx => h.1 (NiceTD.bag_subset_allVerts _ hx)
    rw [guided,ih h.2.2 (NiceTD.ctxValid_introV h ctx) all f child,schedule,Bundle.expand]
    symm
    refine Blocks.pull _ _ (Aligned M c.bag f) (Aligned M (insert x c.bag) f)
      (fun _ q => activity q.state (f x) = true ↔ x ∈ satVerts M) ?_
    exact fun _ _ _ hq => align_add fit fresh hq
  | forgetV x c ih =>
    let g := restore (c.bag.erase x) f x
    have child : InjectiveOnBag c.bag g := restore_fits _ x f h.1 (NiceTD.bag_card_le h.2) fit
    have located (y) (hy : s(x,y) ∈ M) : s(x,y) ∈ c.introEdges :=
      (all (hm.1 _ hy)).resolve_right (NiceTD.forgetV_no_outside_edge h ctx y)
    simp only [guided,schedule,Bundle.expand]
    rw [ih h.2 (NiceTD.ctxValid_forgetV ctx) all g child]
    symm
    apply Blocks.unary
    intro p hp q hq
    have old := dropping_vertex h.2 hm child h.1 located hp hq
    exact align_drop child h.1 (fun i hi => if_neg (mem_erase.mp hi).1) old hq
  | introE x y c ih =>
    have here : G.edgeSet ⊆ (↑c.introEdges : Set (Sym2 V)) ∪ insert s(x,y) O := by
      intro e he
      rcases all he with localE|out
      · rcases mem_insert.mp localE with eq|old
        · exact .inr (.inl eq)
        · exact .inl old
      · exact .inr (.inr out)
    simp only [guided,schedule,Bundle.expand]
    rw [ih h.2.2.2.2 (NiceTD.ctxValid_introE h ctx) here f fit]
    symm
    exact Blocks.unary _ _ _ _ (fun _ _ _ hq => align_edge _ _ _ _ _ _ hq)
  | join l r left right =>
    have other : InjectiveOnBag r.bag f := by rw [← h.1]; exact fit
    have locL : G.edgeSet ⊆ (↑l.introEdges : Set (Sym2 V)) ∪ (O ∪ ↑r.introEdges) := by
      intro e he
      have hit := all he
      simp only [NiceTD.introEdges,coe_union,Set.mem_union] at hit ⊢
      tauto
    have locR : G.edgeSet ⊆ (↑r.introEdges : Set (Sym2 V)) ∪ (O ∪ ↑l.introEdges) := by
      intro e he
      have hit := all he
      simp only [NiceTD.introEdges,coe_union,Set.mem_union] at hit ⊢
      tauto
    rw [guided,left h.2.2.2.1 (NiceTD.ctxValid_join_left h ctx) locL f fit,
      right h.2.2.2.2 (NiceTD.ctxValid_join_right h ctx) locR f other,schedule,Bundle.expand]
    symm
    exact Blocks.binary _ _ Bundle.merge _ _ _ (fun _ _ _ _ _ hz => align_join h.1 hz)

/-- List equality, so the forced root loses no history or profile when
every vertex introduction is decided on the original graph. -/
theorem guided_root (h : td.RootValid G t) (hm : IsMatching G M) (w : Sym2 V → ℤ) :
    guided M w td (fun _ => (0 : Fin (t+1))) = fixedRuns td t w M := by
  rw [guided_eq hm w h.1 (NiceTD.ctxValid_root h) (by rw [h.2.2]; exact Set.subset_union_left)
    _ (root_fits h)]
  apply Blocks.keep_all
  rw [h.2.1]
  simp [Aligned]

end
end URMForestLift.Reduction.Summary.Bits.Program
#print axioms URMForestLift.Reduction.Summary.Bits.Program.guided_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.guided_root
