import URMLevelFrame

namespace URMForestLift.Reduction.Cut.Census
open Finset URMSignedRank.Fiber
open Summary.Bits Summary.Bits.Program URMTreewidth
variable {V : Type} [LinearOrder V] [Fintype V] {G : SimpleGraph V}
    {t : ℕ} {td l r : NiceTD V} {M : Finset (Sym2 V)}
    {f : V → Fin (t+1)} {x y : Point (t+1)} {p q : Ranks V} {u v : V}

theorem project_book {child : NiceTD V} {g : V → Fin (t+1)}
    (same : Graph.ground M td = Graph.ground M child)
    (h : child.SubtreeValid G t) (fit : InjectiveOnBag child.bag g)
    (fr : Frame M child g x p)
    (K : Finset ℕ) (v : ℤ) (d : ℕ) (o : Option (Output.Entry (t+1)))
    (pass : ∀ s φ, Rep M child g x.1.state.2.2 s φ → IsRankCert G M s → o ≠ none)
    (step : ∀ φ, Rep M child g x.1.state.2.2 p φ → ∀ z, o = some z →
      K ⊆ liveRanks x.1.state.2.2 ∧
      ∃ η, Rep M td f (canonical z.2.2.1) p η ∧
        readRanks (canonical z.2.2.1) η = K.image (scale φ)) :
    Book (Graph.ground M td)
      (fun s => IsRankCert G M s ∧ Same (Graph.ground M child) p s)
      (fun z s => Frame M td f z s ∧ Same (Graph.ground M child) p s)
      (reduce x K v d o) := by
  rw [same]
  cases o with
  | none =>
    apply Book.empty
    rintro s ⟨cert,eq⟩
    obtain ⟨φ,rep,_⟩ := fr.relabel h fit eq
    exact pass s φ rep cert rfl
  | some z =>
    obtain ⟨φ,rep,m⟩ := fr
    obtain ⟨sub,η,parent,vals⟩ := step φ rep z rfl
    refine Book.one (p := p) ?_ (fun _ hs => hs.2)
    refine ⟨⟨η,parent,?_⟩,Same.refl _ _⟩
    change mask ((Graph.ground M td).image p) (readRanks (canonical z.2.2.1) η) =
      URMSignedRank.Fiber.project x.2 (retained (liveRanks x.1.state.2.2) K)
    rw [same,vals,← m]
    exact (erase_mask φ rep.origin sub).symm

def forgetAt (i : Fin (t+1)) (x : Point (t+1)) :=
  reduce x (Forget.remaining x.1.state.2.2 i) 0 0 (Forget.branch x.1.state.2.2 i)

theorem drop_book {g : V → Fin (t+1)} (h : (NiceTD.forgetV u td).SubtreeValid G t)
    (fit : InjectiveOnBag td.bag g) (stay : ∀ i ∈ td.bag.erase u, g i = f i)
    (a : Ready M td g x.1.state.2.2) (fr : Frame M td g x p)
    (cov : Covers td.bag g (M ∩ td.introEdges) x.1.state.2.2.2.1)
    (loc : ∀ y, s(u,y) ∈ M → s(u,y) ∈ td.introEdges) :
    Book (Graph.ground M (.forgetV u td))
      (fun s => IsRankCert G M s ∧ Same (Graph.ground M td) p s)
      (fun y s => Frame M (.forgetV u td) f y s ∧ Same (Graph.ground M td) p s)
      (forgetAt (g u) x) := by
  unfold forgetAt
  refine project_book (td := .forgetV u td) (child := td) (f := f) rfl h.2 fit fr
    (Forget.remaining x.1.state.2.2 (g u)) 0 0 (Forget.branch x.1.state.2.2 (g u)) ?_ ?_
  · intro s φ rep cert no
    obtain ⟨z,hz,_⟩ := follow_drop (f := f) (p := x.1) h fit stay a rep cov cert.1 loc
    simp [Bundle.drop,no] at hz
  · exact fun _ rep z hz => ⟨(Forget.projection _ _ hz).subset,rep.forget a fit h.1 stay hz⟩

def edgeAt (i j : Fin (t+1)) (take : Bool) (v : ℤ) (x : Point (t+1)) :=
  reduce x (Edge.remaining x.1.state.2.2 i j take) (if take then v else 0)
    (if take then 1 else 0) (Edge.branch x.1.state.2.2 i j take)

theorem edge_eq (i j : Fin (t+1)) (take : Bool) (v : ℤ) (z : Bundle (t+1)) :
    (z.levels.flatMap fun l => edgeAt i j take v (z,l)) =
      points (Bundle.insertEdge i j take take v z) := by
  cases take <;>
    simp only [edgeAt,Bundle.insertEdge,Bool.false_eq_true,if_false,if_true,List.append_nil,
      List.nil_append,Bundle.offer] <;> exact reduce_eq _ _ _ _ _

theorem edge_book (h : (NiceTD.introE u v td).SubtreeValid G t)
    (fit : InjectiveOnBag td.bag f)
    (a : Ready M td f x.1.state.2.2) (fr : Frame M td f x p)
    (cov : Covers td.bag f (M ∩ td.introEdges) x.1.state.2.2.2.1) (delta : ℤ) :
    Book (Graph.ground M (.introE u v td))
      (fun s => IsRankCert G M s ∧ Same (Graph.ground M td) p s)
      (fun y s => Frame M (.introE u v td) f y s ∧ Same (Graph.ground M td) p s)
      (edgeAt (f u) (f v) (Graph.flag M s(u,v)) delta x) := by
  unfold edgeAt
  refine project_book (td := .introE u v td) (child := td) (f := f) rfl h.2.2.2.2 fit fr
    (Edge.remaining x.1.state.2.2 (f u) (f v) (Graph.flag M s(u,v))) _ _
    (Edge.branch x.1.state.2.2 (f u) (f v) (Graph.flag M s(u,v))) ?_ ?_
  · intro s φ rep cert no
    obtain ⟨q,hq,_⟩ := follow_edge (p := x.1) h fit a rep cov cert delta
    obtain ⟨z,hz,_⟩ := offer_state _ _ _ _ hq
    rw [no] at hz
    contradiction
  · exact fun _ rep z hz => ⟨(Edge.projection _ _ _ _ hz).subset,rep.edge_values h fit a hz⟩

end URMForestLift.Reduction.Cut.Census
#print axioms URMForestLift.Reduction.Cut.Census.project_book
#print axioms URMForestLift.Reduction.Cut.Census.drop_book
#print axioms URMForestLift.Reduction.Cut.Census.edge_eq
#print axioms URMForestLift.Reduction.Cut.Census.edge_book
