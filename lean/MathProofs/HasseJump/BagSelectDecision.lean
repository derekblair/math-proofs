import MathProofs.HasseJump.BagSelectBags

/-! # A decision and two outputs from selected cuts

A compatible tree is an existence premise. There is no requirement
that its nodes, edges or bags be given to the search.
-/

namespace HasseJump.Frontier.Exact.Corridor
open HasseTreedepth Param Finset Detour.Patch Detour.Select
open Transfer.Traversal (seek seek_spec)

variable {P : Poset} {k : ℕ} {Q : Detour.Area P.code.N → Prop}
  {vs : List (Fin P.code.N)} {F : Source P.code.N}

def Compatible (P : Poset) (k : ℕ) (Q : Detour.Area P.code.N → Prop) :=
  ∃ T : Decomposition (HasseAdj P.code.rel) k, ∀ i, Q (T.bag i)

theorem selected_cover (down : Hereditary Q) (empty : Q ∅) (fit : Compatible P k Q)
    (nd : vs.Nodup) (all : vs.toFinset = univ)
    (ok : Along (Supplies (graph P) k F Q) vs) :
    ∃ D : Decomposition (HasseAdj P.code.rel) k, Covers D (panel P vs k F) := by
  obtain ⟨T,good⟩ := fit
  have base := Detour.envelope_of_bags (G := graph P) (fun x y => (graph_iff P x y).mp) T
  obtain ⟨H,e,st,inside⟩ := base.stabilize
  obtain ⟨D,cl⟩ := rebuild e
  have add (X) (m : X ∈ Detour.Patch.bank (graph P) k F vs) : Slices.names P X ∈ panel P vs k F := by
    rw [panel,Finset.mem_sort]
    exact mem_image.mpr ⟨X,m,rfl⟩
  refine ⟨D,add ∅ (mem_insert_self _ _),?_⟩
  intro i X sub
  obtain ⟨B,c,sz,keep,inc⟩ := maximal_kept (P := Q) (graph_sym P) e st
    (fun _ h => within_bag T down empty good inside h) (cl i)
  exact add X (selected_bank (graph_sym P) down ok nd all c sz keep (sub.trans inc))

theorem selected_iff (down : Hereditary Q) (empty : Q ∅)
    (fit : treewidth (HasseAdj P.code.rel) ≤ k → Compatible P k Q)
    (nd : vs.Nodup) (all : vs.toFinset = univ)
    (ok : Along (Supplies (graph P) k F Q) vs) :
    accepts P (panel P vs k F) k = true ↔ treewidth (HasseAdj P.code.rel) ≤ k := by
  refine ⟨fun m => sound m,fun le => ?_⟩
  obtain ⟨_,cover⟩ := selected_cover down empty (fit le) nd all ok
  exact complete cover

variable {offer : ℕ → Source P.code.N}

theorem selected_joint (down : Hereditary Q) (empty : Q ∅) (fit : Compatible P k Q)
    (nd : vs.Nodup) (all : vs.toFinset = univ)
    (ok : Along (Supplies (graph P) k (offer k) Q) vs)
    (best : k = treewidth (HasseAdj P.code.rel))
    {test : Incidence.Coded.Question → Bool} (valid : Incidence.Coded.Correct test) :
    Incidence.Coded.Review.check test (P,recover P vs offer) = ((true,true),true) ∧
      (recover P vs offer).2.2.2.length = 2*P.code.N+1 := by
  obtain ⟨_,cover⟩ := selected_cover down empty fit nd all ok
  have hi : k ≤ 0 + P.code.N := by rw [best,zero_add]; exact Atoms.width_size P
  obtain ⟨le,pass⟩ := seek_spec (fun i => accepts P (panel P vs i (offer i)) i)
    P.code.N 0 k (Nat.zero_le _) hi (complete cover)
  have eq : scan P vs offer = k := le_antisymm le (best.le.trans (sound pass))
  simp only [recover,eq]
  exact checked cover best valid

end HasseJump.Frontier.Exact.Corridor
