import MathProofs.HasseJump.BagCompletionTape

/-! # A pivot from any family of bags realizing a decomposition

One may forget the tree edges before extraction. Adjacency in the
auxiliary graph means co-occurrence, including the diagonal. No
maximality among graphs of the given width is needed.
-/

namespace HasseJump.Frontier.Profile
open Finset HasseTreedepth Exact.Completion

variable {V : Type} {G : V → V → Prop} {k : ℕ} (T : Decomposition G k)

def together (u v : V) : Prop := ∃ i, u ∈ T.bag i ∧ v ∈ T.bag i

private theorem under {i j l : T.Node} (a : Anc T.forest.parent i j)
    (b : Anc T.forest.parent i l) (le : T.forest.depth l ≤ T.forest.depth j) :
    Anc T.forest.parent j l := by
  rcases common_path a b with y | n
  · exact y
  rcases ancestor_depth T.forest n with eq | lt
  · rw [eq]
    exact .refl
  exact (le.not_gt lt).elim

variable {B C : Finset V}

theorem clique_bag (cl : CliqueOn (together T) B) (ne : B.Nonempty) :
    ∃ i, B ⊆ T.bag i := by
  obtain ⟨u,hu,maximal⟩ := exists_max_image B (fun x => T.forest.depth (T.home x)) ne
  refine ⟨T.home u,fun v hv => ?_⟩
  obtain ⟨i,a,b⟩ := cl u hu v hv
  exact T.connected i _ v b (T.above i u a)
    (under T (T.above i u a) (T.above i v b) (maximal v hv))

theorem clique_bound (cl : CliqueOn (together T) B) : B.card ≤ k+1 := by
  rcases B.eq_empty_or_nonempty with eq | ne
  · rw [eq,card_empty]
    exact Nat.zero_le _
  obtain ⟨i,sub⟩ := clique_bag T cl ne
  exact (card_le_card sub).trans (T.small i)

/-- If a connected set meets a descendant bag and has a home no
deeper than the cut, some member occurs in the cut bag. -/
private theorem crosses (con : ConnectedSet G C) {x t : V} {i j : T.Node}
    (mx : x ∈ C) (mt : t ∈ C) (a : x ∈ T.bag i) (ij : Anc T.forest.parent i j)
    (le : T.forest.depth (T.home t) ≤ T.forest.depth j) :
    ∃ z ∈ C, z ∈ T.bag j := by
  by_contra none
  have pushUp {v : V} {l : T.Node} (mv : v ∈ C) (atL : v ∈ T.bag l)
      (lj : Anc T.forest.parent l j) : Anc T.forest.parent (T.home v) j := by
    rcases common_path (T.above _ _ atL) lj with up | down
    · exact up
    exact False.elim (none ⟨v,mv,T.connected _ _ _ atL lj down⟩)
  have tj : Anc T.forest.parent (T.home t) j := by
    refine con (fun v => Anc T.forest.parent (T.home v) j) ⟨x,mx,pushUp mx a ij⟩ ?_ t mt
    intro u _ v mv uj e
    rcases e with e | e
    · obtain ⟨l,lu,lv⟩ := T.edge u v e
      exact pushUp mv lv ((T.above _ _ lu).trans uj)
    obtain ⟨l,lv,lu⟩ := T.edge v u e
    exact pushUp mv lv ((T.above _ _ lu).trans uj)
  rcases ancestor_depth T.forest tj with eq | lt
  · exact none ⟨t,mt,eq ▸ T.occurs t⟩
  exact le.not_gt lt

variable [DecidableEq V]

theorem pivot (con : ConnectedSet G C) (ne : C.Nonempty)
    (cl : CliqueOn (together T) B) (touch : ∀ b ∈ B, ∃ x ∈ C, G x b) :
    ∃ z ∈ C, CliqueOn (together T) (insert z B) := by
  obtain ⟨t,mt,low⟩ := exists_min_image C (fun x => T.forest.depth (T.home x)) ne
  have up : ∀ x ∈ C, Anc T.forest.parent (T.home x) (T.home t) := by
    refine con (fun x => Anc T.forest.parent (T.home x) (T.home t)) ⟨t,mt,.refl⟩ ?_
    intro u _ v mv ut e
    rcases e with e | e
    · obtain ⟨i,a,b⟩ := T.edge u v e
      exact under T (T.above _ _ b) ((T.above _ _ a).trans ut) (low v mv)
    obtain ⟨i,b,a⟩ := T.edge v u e
    exact under T (T.above _ _ b) ((T.above _ _ a).trans ut) (low v mv)
  obtain ⟨u,mu,deep⟩ := exists_max_image (insert t B) (fun x => T.forest.depth (T.home x))
    (insert_nonempty _ _)
  have all : B ⊆ T.bag (T.home u) := by
    intro v mv
    have le := deep v (mem_insert_of_mem mv)
    rcases mem_insert.mp mu with eq | m
    · obtain ⟨x,mx,e⟩ := touch v mv
      obtain ⟨i,a,b⟩ := T.edge x v e
      have iu : Anc T.forest.parent i (T.home u) := by
        rw [eq]
        exact (T.above _ _ a).trans (up x mx)
      exact T.connected _ _ _ b iu (under T iu (T.above _ _ b) le)
    obtain ⟨i,a,b⟩ := cl u m v mv
    exact T.connected _ _ _ b (T.above _ _ a)
      (under T (T.above _ _ a) (T.above _ _ b) le)
  have hit : ∃ z ∈ C, z ∈ T.bag (T.home u) := by
    rcases mem_insert.mp mu with eq | m
    · rw [eq]
      exact ⟨t,mt,T.occurs t⟩
    obtain ⟨x,mx,e⟩ := touch u m
    obtain ⟨i,a,b⟩ := T.edge x u e
    exact crosses T con mx mt a (T.above _ _ b) (deep t (mem_insert_self _ _))
  obtain ⟨z,mz,hz⟩ := hit
  have sub := insert_subset hz all
  exact ⟨z,mz,fun _ a _ b => ⟨T.home u,sub a,sub b⟩⟩

end HasseJump.Frontier.Profile
