import MathProofs.Erdos151.Balance

/-! A counterexample can be completed on the specified vertex set. The
nonneighbors of a root inherit a smaller independence bound. Their labels
are the sets of neighbors they have in common with the root. -/

noncomputable section
open Finset
open scoped Classical
namespace Erdos151

variable {V : Type*} {G : SimpleGraph V} {S T I : Finset V} {k : ℕ} {v w x y : V}

structure Thin (G : SimpleGraph V) (S : Finset V) (k : ℕ) : Prop where
  tf : TriangleFreeOn G S
  cap : ∀ I ⊆ S, Independent G I → I.card ≤ k

structure Saturated (G : SimpleGraph V) (S : Finset V) (k : ℕ) : Prop extends Thin G S k where
  cover : ∀ ⦃x y⦄, x ∈ S → y ∈ S → x ≠ y → ¬ G.Adj x y → ∃ z ∈ S, G.Adj x z ∧ G.Adj y z

theorem Thin.restrict (h : Thin G S k) (sub : T ⊆ S) : Thin G T k :=
  ⟨fun _ _ _ a b c => h.tf (sub a) (sub b) (sub c),
    fun _ s => h.cap _ (s.trans sub)⟩

theorem Thin.deg (h : Thin G S k) (m : v ∈ S) : (neighborsIn G S v).card ≤ k :=
  h.cap _ (filter_subset _ _) (neighbors_independent h.tf m)

/-- Complete a graph while leaving the neighborhoods of Z fixed. -/
theorem Thin.saturate_away [Fintype V] (h : Thin G S k) (Z : Finset V) :
    ∃ H, G ≤ H ∧ Thin H S k ∧ (∀ i ∈ Z, neighborsIn H S i = neighborsIn G S i) ∧
      ∀ ⦃x y⦄, x ∈ S → y ∈ S → x ∉ Z → y ∉ Z → x ≠ y → ¬ H.Adj x y →
        ∃ z ∈ S, H.Adj x z ∧ H.Adj y z := by
  obtain ⟨H,sub,maxi⟩ := exists_maximal_ge_of_wellFoundedGT
    (fun H : SimpleGraph V => TriangleFreeOn H S ∧
      ∀ i ∈ Z, neighborsIn H S i = neighborsIn G S i) G ⟨h.tf,fun _ _ => rfl⟩
  refine ⟨H,sub,⟨maxi.1.1,fun I i m => h.cap I i (m.subgraph sub)⟩,maxi.1.2,?_⟩
  intro a b ha hb za zb ab no
  by_contra fail
  let B : SimpleGraph V := {
    Adj i j := H.Adj i j ∨ (i = a ∧ j = b) ∨ (i = b ∧ j = a)
    symm := ⟨fun _ _ e => e.imp SimpleGraph.Adj.symm
      (fun e => e.elim (fun p => .inr p.symm) (fun p => .inl p.symm))⟩
    loopless := ⟨fun i e => by
      change H.Adj i i ∨ _ at e
      rcases e with m | ⟨r,s⟩ | ⟨r,s⟩
      · exact m.ne rfl
      · exact ab (r.symm.trans s)
      · exact ab (s.symm.trans r)⟩ }
  have cut {i j u : V} (m : u ∈ S) (e : B.Adj i j)
      (f : B.Adj i u) (g : B.Adj j u) : H.Adj i j := by
    rcases e with ok | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ok
    · have n := f.ne
      have o := g.ne
      rcases f with r|r|r <;> rcases g with s|s|s
      · exact (fail ⟨_,m,r,s⟩).elim
      all_goals grind
    · have n := f.ne
      have o := g.ne
      rcases f with r|r|r <;> rcases g with s|s|s
      · exact (fail ⟨_,m,s,r⟩).elim
      all_goals grind
  have ok : TriangleFreeOn B S := fun _ _ _ i j u ij iu ju =>
    maxi.1.1 i j u (cut u ij iu ju) (cut j iu ij ju.symm) (cut i ju ij.symm iu.symm)
  have le : H ≤ B := fun _ _ e => .inl e
  have fixed (i) (t : i ∈ Z) : neighborsIn B S i = neighborsIn G S i := by
    rw [← maxi.1.2 i t]
    ext j
    rw [mem_neighbors,mem_neighbors]
    refine and_congr_right fun _ => ⟨?_,fun e => le e⟩
    rintro (e|⟨rfl,_⟩|⟨rfl,_⟩)
    · exact e
    · exact (za t).elim
    · exact (zb t).elim
  exact no (maxi.2 ⟨ok,fixed⟩ le (show B.Adj a b from .inr (.inl ⟨rfl,rfl⟩)))

theorem Thin.saturate_ext [Fintype V] (h : Thin G S k) : ∃ H, G ≤ H ∧ Saturated H S k := by
  obtain ⟨H,i,t,_,c⟩ := h.saturate_away ∅
  exact ⟨H,i,⟨t,fun _ _ a b => c a b (notMem_empty _) (notMem_empty _)⟩⟩

theorem Thin.saturate [Fintype V] (h : Thin G S k) : ∃ H, Saturated H S k := by
  obtain ⟨H,_,s⟩ := h.saturate_ext
  exact ⟨H,s⟩

theorem ramsey_of_saturated [Fintype V] {n : ℕ}
    (rule : ∀ (F : SimpleGraph V) (U : Finset V), U.card = n → Saturated F U k → False) :
    RamseyOn S n (k + 1) := by
  intro A tf U sub size
  by_contra no
  have h : Thin A U k := by
    refine ⟨fun _ _ _ i j r => tf (sub i) (sub j) (sub r),?_⟩
    intro J j ind
    by_contra! big
    obtain ⟨I,i,sz⟩ := exists_subset_card_eq big
    exact no ⟨I,i.trans j,sz,ind.subset i⟩
  obtain ⟨F,sat⟩ := h.saturate
  exact rule F U size sat

def dual (G : SimpleGraph V) (S : Finset V) (v : V) := S \ insert v (neighborsIn G S v)

def label (G : SimpleGraph V) (S : Finset V) (v x : V) :=
  neighborsIn G (neighborsIn G S v) x

theorem mem_dual : x ∈ dual G S v ↔ x ∈ S ∧ x ≠ v ∧ ¬ G.Adj v x := by
  simp only [dual,mem_sdiff,mem_insert,mem_neighbors]
  tauto

theorem mem_label : y ∈ label G S v x ↔ y ∈ S ∧ G.Adj v y ∧ G.Adj x y := by
  simp [label,mem_neighbors,and_assoc]

theorem label_symm (G : SimpleGraph V) (S : Finset V) (v x : V) :
    label G S v x = label G S x v := by
  ext
  simp only [mem_label,and_comm]

theorem dual_size (m : v ∈ S) :
    (dual G S v).card + (neighborsIn G S v).card + 1 = S.card := by
  have sub := insert_subset m (show neighborsIn G S v ⊆ S from filter_subset _ _)
  have out : v ∉ neighborsIn G S v := fun u => (mem_neighbors.mp u).2.ne rfl
  have eq := card_le_card sub
  unfold dual
  rw [card_sdiff_of_subset sub,card_insert_of_notMem out]
  rw [card_insert_of_notMem out] at eq
  omega

theorem Thin.away (h : Thin G S (k + 1)) (m : v ∈ S) : Thin G (dual G S v) k := by
  refine ⟨(h.restrict (show dual G S v ⊆ S from sdiff_subset)).tf,?_⟩
  intro J j f
  have sub : J ⊆ S := j.trans sdiff_subset
  have out : v ∉ J := fun a => (mem_dual.mp (j a)).2.1 rfl
  have n := h.cap _ (insert_subset m sub)
    (f.insert_of fun _ a => (mem_dual.mp (j a)).2.2)
  rw [card_insert_of_notMem out] at n
  omega

theorem Thin.substitute (h : Thin G S k) (m : v ∈ S)
    (i : I ⊆ dual G S v) (ind : Independent G I)
    (l : ∀ x ∈ I, label G S v x ⊆ T) :
    I.card + (neighborsIn G S v).card ≤ k + T.card := by
  let P := neighborsIn G S v \ T
  have sub : P ⊆ neighborsIn G S v := sdiff_subset
  have pi := (neighbors_independent h.tf m).subset sub
  have dis : Disjoint I P := disjoint_left.mpr fun _ a b =>
    (mem_dual.mp (i a)).2.2 (mem_neighbors.mp (sub b)).2
  have out {x y} (a : x ∈ I) (b : y ∈ P) (e : G.Adj x y) : False :=
    (mem_sdiff.mp b).2 (l x a (mem_neighbors.mpr ⟨sub b,e⟩))
  have both : Independent G (I ∪ P) := by
    intro x y hx hy e
    rcases mem_union.mp hx with a|a <;> rcases mem_union.mp hy with b|b
    · exact ind a b e
    · exact out a b e
    · exact out b a e.symm
    · exact pi a b e
  have n := h.cap _ (union_subset (i.trans sdiff_subset)
    (sub.trans (filter_subset _ _))) both
  rw [card_union_of_disjoint dis] at n
  have c := card_sdiff_add_card_inter (neighborsIn G S v) T
  have r : (neighborsIn G S v ∩ T).card ≤ T.card := card_le_card inter_subset_right
  unfold P at n
  omega

theorem Saturated.label_nonempty (h : Saturated G S k) (m : v ∈ S)
    (i : x ∈ dual G S v) : (label G S v x).Nonempty := by
  obtain ⟨a,b,c⟩ := mem_dual.mp i
  obtain ⟨y,t,u,w⟩ := h.cover m a b.symm c
  exact ⟨y,mem_label.mpr ⟨t,u,w⟩⟩

theorem Thin.row (h : Thin G S k) (m : v ∈ S) (u : w ∈ neighborsIn G S v) :
    neighborsIn G (dual G S v) w = (neighborsIn G S w).erase v := by
  obtain ⟨mw,vw⟩ := mem_neighbors.mp u
  ext x
  simp only [mem_neighbors,mem_erase,mem_dual]
  have a : x ∈ S → G.Adj w x → ¬ G.Adj v x :=
    fun mx e => h.tf mw m mx vw.symm e
  tauto

theorem Thin.row_size (h : Thin G S k) (m : v ∈ S) (u : w ∈ neighborsIn G S v) :
    (neighborsIn G (dual G S v) w).card + 1 = (neighborsIn G S w).card := by
  have a : v ∈ neighborsIn G S w := mem_neighbors.mpr ⟨m,(mem_neighbors.mp u).2.symm⟩
  rw [h.row m u,card_erase_of_mem a]
  have p := card_pos.mpr ⟨_,a⟩
  omega

theorem Thin.distinct_labels (h : Thin G S k) (i : x ∈ S) (j : y ∈ S) (e : G.Adj x y)
    (v : V) : Disjoint (label G S v x) (label G S v y) := by
  apply disjoint_left.mpr
  intro z u w
  obtain ⟨mz,_,xz⟩ := mem_label.mp u
  exact h.tf i j mz e xz (mem_label.mp w).2.2

end Erdos151
