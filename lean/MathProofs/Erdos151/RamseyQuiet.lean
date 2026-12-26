import MathProofs.Erdos151.RamseyActiveBasic

/-! Prescribe a vertex with no red spokes. Begin with its neighborhood
and an exceptional set whose internal edges are all lone. Then insert
vertices with at most seven nonlone neighbors, in any order. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.ActiveCuts

variable {V : Type*} {G : SimpleGraph V} {S T R : Finset V} {x w : V}

theorem live_mono (G : SimpleGraph V) (w : V) (s : S ⊆ R) :
    liveLink G S w ⊆ liveLink G R w := by
  intro z a
  obtain ⟨i,j⟩ := mem_sdiff.mp a
  exact mem_sdiff.mpr ⟨filter_subset_filter _ s i,fun b =>
    j (mem_filter.mpr ⟨(mem_neighbors.mp i).1,(mem_filter.mp b).2⟩)⟩

variable [Fintype V]

def Quiet (G : SimpleGraph V) (S : Finset V) (x : V) : Prop :=
  ∃ A B, GoodOn (inside G S) univ A B ∧ ∀ y, ¬ A.Adj x y

theorem Quiet.on_set (p : Quiet G S x) :
    ∃ A B, GoodOn G S A B ∧ ∀ y, ¬ A.Adj x y := by
  obtain ⟨A,B,c,no⟩ := p
  exact ⟨A,B,⟨c.red.trans inside_le,c.blue.trans inside_le,
    fun _ _ _ _ _ _ => c.redFree (mem_univ _) (mem_univ _) (mem_univ _),
    fun _ _ _ _ _ _ => c.blueFree (mem_univ _) (mem_univ _) (mem_univ _),
    fun _ _ i j e => c.cover (mem_univ _) (mem_univ _) ⟨e,i,j⟩,
    fun _ _ _ _ => c.disjoint (mem_univ _) (mem_univ _)⟩,no⟩

/-- The edges inside the neighborhood are red. Every other edge of
the initial set is blue. A blue triangle would use two vertices of T. -/
theorem quiet_start (hk : G.CliqueFree 4)
    (sep : ∀ ⦃a b⦄, a ∈ T → b ∈ T → G.Adj a b → Lone G a b) (R : Finset V) (x : V) :
    Quiet G (T ∪ neighborsIn G R x) x := by
  let N := neighborsIn G R x
  let H := inside G (T ∪ N)
  let A := inside G N
  let B : SimpleGraph V := {
    Adj a b := H.Adj a b ∧ ¬ A.Adj a b
    symm := ⟨fun _ _ h => ⟨h.1.symm,fun g => h.2 g.symm⟩⟩
    loopless := ⟨fun _ h => h.1.ne rfl⟩ }
  have cover {a b} (e : B.Adj a b) : a ∈ T ∨ b ∈ T := by
    by_cases i : a ∈ T
    · exact .inl i
    by_cases j : b ∈ T
    · exact .inr j
    exact (e.2 ⟨e.1.1,(mem_union.mp e.1.2.1).resolve_left i,
      (mem_union.mp e.1.2.2).resolve_left j⟩).elim
  have le : B ≤ G := fun _ _ e => e.1.1
  have impossible {a b d} (i : a ∈ T) (j : b ∈ T)
      (ab : B.Adj a b) (ad : B.Adj a d) (bd : B.Adj b d) : False :=
    (sep i j (le ab)).2 ⟨d,le ad,le bd⟩
  refine ⟨A,B,⟨fun _ _ g => ⟨g.1,mem_union_right _ g.2.1,mem_union_right _ g.2.2⟩,
    fun _ _ g => g.1,?_,?_,fun _ _ _ _ g => or_iff_not_imp_left.mpr fun h => ⟨g,h⟩,
    fun _ _ _ _ a b => b.2 a⟩,fun _ e => (mem_neighbors.mp e.2.1).2.ne rfl⟩
  · intro a b d _ _ _ ab ad bd
    exact (neighborhood_free G hk R x).1 ab.2.1 ab.2.2 ad.2.2 ab.1 ad.1 bd.1
  intro a b d _ _ _ ab ad bd
  rcases cover ab with i|j
  · rcases cover bd with j|k
    · exact impossible i j ab ad bd
    exact impossible i k ad ab bd.symm
  rcases cover ad with i|k
  · exact impossible i j ab ad bd
  exact impossible j k bd ab.symm ad.symm

def QuietAt (G : SimpleGraph V) (S Z : Finset V) : Prop :=
  ∃ A B, GoodOn (inside G S) univ A B ∧ ∀ x ∈ Z, ∀ y, ¬ A.Adj x y

variable {Z : Finset V}

theorem QuietAt.extend (p : QuietAt G S Z) (hk : G.CliqueFree 4)
    (out : w ∉ S) (u : Z ⊆ S) (miss : ∀ x ∈ Z, ¬ G.Adj x w)
    (small : (liveLink G S w).card ≤ 7) : QuietAt G (insert w S) Z := by
  obtain ⟨A,B,c,no⟩ := p
  have sub : liveLink G S w ⊆ neighborsIn G S w := sdiff_subset
  have tf : TriangleFreeOn G (liveLink G S w) := fun _ _ _ i j k =>
    (neighborhood_free G hk S w).1 (sub i) (sub j) (sub k)
  have a := c.red.trans inside_le
  have b := c.blue.trans inside_le
  obtain ⟨I,i,j⟩ := link_split small tf a b (fun _ _ => c.disjoint (mem_univ _) (mem_univ _))
  let H := inside G (insert w S)
  have off : inside G S ≤ inside H (univ.erase w) := by
    rintro v z ⟨e,m,n⟩
    exact ⟨⟨e,mem_insert_of_mem m,mem_insert_of_mem n⟩,
      mem_erase.mpr ⟨fun h => out (h ▸ m),mem_univ _⟩,
      mem_erase.mpr ⟨fun h => out (h ▸ n),mem_univ _⟩⟩
  have ra := c.red.trans off
  have rb := c.blue.trans off
  let C := spokes H A w I
  let D := spokes H B w (neighborsIn G S w \ I)
  have ca : C ≤ H := spokes_le (ra.trans inside_le)
  have db : D ≤ H := spokes_le (rb.trans inside_le)
  have paint {z} (e : H.Adj w z) : C.Adj w z ∨ D.Adj w z := by
    by_cases t : z ∈ I
    · exact .inl (.inr ⟨e,.inl ⟨rfl,t⟩⟩)
    have m := (mem_insert.mp e.2.2).resolve_left e.ne.symm
    exact .inr (.inr ⟨e,.inl ⟨rfl,mem_sdiff.mpr ⟨mem_neighbors.mpr ⟨m,e.1⟩,t⟩⟩⟩)
  have unique {z} (f : C.Adj w z) (g : D.Adj w z) : False :=
    (mem_sdiff.mp (spokes_at rb g).2).2 (spokes_at ra f).2
  refine ⟨C,D,⟨ca,db,spokes_free ra c.redFree i,
    spokes_free rb c.blueFree (live_independent b j),?_,?_⟩,?_⟩
  · intro v z hv hz e
    by_cases l : v = w
    · subst v; exact paint e
    by_cases r : z = w
    · subst z; exact (paint e.symm).imp SimpleGraph.Adj.symm SimpleGraph.Adj.symm
    exact (c.cover hv hz ⟨e.1,(mem_insert.mp e.2.1).resolve_left l,
      (mem_insert.mp e.2.2).resolve_left r⟩).imp Or.inl Or.inl
  · intro v z hv hz f g
    by_cases l : v = w
    · subst v; exact unique f g
    by_cases r : z = w
    · subst z; exact unique f.symm g.symm
    exact c.disjoint hv hz (spokes_away l r f) (spokes_away l r g)
  intro v i z f
  have ne : v ≠ w := fun h => out (h ▸ u i)
  have nz : z ≠ w := by rintro rfl; exact miss v i (ca f).1
  exact no v i z (spokes_away ne nz f)

theorem Quiet.extend (p : Quiet G S x) (hk : G.CliqueFree 4)
    (out : w ∉ S) (u : x ∈ S) (miss : ¬ G.Adj x w)
    (small : (liveLink G S w).card ≤ 7) : Quiet G (insert w S) x := by
  obtain ⟨A,B,h,no⟩ := p
  have a : QuietAt G S {x} := ⟨A,B,h,fun v i => by rw [mem_singleton.mp i]; exact no⟩
  obtain ⟨C,D,c,n⟩ := a.extend hk out (singleton_subset_iff.mpr u)
    (fun v i => by rw [mem_singleton.mp i]; exact miss) small
  exact ⟨C,D,c,n x (mem_singleton_self _)⟩

theorem QuietAt.grow (hk : G.CliqueFree 4) {P : Finset V}
    (start : QuietAt G P Z) (u : Z ⊆ P) (inc : P ⊆ R)
    (seen : ∀ x ∈ Z, neighborsIn G R x ⊆ P)
    (low : ∀ w ∈ R, w ∉ P → (liveLink G R w).card ≤ 7) : QuietAt G R Z := by
  have grow (U : Finset V) (i : U ⊆ R \ P) : QuietAt G (U ∪ P) Z := by
    induction U using Finset.induction_on with
    | empty =>
      rw [empty_union]
      exact start
    | @insert w U out ih =>
      have a := i (mem_insert_self _ _)
      obtain ⟨m,n⟩ := mem_sdiff.mp a
      have t : U ⊆ R \ P := (subset_insert _ _).trans i
      have j : U ∪ P ⊆ R := union_subset (t.trans sdiff_subset) inc
      have nw : w ∉ U ∪ P := fun p => (mem_union.mp p).elim out n
      have no (v) (b : v ∈ Z) : ¬ G.Adj v w :=
        fun e => n (seen v b (mem_neighbors.mpr ⟨m,e⟩))
      rw [insert_union]
      exact (ih t).extend hk nw (u.trans subset_union_right) no
        ((card_le_card (live_mono G w j)).trans (low w m n))
  have eq : R \ P ∪ P = R := sdiff_union_of_subset inc
  rw [← eq]
  exact grow _ (Subset.refl _)

theorem quiet_color (hk : G.CliqueFree 4) (u : x ∈ T) (s : T ⊆ R)
    (sep : ∀ ⦃a b⦄, a ∈ T → b ∈ T → G.Adj a b → Lone G a b)
    (low : ∀ w ∈ R, w ∉ T → (liveLink G R w).card ≤ 7) : Quiet G R x := by
  obtain ⟨A,B,c,no⟩ := quiet_start hk sep R x
  have start : QuietAt G (T ∪ neighborsIn G R x) {x} :=
    ⟨A,B,c,fun v i => by rw [mem_singleton.mp i]; exact no⟩
  obtain ⟨C,D,h,none⟩ := start.grow hk (singleton_subset_iff.mpr (mem_union_left _ u))
    (union_subset s (filter_subset _ _))
    (fun v i => by rw [mem_singleton.mp i]; exact subset_union_right)
    (fun w i j => low w i fun m => j (mem_union_left _ m))
  exact ⟨C,D,h,none x (mem_singleton_self _)⟩

end Erdos151.ActiveCuts
