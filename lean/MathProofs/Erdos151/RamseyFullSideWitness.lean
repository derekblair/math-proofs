import MathProofs.Erdos151.RamseyFive129Limits

/-! Two missed blanks and two private vertices are independent.
Adjoining these four to any independent subset of the remaining
three vertices would leave independence cap one on a triangle-free triple. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.FullSide

private theorem remove_pair {X : Type*} {A : SimpleGraph X} {U V : Finset X}
    {k : ℕ} {x y : X} (h : Thin A U (k+2)) (sub : V ⊆ U)
    (i : x ∈ U) (j : y ∈ U) (ne : x ≠ y) (miss : ¬ A.Adj x y)
    (left : x ∉ V) (right : y ∉ V) (away : ∀ z ∈ V, ¬ A.Adj x z ∧ ¬ A.Adj y z) :
    Thin A V k := by
  refine ⟨(h.restrict sub).tf,?_⟩
  intro I inc ind
  have first := ind.insert_of (b := y) fun z m => (away z (inc m)).2
  have both : Independent A (insert x (insert y I)) := by
    apply first.insert_of
    intro z m
    rcases mem_insert.mp m with rfl|u
    · exact miss
    exact (away z (inc u)).1
  have cap := h.cap _ (insert_subset i (insert_subset j (inc.trans sub))) both
  have out : x ∉ insert y I := fun m =>
    (mem_insert.mp m).elim ne (fun v => left (inc v))
  rw [card_insert_of_notMem out,card_insert_of_notMem (show y ∉ I from
    fun m => right (inc m))] at cap
  omega

theorem witness {A : SimpleGraph Point} {D P Q R : Finset Point}
    (cap : Thin A (D ∪ P ∪ Q ∪ R) 5)
    (dp : Disjoint D P) (dq : Disjoint D Q) (dr : Disjoint D R)
    (pq : Disjoint P Q) (pr : Disjoint P R) (qr : Disjoint Q R)
    (ip : Independent A P) (iq : Independent A Q) {x y a b c d e : Point}
    (u : x ∈ D) (v : y ∈ D) (ne : x ≠ y) (na : ¬ A.Adj x y)
    (ia : a ∈ P) (ib : b ∈ Q) (ic : c ∈ P) (id' : d ∈ Q) (ie : e ∈ R)
    (ac : a ≠ c) (bd : b ≠ d)
    (away : ∀ z ∈ ({a,b,c,d,e} : Finset Point), ¬ A.Adj x z ∧ ¬ A.Adj y z)
    (ab : ¬ A.Adj a b) (cb : ¬ A.Adj c b) (da : ¬ A.Adj d a)
    (ea : ¬ A.Adj e a) (eb : ¬ A.Adj e b) : False := by
  let V : Finset Point := {a,b,c,d,e}
  have inside : V ⊆ P ∪ Q ∪ R := by
    intro z m
    simp only [V,mem_insert,mem_singleton] at m
    rcases m with rfl|rfl|rfl|rfl|rfl
    · exact mem_union_left _ (mem_union_left _ ia)
    · exact mem_union_left _ (mem_union_right _ ib)
    · exact mem_union_left _ (mem_union_left _ ic)
    · exact mem_union_left _ (mem_union_right _ id')
    exact mem_union_right _ ie
  have out : Disjoint D V :=
    (disjoint_union_right.mpr ⟨disjoint_union_right.mpr ⟨dp,dq⟩,dr⟩).mono_right inside
  have part : D ∪ V ⊆ D ∪ P ∪ Q ∪ R := by
    rw [union_assoc D P Q,union_assoc D (P ∪ Q) R]
    exact union_subset_union (fun _ m => m) inside
  have five : Thin A V 3 := remove_pair (k := 3) (cap.restrict part)
    (show V ⊆ D ∪ V from fun _ m => mem_union_right _ m)
    (mem_union_left _ u) (mem_union_left _ v) ne na
    (disjoint_left.mp out u) (disjoint_left.mp out v) away
  have apart {S T : Finset Point} {r s : Point} (h : Disjoint S T)
      (i : r ∈ S) (j : s ∈ T) : r ≠ s :=
    fun eq => disjoint_left.mp h i (eq.symm ▸ j)
  let W : Finset Point := {c,d,e}
  have sub : W ⊆ V := fun _ m => mem_insert_of_mem (mem_insert_of_mem m)
  have one : Thin A W 1 := by
    refine remove_pair (k := 1) (x := a) (y := b) five sub (mem_insert_self _ _)
      (mem_insert_of_mem (mem_insert_self _ _)) (apart pq ia ib) ab ?_ ?_ ?_
    · simp [W,ac,apart pq ia id',apart pr ia ie]
    · simp [W,apart pq.symm ib ic,bd,apart qr ib ie]
    intro z m
    simp only [W,mem_insert,mem_singleton] at m
    rcases m with rfl|rfl|rfl
    · exact ⟨ip ia ic,fun f => cb f.symm⟩
    · exact ⟨fun f => da f.symm,iq ib id'⟩
    exact ⟨fun f => ea f.symm,fun f => eb f.symm⟩
  have bound := (edge_bounds 1 (by decide) one).1
  have size : W.card = 3 := by simp [W,apart pq ic id',apart pr ic ie,apart qr id' ie]
  change W.card < 3 at bound
  omega

end Erdos151.MarkSums.FullSide
