import MathProofs.TomarPencil.ChartNames

/-! Read the class indices of one spread across all three squares.
The two permutations come from disjointness in U and in the extra column. -/
namespace TomarPencil.TD.Skeleton.Selection
open Finset TomarPencil.Mixed
variable {P L : Type*} [DecidableEq P] [DecidableEq L] {T : TD P L}
  {S : T.Skeleton} {U : Finset P} {D : Finset (Finset P)} {o : P}
  {Q M : S.Selection U D o} {t : L} {F : Finset (Finset L)}

variable {N : Ix → S.Selection U D o} {C : Ix → P} {A : Strip N} {R : Finset L}

namespace Strip

def Uses (A : Strip N) (arms : Bool) (R : Finset L) (k i : Ix) : Prop :=
  if arms then (A.cell k i).Lft ∈ R ∧ (A.cell k i).Rgt ∈ R else (A.cell k i).H ∈ R

theorem takes (A : Strip N) (p : S.Packing U D o F)
    (layouts : ∀ M : S.Selection U D o, Nonempty M.Layout) (r : R ∈ F)
    (arms : Bool) (k : Ix) (h : ((N k).pickup R).card = if arms then 2 else 1) :
    ∃ i, A.Uses arms R k i := by
  let B := (layouts (N k)).some
  have z := located p (A.mix k) B R r
  cases arms
  · obtain ⟨x,b⟩ := z.1 h
    obtain ⟨i,e⟩ := A.class_of (B.cell x)
    exact ⟨i,show (A.cell k i).H ∈ R from ((A.cell k i).same_class (B.cell x) e).1.symm ▸ b⟩
  obtain ⟨x,b,c⟩ := z.2 h
  obtain ⟨i,e⟩ := A.class_of (B.cell x)
  obtain ⟨_,s,t,_⟩ := (A.cell k i).same_class (B.cell x) e
  exact ⟨i,And.intro (s.symm ▸ b) (t.symm ▸ c)⟩

theorem distinct {arms : Bool} {i j k l : Ix} (r : R ∈ S.candidates)
    (a : A.Uses arms R k i) (b : A.Uses arms R l j) (n : k ≠ l) :
    A.X i ≠ A.X j ∧ A.E k i ≠ A.E l j := by
  have ne {m v : L} (u : m ∈ (N k).rows) (w : v ∈ (N l).rows) (p : m ∈ R) (q : v ∈ R) :
      ∀ V, V ∉ T.agreements m v := by
    have z : m ≠ v := fun eq => disjoint_left.mp (A.dis k l n) u (eq.symm ▸ w)
    have t := (mem_filter.mp r).2.2
      (TD.pair_iff.mpr ⟨mem_union_left _ p,mem_union_left _ q,z⟩)
    have empty := card_eq_zero.mp ((S.target_iff ((N k).subset_rows u) ((N l).subset_rows w)).mp t)
    rw [empty]
    exact fun _ => notMem_empty _
  let D := A.cell k i
  let B := A.cell l j
  have h := (mem_erase.mp (N k).quad.u).2
  cases arms
  · have d := ne D.h B.h a b
    exact ⟨fun e => d _ (agree_col h D.common D.hx (e.symm ▸ B.hx)),
      fun e => d _ (agree_col S.column D.extra D.he (e.symm ▸ B.he))⟩
  simp only [Uses,ite_true] at a b
  exact ⟨fun e => ne D.lt B.lt a.1 b.1 _ (agree_col h D.common D.lx (e.symm ▸ B.lx)),
    fun e => ne D.rt B.rt a.2 b.2 _ (agree_col S.column D.extra D.re (e.symm ▸ B.re))⟩

theorem unique_pair {i j k : Ix} (a : A.Uses true R k i) (b : A.Uses true R k j)
    (h : ((N k).pickup R).card = 2) : i = j := by
  by_contra n
  let D := A.cell k i
  let B := A.cell k j
  have sep := disjoint_left.mp (D.separates B (mt (@A.inj i j) n))
  have diff : D.Lft ≠ D.Rgt := fun e => (N k).no_agreement D.lt D.rt D.edge
    (agree_col S.column D.simple D.lc (e ▸ D.lc))
  simp only [Uses,ite_true] at a b
  have eq : ({D.Lft,D.Rgt} : Finset L) = (N k).pickup R :=
    eq_of_subset_of_card_le (insert_subset ((N k).picks a.1 ((N k).mem_rows.mp D.lt))
      (singleton_subset_iff.mpr ((N k).picks a.2 ((N k).mem_rows.mp D.rt)))) (by simp [h,diff])
  have v := (N k).picks b.1 ((N k).mem_rows.mp B.lt)
  rw [← eq] at v
  exact sep (mem_insert_of_mem v) (by simp [Corner.triple,B])

end Strip

theorem Names.route (g : Names A C) (p : S.Packing U D o F)
    (layouts : ∀ M : S.Selection U D o, Nonempty M.Layout) (r : R ∈ F) (arms : Bool)
    (count : ∀ k, ((N k).pickup R).card = if arms then 2 else 1) :
    ∃ x : Ix → Ix, (∀ k, A.Uses arms R k (x k)) ∧ Track (labelsOf g.tag) (vec x) := by
  choose x hx using fun k => A.takes p layouts r arms k (count k)
  obtain ⟨_,_,_,sub,_⟩ := p
  refine ⟨x,hx,vec_mem ?_,?_⟩
  · intro i j eq
    exact Classical.byContradiction fun n =>
      (Strip.distinct (sub r) (hx i) (hx j) n).1 (congrArg A.X eq)
  rw [chosen]
  apply vec_mem
  intro i j eq
  by_contra n
  apply (Strip.distinct (sub r) (hx i) (hx j) n).2
  change g.tag i (x i) = g.tag j (x j) at eq
  rw [← g.match_e,← g.match_e,eq]

end TomarPencil.TD.Skeleton.Selection
