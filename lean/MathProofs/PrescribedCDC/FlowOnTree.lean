import MathProofs.PrescribedCDC.ShapeLeaves
import MathProofs.PrescribedCDC.FluxSemantics

namespace MarkedTreeCut.TreeOrientation

open SimpleGraph
open scoped BigOperators
universe u v w
variable {V : Type u} {G : SimpleGraph V} [Fintype V]
variable {L : Type v} {C : Type w} [AddCommGroup C] [DecidableEq L]
variable {ht : G.IsTree} {r : V}

def relabel (m : V → L) : Branch V → Branch L
  | .leaf x => .leaf (m x)
  | .fork p q => .fork (relabel m p) (relabel m q)

def graphFlux (m : V → L) (c : V → C) (t : Branch V) : L → C :=
  ((leafList t).map fun z => pointFlux (m z) (c z)).sum

omit [Fintype V] in
theorem graphFlux_congr (m : V → L) {c d : V → C} {t : Branch V}
    (h : ∀ z ∈ leafList t, c z=d z) : graphFlux m c t = graphFlux m d t := by
  unfold graphFlux
  rw [List.map_congr_left (by intro z hz; rw [h z hz])]

omit [Fintype V] in
theorem graphFlux_fork (m : V → L) (c : V → C) (p q : Branch V) :
    graphFlux m c (.fork p q) = graphFlux m c p + graphFlux m c q := by
  simp [graphFlux,leafList,List.sum_append]

/-- Assign a color to each edge by the vertex at its far end from r.
The root of the encoded branch also carries its incoming stem. -/
def InteriorFlow (ht : G.IsTree) (r x : V) (c : V → C) : Prop :=
  (∀ z, Below ht r x z → c z ≠ 0) ∧
  ∀ z, Below ht r x z → (children ht r z).card ≠ 0 →
    c z = ∑ j ∈ children ht r z, c j

private theorem interior_leaf {x : V} (h : (children ht r x).card=0)
    {a : C} (ha : a≠0) : InteriorFlow ht r x (fun _ => a) := by
  refine ⟨fun _ _ => ha,?_⟩
  intro z hz hne
  by_cases hs : x=z
  · subst z
    exact (hne h).elim
  · obtain ⟨y,hy,_⟩ := hz.first_step hs
    rw [Finset.card_eq_zero.mp h] at hy
    exact (Finset.notMem_empty _ hy).elim

private theorem interior_fork {x y z : V} {p q : Branch V}
    (hyz : y ≠ z) (hc : ∀ i, i ∈ children ht r x ↔ i=y ∨ i=z)
    (sp : Shape ht r y p) (sq : Shape ht r z q)
    {a b : C} (hneq : a+b≠0) {c d : V → C}
    (ha : c y=a) (hb : d z=b)
    (hc' : InteriorFlow ht r y c) (hd' : InteriorFlow ht r z d) :
    ∃ e : V → C, e x=a+b ∧ InteriorFlow ht r x e ∧
      (∀ j ∈ leafList p, e j=c j) ∧ (∀ j ∈ leafList q, e j=d j) := by
  classical
  have hy : y ∈ children ht r x := (hc y).mpr (Or.inl rfl)
  have hz : z ∈ children ht r x := (hc z).mpr (Or.inr rfl)
  have hdy := ((mem_children _ _ _ _).mp hy).2
  have hdz := ((mem_children _ _ _ _).mp hz).2
  have apart (j : V) (bp : Below ht r y j) (bq : Below ht r z j) : False :=
    hyz (bp.start_eq_of_equal_depth bq (hdy.trans hdz.symm))
  let e (j : V) : C := if Below ht r y j then c j else if Below ht r z j then d j else a+b
  have eqP (j : V) (h : Below ht r y j) : e j=c j := by simp [e,h]
  have eqQ (j : V) (h : Below ht r z j) : e j=d j := by
    have hn : ¬ Below ht r y j := fun h' => apart j h' h
    simp [e,h,hn]
  have ex : e x=a+b := by
    have h1 : ¬Below ht r y x := by intro h; have h' := h.depth_le; omega
    have h2 : ¬Below ht r z x := by intro h; have h' := h.depth_le; omega
    simp [e,h1,h2]
  refine ⟨e,ex,⟨?_,?_⟩,fun i h => eqP _ (sp.leaf_iff.mp h).1,
    fun i h => eqQ _ (sq.leaf_iff.mp h).1⟩
  · intro j hj
    by_cases h : x=j
    · subst j; rw [ex]; exact hneq
    · obtain ⟨i,hi,hi'⟩ := hj.first_step h
      rcases (hc i).mp hi with rfl|rfl
      · rw [eqP _ hi']; exact hc'.1 _ hi'
      · rw [eqQ _ hi']; exact hd'.1 _ hi'
  · intro j hj hne
    by_cases h : x=j
    · subst j
      have hf : children ht r x = {y,z} := by
        ext i
        simpa using hc i
      rw [ex,hf,Finset.sum_pair hyz,eqP y (.refl y),eqQ z (.refl z),ha,hb]
    · obtain ⟨i,hi,hi'⟩ := hj.first_step h
      rcases (hc i).mp hi with rfl|rfl
      · rw [eqP _ hi',hc'.2 _ hi' hne]
        exact Finset.sum_congr rfl (fun k hk => (eqP k (.snoc hi' hk)).symm)
      · rw [eqQ _ hi',hd'.2 _ hi' hne]
        exact Finset.sum_congr rfl (fun k hk => (eqQ k (.snoc hi' hk)).symm)

/-- Assign literal edge colors to the oriented SimpleGraph subtree.
Conservation and each labeled leaf load agree with the abstract flow. -/
theorem Shape.liftFlow (m : V → L) {x : V} {t : Branch V} (h : Shape ht r x t)
    {a : C} {f : L → C} (flow : Flow (relabel m t) a f) :
    ∃ c : V → C, c x=a ∧ InteriorFlow ht r x c ∧ graphFlux m c t=f := by
  induction h generalizing a f with
  | leaf x hx =>
    have hdp := dp_complete flow
    change a≠0 ∧ f=pointFlux (m x) a at hdp
    obtain ⟨hneq,rfl⟩ := hdp
    exact ⟨fun _ => a,rfl,interior_leaf hx hneq,by simp [graphFlux,leafList]⟩
  | @fork x y z p q hyz hc hp hq ip iq =>
    have hdp := dp_complete flow
    change a≠0 ∧ ∃ b c g k, b+c=a ∧ g+k=f ∧
      fluxDP (relabel m p) b g ∧ fluxDP (relabel m q) c k at hdp
    obtain ⟨hne,b,c,g,k,rfl,rfl,hb,hc'⟩ := hdp
    obtain ⟨pcol,hpc,ipcol,hpf⟩ := ip (dp_sound hb)
    obtain ⟨qcol,hqc,iqcol,hqf⟩ := iq (dp_sound hc')
    obtain ⟨colors,hroot,hgood,hagreeP,hagreeQ⟩ :=
      interior_fork hyz hc hp hq hne hpc hqc ipcol iqcol
    refine ⟨colors,hroot,hgood,?_⟩
    rw [graphFlux_fork,graphFlux_congr m hagreeP,graphFlux_congr m hagreeQ,hpf,hqf]

end MarkedTreeCut.TreeOrientation
