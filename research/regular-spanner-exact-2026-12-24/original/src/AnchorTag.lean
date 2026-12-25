import FiniteRelabel
open Finset Classical GraphClassRows WindowStructure SeedTwoHub
namespace ShapeReduction
variable {n:ℕ}
def anchorTag (G:SimpleGraph (Fin n)) [DecidableRel G.Adj] (v a b x:Fin n):Fin 7 :=
  if x=v then 0 else if x=a then 1 else if x=b then 2 else
  if x∈wing G a b then 3 else if x∈wing G b a then 4 else if x∈residual G a b then 5 else 6
def standardAnchorTag (a b r:ℕ) (x:Fin n):Fin 7 :=
  if x.val=0 then 0 else if x.val=1 then 1 else if x.val=2 then 2 else
  if x.val<3+a then 3 else if x.val<3+a+b then 4 else if x.val<3+a+b+r then 5 else 6
set_option maxHeartbeats 5000000 in
theorem anchorTag_fibers (G:SimpleGraph (Fin n)) [DecidableRel G.Adj] (v a b:Fin n)
    (hab:a≠b) (hv:G.neighborFinset v={a,b}) :
    (univ.filter (fun x=>anchorTag G v a b x=0))={v} ∧
    (univ.filter (fun x=>anchorTag G v a b x=1))={a} ∧
    (univ.filter (fun x=>anchorTag G v a b x=2))={b} ∧
    (univ.filter (fun x=>anchorTag G v a b x=3))=wing G a b ∧
    (univ.filter (fun x=>anchorTag G v a b x=4))=wing G b a ∧
    (univ.filter (fun x=>anchorTag G v a b x=5))=residual G a b ∧
    (univ.filter (fun x=>anchorTag G v a b x=6))=(common G a b).erase v := by
  have hva:G.Adj v a:=(G.mem_neighborFinset v a).mp (by rw [hv]; simp)
  have hvb:G.Adj v b:=(G.mem_neighborFinset v b).mp (by rw [hv]; simp)
  have hvA:v∉wing G a b:=fun h=>(wing_mem G a b v h).2.2.2 hvb
  have hvB:v∉wing G b a:=fun h=>(wing_mem G b a v h).2.2.2 hva
  have hvR:v∉residual G a b:=fun h=>(residual_mem G a b v h).2.2.1 hva
  have hvC:v∈common G a b:=mem_inter.mpr ⟨mem_erase.mpr ⟨hvb.ne,(G.mem_neighborFinset a v).mpr hva.symm⟩,mem_erase.mpr ⟨hva.ne,(G.mem_neighborFinset b v).mpr hvb.symm⟩⟩
  have hAC:∀ x∈wing G a b,x≠v∧x≠a∧x≠b:=by
    intro x hx
    exact ⟨fun h=>hvA (h ▸ hx),(wing_mem G a b x hx).1,(wing_mem G a b x hx).2.1⟩
  have hBC:∀ x∈wing G b a,x≠v∧x≠a∧x≠b∧x∉wing G a b:=by
    intro x hx
    obtain ⟨hxb,hxa,hb,ha⟩:=wing_mem G b a x hx
    exact ⟨fun h=>hvB (h ▸ hx),hxa,hxb,fun h=>ha (wing_mem G a b x h).2.2.1⟩
  have hRC:∀ x∈residual G a b,x≠v∧x≠a∧x≠b∧x∉wing G a b∧x∉wing G b a:=by
    intro x hx
    obtain ⟨hxa,hxb,ha,hb⟩:=residual_mem G a b x hx
    exact ⟨fun h=>hvR (h ▸ hx),hxa,hxb,fun h=>ha (wing_mem G a b x h).2.2.1,fun h=>hb (wing_mem G b a x h).2.2.1⟩
  have hCC:∀ x∈(common G a b).erase v,x≠v∧x≠a∧x≠b∧x∉wing G a b∧x∉wing G b a∧x∉residual G a b:=by
    intro x hx
    have hc: x∈common G a b:=(mem_erase.mp hx).2
    have ha:= (mem_inter.mp hc).1
    have hb:= (mem_inter.mp hc).2
    have hxa:x≠a:=(mem_erase.mp (hubNeighbors_subset G b a hb)).1
    have hxb:x≠b:=(mem_erase.mp (hubNeighbors_subset G a b ha)).1
    exact ⟨(mem_erase.mp hx).1,hxa,hxb,fun h=>(mem_sdiff.mp h).2 hb,fun h=>(mem_sdiff.mp h).2 ha,fun h=>(mem_sdiff.mp h).2 (mem_union_left _ ha)⟩
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · ext x
    rw [Finset.mem_filter,Finset.mem_singleton]
    simp only [Finset.mem_univ,true_and]
    constructor
    · intro h
      unfold anchorTag at h
      split_ifs at h <;> first | assumption | contradiction
    · rintro rfl
      simp [anchorTag]
  · ext x
    rw [Finset.mem_filter,Finset.mem_singleton]
    simp only [Finset.mem_univ,true_and]
    constructor
    · intro h
      unfold anchorTag at h
      split_ifs at h <;> first | assumption | contradiction
    · rintro rfl
      simp [anchorTag,hva.ne.symm]
  · ext x
    rw [Finset.mem_filter,Finset.mem_singleton]
    simp only [Finset.mem_univ,true_and]
    constructor
    · intro h
      unfold anchorTag at h
      split_ifs at h <;> first | assumption | contradiction
    · rintro rfl
      simp [anchorTag,hvb.ne.symm,hab.symm]
  · ext x
    rw [Finset.mem_filter]
    simp only [Finset.mem_univ,true_and]
    constructor
    · intro h
      unfold anchorTag at h
      split_ifs at h <;> first | assumption | contradiction
    · intro h
      obtain ⟨h1,h2,h3⟩:=hAC x h
      simp [anchorTag,h1,h2,h3,h]
  · ext x
    rw [Finset.mem_filter]
    simp only [Finset.mem_univ,true_and]
    constructor
    · intro h
      unfold anchorTag at h
      split_ifs at h <;> first | assumption | contradiction
    · intro h
      obtain ⟨h1,h2,h3,h4⟩:=hBC x h
      simp [anchorTag,h1,h2,h3,h4,h]
  · ext x
    rw [Finset.mem_filter]
    simp only [Finset.mem_univ,true_and]
    constructor
    · intro h
      unfold anchorTag at h
      split_ifs at h <;> first | assumption | contradiction
    · intro h
      obtain ⟨h1,h2,h3,h4,h5⟩:=hRC x h
      simp [anchorTag,h1,h2,h3,h4,h5,h]
  · ext x
    rw [Finset.mem_filter]
    simp only [Finset.mem_univ,true_and]
    constructor
    · intro h
      unfold anchorTag at h
      split_ifs at h with h1 h2 h3 h4 h5 h6
      all_goals try (norm_num at h)
      rcases outside_partition G a b x h2 h3 with hx|hx|hx|hx
      · exact (h4 hx).elim
      · exact (h5 hx).elim
      · exact mem_erase.mpr ⟨h1,hx⟩
      · exact (h6 hx).elim
    · intro h
      obtain ⟨h1,h2,h3,h4,h5,h6⟩:=hCC x h
      simp [anchorTag,h1,h2,h3,h4,h5,h6]
#print axioms anchorTag_fibers
end ShapeReduction
