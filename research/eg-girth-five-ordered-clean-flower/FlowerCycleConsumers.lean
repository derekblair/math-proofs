namespace ChartGates
open OppositeHexAtlas ChartRename
universe u
variable {V : Type u} [BEq V] [LawfulBEq V]

def NoLiteralDyadic (G : SimpleGraph V) : Prop :=
  ¬ ∃ u, ∃ w : G.Walk u u, w.IsCycle ∧ (w.length=4 ∨ w.length=8 ∨ w.length=16)

theorem numeric_closes_to_actual (G : SimpleGraph V) (F : Chart) (g : Nat→V)
    (inj : ∀ a∈F.flatten,∀ b∈F.flatten,g a=g b→a=b)
    (adj : ∀ a b, ed a b∈es F → G.Adj (g a) (g b))
    (hc : closes F=true) : ¬ NoLiteralDyadic G := by
  intro no
  obtain ⟨p,hp⟩ := closes_reflect F hc
  have hlit := witness_reflect F p hp
  obtain ⟨u,w,hcyc,hlen⟩ := literalCycle_to_walk G F p hlit g
    (fun a ha b hb h => by
      obtain ⟨x,hx⟩ := ha
      obtain ⟨y,hy⟩ := hb
      exact inj a (edge_left_mem_flat F a x hx) b (edge_left_mem_flat F b y hy) h) adj
  exact no ⟨u,w,hcyc,by simpa [hlen] using hlit.1⟩

theorem flower_forced_append_actual (G : SimpleGraph V) (hd : DegreeAtMostThree G.Adj)
    (F : Chart) (f : Nat→V) (n a b : Nat) (v : Fin n→V)
    (ha : a∈vs F) (hb : b∈vs F)
    (hf : ∀ x∈vs F,∀ y∈vs F,f x=f y→x=y)
    (hv : ∀ i j, v i=v j→i=j)
    (forbidden : ∀ x∈PentFlower.seed.head!,∀ i, f x≠v i)
    (rules : MixedFlowerRules G.Adj ((F.map (·.map f)) ++ [f a :: List.ofFn v ++ [f b]]))
    (no : NoLiteralDyadic G) (wanted : Face)
    (hstep : PentFlower.stepOK F n a b wanted=true) :
    ∃ g : Nat→V, (∀ x∈vs F,g x=f x) ∧
      wanted.map g=(f a :: List.ofFn v ++ [f b]) ∧
      (∀ x∈vs (F++[wanted]),∀ y∈vs (F++[wanted]),g x=g y→x=y) := by
  obtain ⟨q,hq,g,old,new,inj,adj⟩ := mixed_flower_append_normalized G hd F
    PentFlower.seed.head! f n a b v ha hb hf hv forbidden rules
  rcases PentFlower.step_reflect F n a b q wanted hstep hq with rfl|cl
  · refine ⟨g,old,new,?_⟩
    intro x hx y hy he
    exact inj x ((mem_dedup _ _).mp hx) y ((mem_dedup _ _).mp hy) he
  · exact (numeric_closes_to_actual G (F++[q]) g inj adj cl no).elim

theorem clean_flower_shell_obstruction_actual (G : SimpleGraph V) (hd : DegreeAtMostThree G.Adj)
    (f : Nat→V) (t : Face × Nat × Nat) (ht : t∈PentFlower.exterior)
    (n : Nat) (hn : n=3 ∨ n=4) (v : Fin n→V)
    (hf : ∀ x∈vs PentFlower.flower,∀ y∈vs PentFlower.flower,f x=f y→x=y)
    (hv : ∀ i j, v i=v j→i=j)
    (forbidden : ∀ x∈t.1,∀ i, f x≠v i)
    (rules : MixedFlowerRules G.Adj ((PentFlower.flower.map (·.map f)) ++
      [f t.2.1 :: List.ofFn v ++ [f t.2.2]])) :
    ¬ NoLiteralDyadic G := by
  have finite : PentFlower.exterior.all
      (fun t => (vs PentFlower.flower).contains t.2.1 &&
        (vs PentFlower.flower).contains t.2.2) = true := by decide
  have ep := List.all_eq_true.mp finite t ht
  simp only [Bool.and_eq_true,List.contains_iff_mem] at ep
  obtain ⟨q,hq,g,_,_,inj,adj⟩ := mixed_flower_append_normalized G hd PentFlower.flower
    t.1 f n t.2.1 t.2.2 v ep.1 ep.2 hf hv forbidden rules
  have hc := PentFlower.shell_reflect t ht q (by
    rcases hn with rfl|rfl
    · exact .inl hq
    · exact .inr hq)
  exact numeric_closes_to_actual G (PentFlower.flower++[q]) g inj adj hc

#print axioms flower_forced_append_actual
#print axioms clean_flower_shell_obstruction_actual
end ChartGates
