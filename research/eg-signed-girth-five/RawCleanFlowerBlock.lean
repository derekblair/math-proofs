namespace ChartGates
open OppositeHexAtlas
universe u v
variable {V : Type u} {I : Type v} [BEq V] [LawfulBEq V]

theorem filter_edge_count_exact (F : Chart) (f : Nat→V) (a b : Nat)
    (ha : a∈F.flatten) (hb : b∈F.flatten)
    (hi : ∀ x∈F.flatten,∀ y∈F.flatten,f x=f y→x=y) :
    (((F.map (·.map f)).flatMap rawPairs).filter (edgeMatch (f a) (f b))).length =
      ((F.flatMap fed).filter (· == ed a b)).length := by
  rw [flatMap_map_comm (fun p : Face => p.map f) (mapPair f)
    rawPairs rawPairs F (raw_map f),filter_count_map,raw_edge_tape,filter_count_map]
  congr 1
  apply List.filter_congr
  rintro ⟨x,y⟩ hx
  obtain ⟨p,hp,hu⟩ := List.mem_flatMap.mp hx
  have z := raw_endpoints p x y hu
  have hx' : x∈F.flatten := List.mem_flatten.mpr ⟨p,hp,z.1⟩
  have hy' : y∈F.flatten := List.mem_flatten.mpr ⟨p,hp,z.2⟩
  apply Bool.eq_iff_iff.mpr
  simp [mapPair,edgeMatch]
  constructor
  · rintro (⟨u,v⟩|⟨u,v⟩)
    · rw [hi x hx' a ha u,hi y hy' b hb v]
    · rw [hi x hx' b hb u,hi y hy' a ha v]
      simp [ed,min_comm,max_comm]
  · intro hh
    rcases eq_edge_cases x y a b hh with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp

theorem shell_exact_one (t : Face×Nat×Nat) (ht : t∈PentFlower.exterior) :
    ((PentFlower.flower.flatMap fed).filter (· == ed t.2.1 t.2.2)).length = 1 := by
  have h : PentFlower.exterior.all (fun s =>
      ((PentFlower.flower.flatMap fed).filter (· == ed s.2.1 s.2.2)).length == 1) = true := by decide
  exact beq_iff_eq.mp (List.all_eq_true.mp h _ ht)

theorem one_count_of_touch (p : List V) (a b : V) (h : Touch p a b) :
    1 ≤ ((rawPairs p).filter (edgeMatch a b)).length := by
  suffices e : ∃ u, u∈(rawPairs p).filter (edgeMatch a b) by
    obtain ⟨x,hx⟩ := e
    have pos := List.length_pos_of_mem hx
    omega
  rcases h with h|h
  · exact ⟨(a,b),List.mem_filter.mpr ⟨h,by simp [edgeMatch]⟩⟩
  · exact ⟨(b,a),List.mem_filter.mpr ⟨h,by simp [edgeMatch]⟩⟩

theorem face_list_touch_positive (r : I→List V) (ids : List I) (a b : V) (i : I)
    (hi : i∈ids) (h : Touch (r i) a b) :
    1 ≤ (((ids.map r).flatMap rawPairs).filter (edgeMatch a b)).length := by
  induction ids with
  | nil => simp at hi
  | cons j ids ih =>
    simp only [List.map_cons,List.flatMap_cons,List.filter_append,List.length_append]
    rcases List.mem_cons.mp hi with rfl|hm
    · have q := one_count_of_touch _ _ _ h; omega
    · have q := ih hm; omega

theorem two_distinct_touches_count (r : I→List V) (ids : List I) (a b : V) (i j : I)
    (ne : i≠j) (hi : i∈ids) (hj : j∈ids)
    (ti : Touch (r i) a b) (tj : Touch (r j) a b) :
    2 ≤ (((ids.map r).flatMap rawPairs).filter (edgeMatch a b)).length := by
  induction ids with
  | nil => simp at hi
  | cons k ids ih =>
    simp only [List.map_cons,List.flatMap_cons,List.filter_append,List.length_append]
    rcases List.mem_cons.mp hi with h|h
    · subst k
      have hj' : j∈ids := (List.mem_cons.mp hj).resolve_left (Ne.symm ne)
      have a₁ := one_count_of_touch (r i) a b ti
      have a₂ := face_list_touch_positive r ids a b j hj' tj
      omega
    · rcases List.mem_cons.mp hj with h'|h'
      · subst k
        have a₁ := one_count_of_touch (r j) a b tj
        have a₂ := face_list_touch_positive r ids a b i h ti
        omega
      · have q := ih h h'; omega

theorem shell_other_face_outside (r : I→List V) (ids : List I) (g : Nat→V)
    (orient : OrientedList (PentFlower.flower.map (·.map g)) (ids.map r))
    (inj : ∀ x∈PentFlower.flower.flatten,∀ y∈PentFlower.flower.flatten,g x=g y→x=y)
    (t : Face×Nat×Nat) (ht : t∈PentFlower.exterior)
    (i j : I) (ne : i≠j) (hi : i∈ids)
    (ti : Touch (r i) (g t.2.1) (g t.2.2))
    (tj : Touch (r j) (g t.2.1) (g t.2.2)) :
    j∉ids := by
  intro hj
  have many := two_distinct_touches_count r ids _ _ i j ne hi hj ti tj
  have finite : PentFlower.exterior.all (fun t =>
      PentFlower.flower.flatten.contains t.2.1 &&
      PentFlower.flower.flatten.contains t.2.2) = true := by decide
  have ep := List.all_eq_true.mp finite t ht
  simp only [Bool.and_eq_true,List.contains_iff_mem] at ep
  rw [← orient.edge_count,filter_edge_count_exact _ _ _ _ ep.1 ep.2 inj,
    shell_exact_one t ht] at many
  omega

#print axioms shell_other_face_outside
end ChartGates


namespace ChartGates
open EGCellCounts OppositeHexAtlas
universe u v
variable {V : Type u} {I : Type v} [BEq V] [LawfulBEq V]

theorem physical_mate_touch (r : I→List V) {s t : Slot r} {a b : V}
    (p : sidePair r s=some (a,b) ∨ sidePair r s=some (b,a))
    (h : samePhysicalSide r s t) : Touch (r t.1) a b := by
  obtain ⟨x,y,hx,hy⟩ := h
  rcases p with h'|h' <;> simp only [h',Option.some.injEq,Prod.mk.injEq] at hx <;>
    rcases hx with ⟨rfl,rfl⟩ <;> rcases hy with hy|hy
  · exact .inl (List.mem_of_getElem? hy)
  · exact .inr (List.mem_of_getElem? hy)
  · exact .inr (List.mem_of_getElem? hy)
  · exact .inl (List.mem_of_getElem? hy)

theorem orientation_map_append_snoc {A B : List (List V)} (h : OrientedList A B)
    {p q : List V} (eqv : RingEquiv p q) :
    OrientedList (A++[p]) (B++[q]) := by
  induction h with
  | nil => exact .cons eqv .nil
  | cons h _ ih => exact .cons h ih

theorem normalize_shell_short (G : SimpleGraph V) (hd : DegreeAtMostThree G.Adj)
    (r : I→List V) (ids : List I) (g : Nat→V)
    (oriented : OrientedList (PentFlower.flower.map (·.map g)) (ids.map r))
    (inj : ∀ x∈vs PentFlower.flower,∀ y∈vs PentFlower.flower,g x=g y→x=y)
    (rules : ∀ J : List I, J.Nodup →
      (∀ i∈J,(r i).length=5∨(r i).length=6) → MixedFlowerRules G.Adj (J.map r))
    (hn : ids.Nodup) (hl : ∀ i∈ids,(r i).length=5∨(r i).length=6)
    (m : Slot r→Slot r) (hm : ∀ s, m s≠s)
    (hp : ∀ s, samePhysicalSide r s (m s))
    (t : Face×Nat×Nat) (ht : t∈PentFlower.exterior) (s : Slot r)
    (hi : s.1∈ids) (hs : (r s.1).length=6)
    (same : RingEquiv (t.1.map g) (r s.1))
    (raw : sidePair r s=some (g t.2.1,g t.2.2) ∨
      sidePair r s=some (g t.2.2,g t.2.1))
    (no : NoLiteralDyadic G) :
    (r (m s).1).length≠5 ∧ (r (m s).1).length≠6 := by
  classical
  let a := g t.2.1
  let b := g t.2.2
  let j := (m s).1
  have ti : Touch (r s.1) a b := by
    rcases raw with h|h
    · exact .inl (List.mem_of_getElem? h)
    · exact .inr (List.mem_of_getElem? h)
  have tj := physical_mate_touch r raw (hp s)
  have ne : s.1≠j := by
    intro h
    apply hm s
    exact one_hex_occurrence r hs ((rules ids hn hl).rings _ (List.mem_map.mpr ⟨_,hi,rfl⟩))
      h.symm (hp s)
  have inj' : ∀ x∈PentFlower.flower.flatten,∀ y∈PentFlower.flower.flatten,g x=g y→x=y := by
    simpa [vs,List.eraseDups,List.eraseDupsBy,ChartRename.erase_nat_mem] using inj
  have out : j∉ids := shell_other_face_outside r ids g oriented inj' t ht s.1 j ne hi ti tj
  -- Use the supplied exact shell-site face and append the new face in its edge orientation.
  have contra (short : (r j).length=5∨(r j).length=6) : False := by
    have allshort : ∀ i∈ids++[j],(r i).length=5∨(r i).length=6 := by
      intro i h
      simp only [List.mem_append,List.mem_singleton] at h
      rcases h with h|rfl
      · exact hl _ h
      · exact short
    have allnd : (ids++[j]).Nodup := by
      apply List.nodup_append.mpr
      refine ⟨hn,by simp,?_⟩
      intro x hx y hy he
      have e : y=j := by simpa using hy
      exact out ((he.trans e) ▸ hx)
    have base := rules (ids++[j]) allnd allshort
    have hx : t.2.1∈t.1 ∧ t.2.2∈t.1 := by
      have finite : PentFlower.exterior.all (fun t =>
        t.1.contains t.2.1 && t.1.contains t.2.2) = true := by decide
      simpa only [Bool.and_eq_true,List.contains_iff_mem] using List.all_eq_true.mp finite t ht
    have am : a∈t.1.map g := List.mem_map.mpr ⟨_,hx.1,rfl⟩
    have bm : b∈t.1.map g := List.mem_map.mpr ⟨_,hx.2,rfl⟩
    have annex (n : Nat) (len : n=3∨n=4) (w : Fin n→V)
        (h : RingEquiv (a::List.ofFn w++[b]) (r j)) : False := by
      have mappedShort : ∀ q∈(ids++[j]).map r,q.length=5∨q.length=6 := by
        intro q hq
        obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hq
        exact allshort i hi
      have rr : MixedFlowerRules G.Adj
          ((PentFlower.flower.map (·.map g)) ++ [a::List.ofFn w++[b]]) := by
        have ms : ∀ q∈(ids.map r)++[r j], q.length=5∨q.length=6 := by
          simpa using mappedShort
        exact (orientation_map_append_snoc oriented h).mixed_rules G.Adj
          (fun _ _ h => G.symm h) ms (by simpa using base)
      have pp := List.pairwise_append.mp rr.proper
      have pin : t.1.map g ∈ PentFlower.flower.map (·.map g) := by
        have finite : PentFlower.exterior.all (fun t =>
            PentFlower.flower.contains t.1) = true := by decide
        exact List.mem_map.mpr ⟨_,List.contains_iff_mem.mp (List.all_eq_true.mp finite t ht),rfl⟩
      have disj := pp.2.2 _ pin _ (List.mem_singleton_self _)
      have pan := ordered_petal_interiors _ a b w am bm (rr.rings _ (by simp)) disj
      apply clean_flower_shell_obstruction_actual G hd g t ht n len w inj pan.1 _ rr no
      intro x h i
      exact pan.2 _ (List.mem_map.mpr ⟨_,h,rfl⟩) i
    rcases short with h|h
    · obtain ⟨x,y,z,e⟩ := orient_five_edge _ h a b tj
      exact annex 3 (.inl rfl) (![x,y,z]) (by simpa using e)
    · obtain ⟨w,x,y,z,e⟩ := orient_six_edge _ h a b tj
      exact annex 4 (.inr rfl) (![w,x,y,z]) (by simpa using e)
  exact ⟨fun h=>contra (.inl h),fun h=>contra (.inr h)⟩

#print axioms normalize_shell_short
end ChartGates


namespace ChartGates
open EGCellCounts
universe u v
variable {V : Type u} {I : Type v} [BEq V] [LawfulBEq V]

theorem slot_of_touch (r : I→List V) (i : I) (a b : V) (h : Touch (r i) a b) :
    ∃ s : Slot r, s.1=i ∧
      (sidePair r s=some (a,b) ∨ sidePair r s=some (b,a)) := by
  have aux (p : V×V) (h : p∈rawPairs (r i)) :
      ∃ k : Fin (r i).length, sidePair r ⟨i,k⟩=some p := by
    obtain ⟨m,hm,hp⟩ := List.getElem_of_mem h
    have ka : m < (r i).length := by
      change m < (pairs (r i)).length at hm
      simpa only [pairs_length] using hm
    refine ⟨⟨m,ka⟩,?_⟩
    change (rawPairs (r i))[m]?=some p
    rw [List.getElem?_eq_getElem hm,hp]
  rcases h with ht|ht
  · obtain ⟨k,hk⟩ := aux _ ht
    exact ⟨⟨i,k⟩,rfl,.inl hk⟩
  · obtain ⟨k,hk⟩ := aux _ ht
    exact ⟨⟨i,k⟩,rfl,.inr hk⟩

#print axioms slot_of_touch
end ChartGates


namespace ChartGates
open EGCellCounts OppositeHexAtlas
universe u v
variable {V : Type u} {I : Type v} [BEq V] [LawfulBEq V]

theorem ringEquiv_trans {p q z : List V} (a : RingEquiv p q)
    (b : RingEquiv q z) : RingEquiv p z :=
  ⟨a.vertices.trans b.vertices,a.edges.trans b.edges,a.wedges.trans b.wedges⟩

theorem clean_ordered_actual (G : SimpleGraph V) (hd : DegreeAtMostThree G.Adj)
    (r : I→List V) (adj : ∀ i a b, (a,b)∈rawPairs (r i) → G.Adj a b)
    (rules : ∀ J : List I, J.Nodup →
      (∀ i∈J,(r i).length=5∨(r i).length=6) → MixedFlowerRules G.Adj (J.map r))
    (proper : ∀ i j, j≠i → (r i).length=5→(r j).length=6 → ProperFaces (r i) (r j))
    (m : Slot r→Slot r) (hm : ∀ s, m s≠s) (hp : ∀ s,samePhysicalSide r s (m s))
    (i : I) (clean : pentTag r m i=1) (no : NoLiteralDyadic G) :
    ∃ o a c d b : V, ∃ k : Fin 5→Slot r, ∃ f : Nat→V,
     r i=[o,a,c,d,b] ∧
     PentFlower.flower.head!.map f = r i ∧
     (∀ j, (k j).1=i ∧ (k j).2.val=j.val) ∧
     (∀ x∈vs PentFlower.flower, ∀ y∈vs PentFlower.flower, f x=f y→x=y) ∧
     ([i,(m (k 4)).1,(m (k 0)).1,(m (k 1)).1,(m (k 2)).1,(m (k 3)).1] : List I).Nodup ∧
     OrientedList (PentFlower.flower.map (·.map f))
       ([i,(m (k 4)).1,(m (k 0)).1,(m (k 1)).1,(m (k 2)).1,(m (k 3)).1].map r) := by
  classical
  obtain ⟨len,cl⟩ := (tag_clean r m i).mp clean
  obtain ⟨o,a,c,d,b,raw⟩ := length_five_form _ len
  let K : Fin 5→Fin (r i).length := Fin.cast len.symm
  let k : Fin 5→Slot r := fun x=>⟨i,K x⟩
  let j : Fin 5→I := fun x=>(m (k x)).1
  let ids := [i,j 4,j 0,j 1,j 2,j 3]
  have only : ∀ t∈[i],(r t).length=5∨(r t).length=6 := by
    intro t ht
    have eq : t=i := by simpa using ht
    subst t
    exact .inl len
  have hSimple := (rules [i] (by simp) only).rings (r i) (by simp)
  obtain ⟨neq,inj⟩ := clean_pent_mates_distinct G r adj i len hSimple m hm hp
    (fun t h l=>proper i t h len l) cl
  have jinj : Function.Injective j := fun x y e =>
    Fin.ext (congrArg (fun x : Fin (r i).length => x.val) (inj e))
  have jneq (x : Fin 5) : j x≠i := neq (K x)
  have je (x y : Fin 5) : j x=j y ↔ x=y := jinj.eq_iff
  have jneq' (x : Fin 5) : i≠j x := (jneq x).symm
  have idsnd : ids.Nodup := by
    simp [ids,jneq',je]
  have idsShort : ∀ t∈ids,(r t).length=5∨(r t).length=6 := by
    intro t ht
    simp only [ids,List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl
    · exact .inl len
    · exact .inr (cl (K 4))
    · exact .inr (cl (K 0))
    · exact .inr (cl (K 1))
    · exact .inr (cl (K 2))
    · exact .inr (cl (K 3))
  have edge0 : sidePair r (k 0)=some (o,a) := by
    change (rawPairs (r i))[0]? = some (o,a)
    rw [raw]
    rfl
  obtain ⟨v0a,v0b,v0c,v0d,pet0⟩ := orient_six_edge _ (cl (K 0)) o a
    (physical_mate_touch r (.inl edge0) (hp (k 0)))
  have edge1 : sidePair r (k 1)=some (a,c) := by
    change (rawPairs (r i))[1]? = some (a,c)
    rw [raw]
    rfl
  obtain ⟨v1a,v1b,v1c,v1d,pet1⟩ := orient_six_edge _ (cl (K 1)) a c
    (physical_mate_touch r (.inl edge1) (hp (k 1)))
  have edge2 : sidePair r (k 2)=some (c,d) := by
    change (rawPairs (r i))[2]? = some (c,d)
    rw [raw]
    rfl
  obtain ⟨v2a,v2b,v2c,v2d,pet2⟩ := orient_six_edge _ (cl (K 2)) c d
    (physical_mate_touch r (.inl edge2) (hp (k 2)))
  have edge3 : sidePair r (k 3)=some (d,b) := by
    change (rawPairs (r i))[3]? = some (d,b)
    rw [raw]
    rfl
  obtain ⟨v3a,v3b,v3c,v3d,pet3⟩ := orient_six_edge _ (cl (K 3)) d b
    (physical_mate_touch r (.inl edge3) (hp (k 3)))
  have edge4 : sidePair r (k 4)=some (b,o) := by
    change (rawPairs (r i))[4]? = some (b,o)
    rw [raw]
    rfl
  obtain ⟨v4a,v4b,v4c,v4d,pet4⟩ := orient_six_edge _ (cl (K 4)) b o
    (physical_mate_touch r (.inl edge4) (hp (k 4)))
  have back := ringEquiv_trans (ring_shift_to_front b v4a v4b v4c v4d o) pet4
  let faces := [[o,a,c,d,b],[o,b,v4a,v4b,v4c,v4d],[o,v0a,v0b,v0c,v0d,a],
    [a,v1a,v1b,v1c,v1d,c],[c,v2a,v2b,v2c,v2d,d],[d,v3a,v3b,v3c,v3d,b]]
  have orients : OrientedList faces (ids.map r) :=
    .cons (by rw [← raw]; exact ringEquiv_refl _) (.cons back (.cons pet0
      (.cons pet1 (.cons pet2 (.cons pet3 .nil)))))
  have mains : ∀ q∈ids.map r,q.length=5∨q.length=6 := by
    intro q hq
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hq
    exact idsShort i hi
  have acts := orients.mixed_rules G.Adj (fun _ _ h => G.symm h) mains (rules ids idsnd idsShort)
  obtain ⟨f,fi,fo⟩ := complete_ordered_pentagon_flower G hd o a c d b
    v4d v0a v4a v4b v4c v0b v0c v0d (![v1a,v1b,v1c,v1d])
    (![v2a,v2b,v2c,v2d]) (![v3a,v3b,v3c,v3d]) (by simpa [faces] using acts) no
  have eq : PentFlower.flower.map (·.map f)=faces := by simpa [faces] using fo
  have center : PentFlower.flower.head!.map f = r i := by
    have he := congrArg List.head? eq
    exact (Option.some.inj he).trans raw.symm
  refine ⟨o,a,c,d,b,k,f,raw,center,fun _ => ⟨rfl,rfl⟩,fi,idsnd,?_⟩
  rw [eq]
  exact orients

#print axioms clean_ordered_actual
end ChartGates


namespace OppositeHexAtlas.PentFlower
def petals : Fin 5→Face := ![seed[2]!,P₁,P₂,P₃,seed[1]!]
def petalMain : Fin 5→Nat×Nat := ![(0,1),(1,4),(4,5),(5,2),(2,0)]
def petalFirst : Fin 5→Nat×Nat := ![(3,10),(12,14),(16,18),(20,22),(7,8)]
def petalSecond : Fin 5→Nat×Nat := ![(11,12),(15,16),(19,20),(23,7),(9,3)]
def onSide (p : Face) (e : Nat×Nat) : Prop :=
  e∈ChartGates.rawPairs p ∨ (e.2,e.1)∈ChartGates.rawPairs p
def disjointPair (p q : Nat×Nat) : Prop :=
  p.1≠q.1 ∧ p.1≠q.2 ∧ p.2≠q.1 ∧ p.2≠q.2
theorem petal_coordinates : ∀ j : Fin 5,
    onSide (petals j) (petalMain j) ∧
    onSide (petals j) (petalFirst j) ∧ onSide (petals j) (petalSecond j) ∧
    (petals j, (petalFirst j).1, (petalFirst j).2) ∈ exterior ∧
    (petals j, (petalSecond j).1, (petalSecond j).2) ∈ exterior ∧
    disjointPair (petalMain j) (petalFirst j) ∧
    disjointPair (petalFirst j) (petalSecond j) ∧
    disjointPair (petalSecond j) (petalMain j) ∧
    (petalMain j).1 ∈ vs flower ∧ (petalMain j).2 ∈ vs flower ∧
    (petalFirst j).1 ∈ vs flower ∧ (petalFirst j).2 ∈ vs flower ∧
    (petalSecond j).1 ∈ vs flower ∧ (petalSecond j).2 ∈ vs flower := by
  intro j
  let touch (p : Face) (e : Nat×Nat) : Bool :=
    (ChartGates.rawPairs p).contains e || (ChartGates.rawPairs p).contains (e.2,e.1)
  let disj (p q : Nat×Nat) : Bool :=
    decide (p.1≠q.1 ∧ p.1≠q.2 ∧ p.2≠q.1 ∧ p.2≠q.2)
  let good (j : Fin 5) : Bool :=
    touch (petals j) (petalMain j) &&
    (touch (petals j) (petalFirst j) && (touch (petals j) (petalSecond j) &&
    (exterior.contains (petals j,(petalFirst j).1,(petalFirst j).2) &&
    (exterior.contains (petals j,(petalSecond j).1,(petalSecond j).2) &&
    (disj (petalMain j) (petalFirst j) && (disj (petalFirst j) (petalSecond j) &&
    (disj (petalSecond j) (petalMain j) &&
    ((vs flower).contains (petalMain j).1 && ((vs flower).contains (petalMain j).2 &&
    ((vs flower).contains (petalFirst j).1 && ((vs flower).contains (petalFirst j).2 &&
    ((vs flower).contains (petalSecond j).1 && (vs flower).contains (petalSecond j).2))))))))))))
  have all : (List.finRange 5).all good = true := by decide
  have hj : j∈List.finRange 5 := List.mem_finRange j
  have h := List.all_eq_true.mp all j hj
  simpa only [good,touch,disj,onSide,disjointPair,Bool.and_eq_true,Bool.or_eq_true,
    List.contains_iff_mem,decide_eq_true_eq] using h
#print axioms petal_coordinates
end OppositeHexAtlas.PentFlower


namespace ChartGates
open EGCellCounts OppositeHexAtlas
universe u v
variable {V : Type u} {I : Type v} [BEq V] [LawfulBEq V]

theorem OrientedList.item {P Q : List (List V)} (h : OrientedList P Q)
    (k : Nat) {p q : List V} (hp : P[k]?=some p) (hq : Q[k]?=some q) :
    RingEquiv p q := by
  induction h generalizing k with
  | nil => simp at hp
  | cons h _ ih =>
    cases k with
    | zero =>
        simp only [List.getElem?_cons_zero,Option.some.injEq] at hp hq
        subst p; subst q
        exact h
    | succ k =>
        exact ih k hp hq

theorem petal_orientation_of_ordered (r : I→List V) (i : I) (j : Fin 5→I) (g : Nat→V)
    (h : OrientedList (PentFlower.flower.map (·.map g))
      ([i,j 4,j 0,j 1,j 2,j 3].map r)) (k : Fin 5) :
    RingEquiv ((PentFlower.petals k).map g) (r (j k)) := by
  let x : Fin 5 → Nat := ![2,3,4,5,1]
  exact h.item (x k) (by fin_cases k <;> rfl) (by fin_cases k <;> rfl)

theorem mapped_side_touch (p : List Nat) (g : Nat→V) (e : Nat×Nat)
    (h : PentFlower.onSide p e) : Touch (p.map g) (g e.1) (g e.2) := by
  rcases e with ⟨a,b⟩
  rcases h with h|h
  · exact .inl (by rw [raw_map]; exact List.mem_map.mpr ⟨_,h,rfl⟩)
  · exact .inr (by rw [raw_map]; exact List.mem_map.mpr ⟨_,h,rfl⟩)

#print axioms petal_orientation_of_ordered
#print axioms mapped_side_touch
end ChartGates
