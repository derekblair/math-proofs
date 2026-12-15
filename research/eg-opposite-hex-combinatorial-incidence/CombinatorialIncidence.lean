namespace ChartGates
universe u v
variable {V : Type u} {I : Type v} [BEq V] [LawfulBEq V]

theorem raw_endpoints_any (p : List V) (a b : V) (hp : (a,b)∈rawPairs p) :
    a∈p ∧ b∈p := by
  have aux : ∀ (l m : List V), (a,b)∈l.zip m → a∈l ∧ b∈m := by
    intro l
    induction l with
    | nil => intro m h; simp at h
    | cons x l ih =>
      intro m h
      cases m with
      | nil => simp at h
      | cons y m =>
        simp only [List.zip_cons_cons,List.mem_cons] at h ⊢
        rcases h with h | h
        · cases h
          exact ⟨Or.inl rfl,Or.inl rfl⟩
        · have ht := ih m h
          exact ⟨Or.inr ht.1,Or.inr ht.2⟩
  obtain ⟨ha,hb⟩ := aux p (p.drop 1++p.take 1) hp
  refine ⟨ha,?_⟩
  rcases List.mem_append.mp hb with hb | hb
  · exact List.mem_of_mem_drop hb
  · exact List.mem_of_mem_take hb

theorem touch_mem (p : List V) (a b : V) (h : Touch p a b) : a∈p ∧ b∈p := by
  rcases h with h | h
  · exact raw_endpoints_any p a b h
  · exact (raw_endpoints_any p b a h).symm

/-- Concrete facial incidence data needed for choosing neighboring face IDs.
The two-face incidence proof is required only for the central ring under consideration. -/
structure RingSides (ring : I→List V) (i : I) : Prop where
  simple : (ring i).Nodup
  alternate : ∀ a b, Touch (ring i) a b → ∃ j, j≠i ∧ Touch (ring j) a b
  proper : ∀ j, j≠i → (ring j).length=6 → ProperFaces (ring i) (ring j)

theorem chosen_neighbors_distinct (ring : I→List V) (i : I)
    (o a c₄ c₅ c₆ b : V)
    (hc : ring i=[o,a,c₄,c₅,c₆,b]) (h : RingSides ring i)
    (hex : ∀ j, j≠i →
       (Touch (ring j) o b ∨ Touch (ring j) o a ∨
        Touch (ring j) c₄ c₅ ∨ Touch (ring j) c₅ c₆) →
       (ring j).length=6) :
    ∃ j k l m : I,
      j≠i ∧ k≠i ∧ l≠i ∧ m≠i ∧
      j≠k ∧ j≠l ∧ j≠m ∧ k≠l ∧ k≠m ∧ l≠m ∧
      Touch (ring j) o b ∧ Touch (ring k) o a ∧
      Touch (ring l) c₄ c₅ ∧ Touch (ring m) c₅ c₆ := by
  have hj : Touch (ring i) o b := by
    rw [hc]
    exact Or.inr (by simp [rawPairs])
  have hk : Touch (ring i) o a := by
    rw [hc]
    exact Or.inl (by simp [rawPairs])
  have hl : Touch (ring i) c₄ c₅ := by
    rw [hc]
    exact Or.inl (by simp [rawPairs])
  have hm : Touch (ring i) c₅ c₆ := by
    rw [hc]
    exact Or.inl (by simp [rawPairs])
  obtain ⟨j,hji,hj⟩ := h.alternate _ _ hj
  obtain ⟨k,hki,hk⟩ := h.alternate _ _ hk
  obtain ⟨l,hli,hl⟩ := h.alternate _ _ hl
  obtain ⟨m,hmi,hm⟩ := h.alternate _ _ hm
  have pj := h.proper j hji (hex j hji (.inl hj))
  have pk := h.proper k hki (hex k hki (.inr (.inl hk)))
  have pl := h.proper l hli (hex l hli (.inr (.inr (.inl hl))))
  have distinct : [o,a,c₄,c₅,c₆,b].Nodup := hc ▸ h.simple
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at distinct
  have jo := (touch_mem _ _ _ hj).1
  have jb := (touch_mem _ _ _ hj).2
  have ka := (touch_mem _ _ _ hk).2
  have lc := (touch_mem _ _ _ hl).1
  have ld := (touch_mem _ _ _ hl).2
  have md := (touch_mem _ _ _ hm).1
  have me := (touch_mem _ _ _ hm).2
  refine ⟨j,k,l,m,hji,hki,hli,hmi,?_,?_,?_,?_,?_,?_,hj,hk,hl,hm⟩
  · intro he
    subst k
    exact proper_has_no_third _ _ o a b (by simp [hc]) (by simp [hc]) (by simp [hc])
      jo ka jb distinct.1.1 distinct.1.2.2.2.2 distinct.2.1.2.2.2 pj
  · intro he
    subst l
    exact proper_has_no_third _ _ o c₄ c₅ (by simp [hc]) (by simp [hc]) (by simp [hc])
      jo lc ld distinct.1.2.1 distinct.1.2.2.1 distinct.2.2.1.1 pj
  · intro he
    subst m
    exact proper_has_no_third _ _ o c₅ c₆ (by simp [hc]) (by simp [hc]) (by simp [hc])
      jo md me distinct.1.2.2.1 distinct.1.2.2.2.1 distinct.2.2.2.1.1 pj
  · intro he
    subst l
    exact proper_has_no_third _ _ a c₄ c₅ (by simp [hc]) (by simp [hc]) (by simp [hc])
      ka lc ld distinct.2.1.1 distinct.2.1.2.1 distinct.2.2.1.1 pk
  · intro he
    subst m
    exact proper_has_no_third _ _ a c₅ c₆ (by simp [hc]) (by simp [hc]) (by simp [hc])
      ka md me distinct.2.1.2.1 distinct.2.1.2.2.1 distinct.2.2.2.1.1 pk
  · intro he
    subst m
    exact proper_has_no_third _ _ c₄ c₅ c₆ (by simp [hc]) (by simp [hc]) (by simp [hc])
      lc ld me distinct.2.2.1.1 distinct.2.2.1.2.1 distinct.2.2.2.1.1 pl

#print axioms chosen_neighbors_distinct
end ChartGates
namespace ChartGates
universe u
variable {V : Type u}

def doubleEdges {A : Type u} (p : List A) : List (A×A) :=
  rawPairs p ++ (rawPairs p).map Prod.swap

def flipWedge {A : Type u} (w : (A×A)×A) : (A×A)×A :=
  ((w.1.1,w.2),w.1.2)

def doubleWedges {A : Type u} (p : List A) : List ((A×A)×A) :=
  rawWedges p ++ (rawWedges p).map flipWedge

structure RingEquiv (p q : List V) : Prop where
  vertices : p.Perm q
  edges : (doubleEdges p).Perm (doubleEdges q)
  wedges : (doubleWedges p).Perm (doubleWedges q)

def hexIndex : List Nat := [0,1,2,3,4,5]
def hexOrients : List (List Nat) :=
  [[0,1,2,3,4,5],[1,2,3,4,5,0],[2,3,4,5,0,1],
   [3,4,5,0,1,2],[4,5,0,1,2,3],[5,0,1,2,3,4],
   [5,4,3,2,1,0],[0,5,4,3,2,1],[1,0,5,4,3,2],
   [2,1,0,5,4,3],[3,2,1,0,5,4],[4,3,2,1,0,5]]

def ends (p : List Nat) : Nat×Nat := (p.headD 6,p.getLastD 6)

theorem hex_codes_coverage :
    (doubleEdges hexIndex).all (fun e =>
      hexOrients.any (fun p => ends p == e)) = true := by decide

theorem hex_codes_equiv :
    hexOrients.all (fun p => decide (p.Perm hexIndex) &&
      decide ((doubleEdges p).Perm (doubleEdges hexIndex)) &&
      decide ((doubleWedges p).Perm (doubleWedges hexIndex))) = true := by decide

theorem doubleEdges_map (f : Nat→V) (p : List Nat) :
    doubleEdges (p.map f) = (doubleEdges p).map (mapPair f) := by
  rw [doubleEdges,raw_map]
  simp only [doubleEdges,List.map_append,List.map_map]
  rfl

theorem doubleWedges_map (f : Nat→V) (p : List Nat) :
    doubleWedges (p.map f) = (doubleWedges p).map (mapWedge f) := by
  rw [doubleWedges,rawWedges_map]
  simp only [doubleWedges,List.map_append,List.map_map]
  rfl

theorem touch_in_double (p : List V) (a b : V) :
    Touch p a b ↔ (a,b)∈doubleEdges p := by
  unfold Touch doubleEdges
  simp only [List.mem_append,List.mem_map]
  constructor
  · intro h
    rcases h with h | h
    · exact .inl h
    · exact .inr ⟨(b,a),h,rfl⟩
  · intro h
    rcases h with h | ⟨⟨x,y⟩,h,he⟩
    · exact .inl h
    · change (y,x)=(a,b) at he
      cases he
      exact .inr h

theorem length_six_form (p : List V) (h : p.length=6) :
    ∃ a b c d e f : V, p=[a,b,c,d,e,f] := by
  rcases p with _ | ⟨a,p⟩
  · simp at h
  rcases p with _ | ⟨b,p⟩
  · simp at h
  rcases p with _ | ⟨c,p⟩
  · simp at h
  rcases p with _ | ⟨d,p⟩
  · simp at h
  rcases p with _ | ⟨e,p⟩
  · simp at h
  rcases p with _ | ⟨f,p⟩
  · simp at h
  cases p with
  | nil => exact ⟨a,b,c,d,e,f,rfl⟩
  | cons a p => simp at h

theorem orient_six_edge (p : List V) (hlen : p.length=6) (a b : V)
    (h : Touch p a b) :
    ∃ c₁ c₂ c₃ c₄ : V, RingEquiv [a,c₁,c₂,c₃,c₄,b] p := by
  obtain ⟨v₀,v₁,v₂,v₃,v₄,v₅,rfl⟩ := length_six_form p hlen
  let f : Nat→V := fun i => [v₀,v₁,v₂,v₃,v₄,v₅].getD i v₀
  have hp : hexIndex.map f = [v₀,v₁,v₂,v₃,v₄,v₅] := rfl
  have ht := (touch_in_double _ a b).mp h
  rw [← hp,doubleEdges_map] at ht
  obtain ⟨e,he,himg⟩ := List.mem_map.mp ht
  obtain ⟨q,hq,hends⟩ := List.any_eq_true.mp (List.all_eq_true.mp hex_codes_coverage e he)
  have hw := List.all_eq_true.mp hex_codes_equiv q hq
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hw
  have hperm : q.Perm hexIndex := hw.1.1
  obtain ⟨x₀,x₁,x₂,x₃,x₄,x₅,rfl⟩ := length_six_form q (by simpa [hexIndex] using hperm.length_eq)
  have hEnds : (x₀,x₅)=e := beq_iff_eq.mp hends
  rw [← hEnds] at himg
  have h₀ : f x₀=a := congrArg Prod.fst himg
  have h₅ : f x₅=b := congrArg Prod.snd himg
  have hz : RingEquiv ([x₀,x₁,x₂,x₃,x₄,x₅].map f) (hexIndex.map f) := by
    constructor
    · exact hperm.map f
    · rw [doubleEdges_map,doubleEdges_map]
      exact hw.1.2.map _
    · rw [doubleWedges_map,doubleWedges_map]
      exact hw.2.map _
  exact ⟨f x₁,f x₂,f x₃,f x₄,by simpa [h₀,h₅,hp] using hz⟩

#print axioms hex_codes_coverage
#print axioms orient_six_edge
end ChartGates
namespace ChartGates
universe u v
variable {V : Type u} {I : Type v} [BEq V] [LawfulBEq V]

theorem RingEquiv.trans {p q r : List V} (hp : RingEquiv p q)
    (hq : RingEquiv q r) : RingEquiv p r :=
  ⟨hp.vertices.trans hq.vertices,hp.edges.trans hq.edges,hp.wedges.trans hq.wedges⟩

theorem ring_shift_to_front (a b c d e f : V) :
    RingEquiv [f,a,b,c,d,e] [a,b,c,d,e,f] := by
  let g : Nat→V := fun i => [a,b,c,d,e,f].getD i a
  have hmem : [5,0,1,2,3,4] ∈ hexOrients := by decide
  have h := List.all_eq_true.mp hex_codes_equiv [5,0,1,2,3,4] hmem
  simp only [Bool.and_eq_true,decide_eq_true_eq] at h
  change RingEquiv (([5,0,1,2,3,4]:List Nat).map g) (hexIndex.map g)
  constructor
  · exact h.1.1.map _
  · rw [doubleEdges_map,doubleEdges_map]
    exact h.1.2.map _
  · rw [doubleWedges_map,doubleWedges_map]
    exact h.2.map _

structure OppositeRingSelection (ring : I→List V) (i : I)
    (o a c₄ c₅ c₆ b : V) : Prop where
  witness : ∃ j k l m : I,
    [i,j,k,l,m].Nodup ∧
    ∃ l₁ l₂ l₃ d e r₁ r₂ r₃ v₀ v₁ v₂ v₃ w₀ w₁ w₂ w₃ : V,
    RingEquiv [o,b,l₁,l₂,l₃,d] (ring j) ∧
    RingEquiv [o,e,r₁,r₂,r₃,a] (ring k) ∧
    RingEquiv [c₄,v₀,v₁,v₂,v₃,c₅] (ring l) ∧
    RingEquiv [c₅,w₀,w₁,w₂,w₃,c₆] (ring m)

theorem select_oriented_hex_rings (ring : I→List V) (i : I)
    (o a c₄ c₅ c₆ b : V) (hc : ring i=[o,a,c₄,c₅,c₆,b])
    (h : RingSides ring i)
    (hex : ∀ j, j≠i →
       (Touch (ring j) o b ∨ Touch (ring j) o a ∨
        Touch (ring j) c₄ c₅ ∨ Touch (ring j) c₅ c₆) →
       (ring j).length=6) :
    OppositeRingSelection ring i o a c₄ c₅ c₆ b := by
  obtain ⟨j,k,l,m,hji,hki,hli,hmi,hjk,hjl,hjm,hkl,hkm,hlm,hj,hk,hl,hm⟩ :=
    chosen_neighbors_distinct ring i o a c₄ c₅ c₆ b hc h hex
  have hj' : Touch (ring j) b o := by exact hj.symm
  obtain ⟨l₁,l₂,l₃,d,hjv⟩ := orient_six_edge (ring j)
    (hex j hji (.inl hj)) b o hj'
  obtain ⟨e,r₁,r₂,r₃,hkv⟩ := orient_six_edge (ring k)
    (hex k hki (.inr (.inl hk))) o a hk
  obtain ⟨v₀,v₁,v₂,v₃,hlv⟩ := orient_six_edge (ring l)
    (hex l hli (.inr (.inr (.inl hl)))) c₄ c₅ hl
  obtain ⟨w₀,w₁,w₂,w₃,hmv⟩ := orient_six_edge (ring m)
    (hex m hmi (.inr (.inr (.inr hm)))) c₅ c₆ hm
  refine ⟨j,k,l,m,?_,l₁,l₂,l₃,d,e,r₁,r₂,r₃,v₀,v₁,v₂,v₃,w₀,w₁,w₂,w₃,?_,hkv,hlv,hmv⟩
  · simp [List.nodup_cons,Ne.symm hji,Ne.symm hki,Ne.symm hli,Ne.symm hmi,hjk,hjl,hjm,hkl,hkm,hlm]
  · exact (ring_shift_to_front b l₁ l₂ l₃ d o).trans hjv

#print axioms select_oriented_hex_rings
end ChartGates
namespace ChartGates
universe u
variable {V : Type u} [BEq V] [LawfulBEq V]

theorem RingEquiv.touch_iff {p q : List V} (h : RingEquiv p q) (a b : V) :
    Touch p a b ↔ Touch q a b := by
  rw [touch_in_double,touch_in_double]
  exact h.edges.mem_iff

theorem filter_nodup_init (p : List V) (predicate : V→Bool) (h : p.Nodup) :
    (p.filter predicate).Nodup := by
  induction p with
  | nil => exact List.nodup_nil
  | cons a p ih =>
    obtain ⟨hn,hd⟩ := List.nodup_cons.mp h
    cases ha : predicate a
    · simpa [ha] using ih hd
    · simp only [List.filter_cons,ha,if_true, List.nodup_cons]
      exact ⟨fun hx => hn (List.mem_filter.mp hx).1,ih hd⟩

theorem proper_character (p q : List V) (hn : p.Nodup) :
    ProperFaces p q ↔
      (p.filter (fun x => q.contains x)).length≤2 ∧
      ∀ a b, a≠b → a∈p → a∈q → b∈p → b∈q → Touch p a b ∧ Touch q a b := by
  have hS := filter_nodup_init p (fun x => q.contains x) hn
  have spec : ∀ x, x∈p.filter (fun y => q.contains y) ↔ x∈p ∧ x∈q := by
    intro x
    simp [List.mem_filter]
  unfold ProperFaces
  generalize hgen : p.filter (fun x => q.contains x) = S at hS spec ⊢
  cases hz : S with
  | nil =>
    constructor
    · intro _
      refine ⟨by simp,?_⟩
      intro a b hne ha hqa hb hqb
      have gg := (spec a).mpr ⟨ha,hqa⟩
      rw [hz] at gg
      simp at gg
    · intro _; exact True.intro
  | cons c rest =>
    cases rest with
    | nil =>
      constructor
      · intro _
        refine ⟨by simp,?_⟩
        intro a b hne ha hqa hb hqb
        have ga := (spec a).mpr ⟨ha,hqa⟩
        have gb := (spec b).mpr ⟨hb,hqb⟩
        rw [hz] at ga gb
        exact False.elim (hne ((by simpa using ga : a=c).trans
          (by simpa using gb : b=c).symm))
      · intro _; exact True.intro
    | cons d tail =>
      cases tail with
      | nil =>
        constructor
        · intro hh
          refine ⟨by simp,?_⟩
          intro a b hne ha hqa hb hqb
          have ga := (spec a).mpr ⟨ha,hqa⟩
          have gb := (spec b).mpr ⟨hb,hqb⟩
          rw [hz] at ga gb
          simp only [List.mem_cons,List.not_mem_nil,or_false] at ga gb
          rcases ga with rfl|rfl <;> rcases gb with rfl|rfl
          · exact False.elim (hne rfl)
          · exact hh
          · exact ⟨hh.1.symm,hh.2.symm⟩
          · exact False.elim (hne rfl)
        · intro hh
          have mc : c∈S := hz.symm ▸ (by simp : c∈[c,d])
          have md : d∈S := hz.symm ▸ (by simp : d∈[c,d])
          have hcd : c≠d := by simpa [hz,List.nodup_cons] using hS
          exact hh.2 _ _ hcd ((spec _).mp mc).1 ((spec _).mp mc).2
            ((spec _).mp md).1 ((spec _).mp md).2
      | cons e tail =>
        simp

theorem proper_oriented {p p' q q' : List V} (hp : RingEquiv p' p) (hq : RingEquiv q' q)
    (hn : p.Nodup) (h : ProperFaces p q) : ProperFaces p' q' := by
  have h0 := (proper_character p q hn).mp h
  apply (proper_character p' q' (hp.vertices.symm.nodup hn)).mpr
  constructor
  · have hmatch : p'.filter (fun x => q'.contains x) =
        p'.filter (fun x => q.contains x) := by
      apply List.filter_congr
      intro x hx
      have hk : q'.contains x = true ↔ q.contains x = true := by
        rw [List.contains_iff_mem,List.contains_iff_mem]
        exact hq.vertices.mem_iff
      cases h1 : q'.contains x <;> cases h2 : q.contains x <;> simp_all
    rw [hmatch,(hp.vertices.filter (fun x => q.contains x)).length_eq]
    exact h0.1
  · intro a b hne ha hqa hb hqb
    have hr := h0.2 a b hne (hp.vertices.mem_iff.mp ha) (hq.vertices.mem_iff.mp hqa)
      (hp.vertices.mem_iff.mp hb) (hq.vertices.mem_iff.mp hqb)
    exact ⟨(hp.touch_iff _ _).mpr hr.1,(hq.touch_iff _ _).mpr hr.2⟩

theorem undirected_edge_count {p q : List V} (h : RingEquiv p q) (a b : V) :
     ((rawPairs p).filter (edgeMatch a b)).length =
     ((rawPairs q).filter (edgeMatch a b)).length := by
  have hdouble (s : List V) :
      ((doubleEdges s).filter (edgeMatch a b)).length =
        2*((rawPairs s).filter (edgeMatch a b)).length := by
    rw [doubleEdges,List.filter_append,List.length_append,filter_count_map]
    have hm : (fun x : V×V => edgeMatch a b x.swap) = edgeMatch a b := by
      funext x
      simp only [edgeMatch,Prod.fst_swap,Prod.snd_swap]
      rw [Bool.and_comm (x.2==a),Bool.and_comm (x.2==b),Bool.or_comm]
    rw [hm]
    omega
  have hc := h.edges.countP_eq (edgeMatch a b)
  rw [List.countP_eq_length_filter,List.countP_eq_length_filter,hdouble,hdouble] at hc
  omega

#print axioms proper_oriented
#print axioms undirected_edge_count
end ChartGates
namespace ChartGates
universe u
variable {V : Type u} [BEq V] [LawfulBEq V]

theorem WedgeConflict.symm {a b : (V×V)×V} (h : WedgeConflict a b) :
    WedgeConflict b a := by
  refine ⟨h.1.symm,?_⟩
  rcases h.2 with h|h
  · exact .inl ⟨h.1.symm,h.2.symm⟩
  · exact .inr ⟨h.2.symm,h.1.symm⟩

theorem WedgeConflict.trans {a b c : (V×V)×V} (h : WedgeConflict a b)
    (k : WedgeConflict b c) : WedgeConflict a c := by
  refine ⟨h.1.trans k.1,?_⟩
  rcases h.2 with h|h <;> rcases k.2 with k|k
  · exact .inl ⟨h.1.trans k.1,h.2.trans k.2⟩
  · exact .inr ⟨h.1.trans k.1,h.2.trans k.2⟩
  · exact .inr ⟨h.1.trans k.2,h.2.trans k.1⟩
  · exact .inl ⟨h.1.trans k.2,h.2.trans k.1⟩

theorem RingEquiv.wedge_original {p q : List V} (h : RingEquiv p q)
    (w : (V×V)×V) (hm : w∈rawWedges p) :
    ∃ x∈rawWedges q, WedgeConflict w x := by
  have hh : w∈doubleWedges q := h.wedges.mem_iff.mp (List.mem_append.mpr (.inl hm))
  rcases List.mem_append.mp hh with he | he
  · exact ⟨w,he,⟨rfl,.inl ⟨rfl,rfl⟩⟩⟩
  · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp he
    exact ⟨x,hx,⟨rfl,.inr ⟨rfl,rfl⟩⟩⟩

theorem rawWedges_pairwise (p : List V) (hlen : p.length=6) (hn : p.Nodup) :
    (rawWedges p).Pairwise (fun a b => ¬ WedgeConflict a b) := by
  obtain ⟨a,b,c,d,e,f,rfl⟩ := length_six_form p hlen
  have hc : ((rawWedges [a,b,c,d,e,f]).map (fun x => x.1.1)).Nodup := by
    change [b,c,d,e,f,a].Nodup
    exact (List.perm_append_singleton a [b,c,d,e,f]).symm.nodup hn
  exact pairwise_map_transfer _ _ _ _ hc (fun _ _ hn h => hn h.1)

inductive OrientedList : List (List V) → List (List V) → Prop where
  | nil : OrientedList [] []
  | cons {p q : List V} {P Q : List (List V)} :
      RingEquiv p q → OrientedList P Q → OrientedList (p::P) (q::Q)

theorem OrientedList.face_original {P Q : List (List V)} (h : OrientedList P Q)
    (p : List V) (hp : p∈P) : ∃q∈Q, RingEquiv p q := by
  induction h with
  | nil => simp at hp
  | @cons a b A B hab htail ih =>
    rcases List.mem_cons.mp hp with h₁ | h₂
    · subst p
      exact ⟨b,by simp,hab⟩
    · obtain ⟨q,hq,he⟩ := ih h₂
      exact ⟨q,List.mem_cons_of_mem _ hq,he⟩

theorem OrientedList.wedge_original {P Q : List (List V)} (h : OrientedList P Q)
    (w : (V×V)×V) (hw : w∈P.flatMap rawWedges) :
    ∃ x∈Q.flatMap rawWedges,WedgeConflict w x := by
  obtain ⟨p,hp,hw⟩ := List.mem_flatMap.mp hw
  obtain ⟨q,hq,he⟩ := h.face_original p hp
  obtain ⟨x,hx,hc⟩ := he.wedge_original w hw
  exact ⟨x,List.mem_flatMap.mpr ⟨q,hq,hx⟩,hc⟩

theorem OrientedList.edge_count {P Q : List (List V)} (h : OrientedList P Q) (a b : V) :
    ((P.flatMap rawPairs).filter (edgeMatch a b)).length =
    ((Q.flatMap rawPairs).filter (edgeMatch a b)).length := by
  induction h with
  | nil => rfl
  | cons h₀ ht ih =>
    simp only [List.flatMap_cons,List.filter_append,List.length_append]
    rw [undirected_edge_count h₀ a b,ih]

theorem rules_tail (R : V→V→Prop) (q : List V) (Q : List (List V))
    (h : FacialRules R (q::Q)) : FacialRules R Q := by
  constructor
  · intro p hp; exact h.rings p (List.mem_cons_of_mem _ hp)
  · exact (List.pairwise_cons.mp h.proper).2
  · have hw := h.wedges
    rw [List.flatMap_cons] at hw
    exact (List.pairwise_append.mp hw).2.1
  · intro a b
    have he := h.edges a b
    rw [List.flatMap_cons,List.filter_append,List.length_append] at he
    omega
  · intro p hp a b he
    exact h.adjacency p (List.mem_cons_of_mem _ hp) a b he

theorem OrientedList.rules {P Q : List (List V)} (h : OrientedList P Q)
    (R : V→V→Prop) (hs : ∀ a b, R a b→R b a)
    (hr : FacialRules R Q) : FacialRules R P := by
  induction h with
  | nil => exact hr
  | @cons p q P Q he ht ih =>
    have hh := rules_tail R q Q hr
    have htail := ih hh
    have hq := hr.rings q (by simp)
    have hpLen := he.vertices.length_eq.trans hq.1
    have hpNd := he.vertices.symm.nodup hq.2
    constructor
    · intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact ⟨hpLen,hpNd⟩
      · exact htail.rings a ha
    · apply List.pairwise_cons.mpr
      refine ⟨?_,htail.proper⟩
      intro a ha
      obtain ⟨b,hb,hbEq⟩ := ht.face_original a ha
      exact proper_oriented he hbEq hq.2 ((List.pairwise_cons.mp hr.proper).1 b hb)
    · rw [List.flatMap_cons]
      apply List.pairwise_append.mpr
      refine ⟨rawWedges_pairwise p hpLen hpNd,htail.wedges,?_⟩
      intro a ha b hb hc
      obtain ⟨x,hx,haX⟩ := he.wedge_original a ha
      obtain ⟨y,hy,hbY⟩ := ht.wedge_original b hb
      have hv := hr.wedges
      rw [List.flatMap_cons] at hv
      exact (List.pairwise_append.mp hv).2.2 x hx y hy
        (haX.symm.trans (hc.trans hbY))
    · intro a b
      rw [(OrientedList.cons he ht).edge_count a b]
      exact hr.edges a b
    · intro a ha b c hc
      rcases List.mem_cons.mp ha with rfl | ha
      · have ht := (he.touch_iff b c).mp (Or.inl hc)
        rcases ht with h | h
        · exact hr.adjacency q (by simp) b c h
        · exact hs _ _ (hr.adjacency q (by simp) c b h)
      · exact htail.adjacency a ha b c hc

#print axioms OrientedList.rules
end ChartGates
namespace ChartGates
universe u v
variable {V : Type u} {I : Type v} [BEq V] [LawfulBEq V]

/-- Local consequences of a cellular short-face incidence system, stated without
any manifold types. Incidence fields count actual ring occurrences, not numeric gates. -/
structure HexIncidence (R : V→V→Prop) (ring : I→List V) : Prop where
  simple : ∀ i, (ring i).length=6 → (ring i).Nodup
  oppositeSide : ∀ i a b, (ring i).length=6 → Touch (ring i) a b →
    ∃ j, j≠i ∧ Touch (ring j) a b
  proper : ∀ i j, i≠j → (ring i).length=6 → (ring j).length=6 →
    ProperFaces (ring i) (ring j)
  diskWedges : ∀ ids : List I, ids.Nodup → (∀ i∈ids,(ring i).length=6) →
    ((ids.map ring).flatMap rawWedges).Pairwise (fun a b => ¬WedgeConflict a b)
  sideMultiplicity : ∀ ids : List I, ids.Nodup → (∀ i∈ids,(ring i).length=6) →
    ∀ a b, (((ids.map ring).flatMap rawPairs).filter (edgeMatch a b)).length≤2
  adjacency : ∀ i a b, (a,b)∈rawPairs (ring i) → R a b

theorem HexIncidence.rules {R : V→V→Prop} {ring : I→List V} (h : HexIncidence R ring)
    (ids : List I) (hn : ids.Nodup) (hl : ∀ i∈ids,(ring i).length=6) :
    FacialRules R (ids.map ring) := by
  constructor
  · intro p hp
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hp
    exact ⟨hl i hi,h.simple i (hl i hi)⟩
  · apply pairwise_map_output
    induction ids with
    | nil => exact List.Pairwise.nil
    | cons i ids ih =>
      obtain ⟨hne,hn⟩ := List.nodup_cons.mp hn
      apply List.pairwise_cons.mpr
      refine ⟨?_,ih hn (fun j hj => hl j (List.mem_cons_of_mem _ hj))⟩
      intro j hj
      exact h.proper i j (fun he => hne (he.symm ▸ hj)) (hl i (by simp))
        (hl j (List.mem_cons_of_mem _ hj))
  · exact h.diskWedges ids hn hl
  · exact h.sideMultiplicity ids hn hl
  · intro p hp a b he
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hp
    exact h.adjacency i a b he

theorem RingEquiv.len {p q : List V} (h : RingEquiv p q) : p.length = q.length :=
    h.vertices.length_eq

theorem ringEquiv_refl (p : List V) : RingEquiv p p :=
  ⟨List.Perm.refl _,List.Perm.refl _,List.Perm.refl _⟩

theorem incidence_extracts_host_rings (R : V→V→Prop) (hs : ∀ a b,R a b→R b a)
    (ring : I→List V) (i : I) (o a c₄ c₅ c₆ b : V)
    (hc : ring i=[o,a,c₄,c₅,c₆,b])
    (h : HexIncidence R ring)
    (hex : ∀ j, j≠i →
       (Touch (ring j) o b ∨ Touch (ring j) o a ∨
        Touch (ring j) c₄ c₅ ∨ Touch (ring j) c₅ c₆) →
       (ring j).length=6) :
    ∃ j k l m : I, [i,j,k,l,m].Nodup ∧
    ∃ l₁ l₂ l₃ d e r₁ r₂ r₃ v₀ v₁ v₂ v₃ w₀ w₁ w₂ w₃ : V,
      RingEquiv [o,b,l₁,l₂,l₃,d] (ring j) ∧
      RingEquiv [o,e,r₁,r₂,r₃,a] (ring k) ∧
      RingEquiv [c₄,v₀,v₁,v₂,v₃,c₅] (ring l) ∧
      RingEquiv [c₅,w₀,w₁,w₂,w₃,c₆] (ring m) ∧
      FacialRules R [[o,a,c₄,c₅,c₆,b],[o,b,l₁,l₂,l₃,d],[o,e,r₁,r₂,r₃,a],
        [c₄,v₀,v₁,v₂,v₃,c₅],[c₅,w₀,w₁,w₂,w₃,c₆]] := by
  have hlen : (ring i).length=6 := by rw [hc];rfl
  have sides : RingSides ring i :=
    ⟨h.simple i hlen,fun a b => h.oppositeSide i a b hlen,fun j hj hl => h.proper i j
       (fun he => hj he.symm) hlen hl⟩
  obtain ⟨j,k,l,m,hnd,l₁,l₂,l₃,d,e,r₁,r₂,r₃,v₀,v₁,v₂,v₃,w₀,w₁,w₂,w₃,
          hj,hk,hl,hm⟩ := (select_oriented_hex_rings ring i o a c₄ c₅ c₆ b hc sides hex).witness
  refine ⟨j,k,l,m,hnd,l₁,l₂,l₃,d,e,r₁,r₂,r₃,v₀,v₁,v₂,v₃,w₀,w₁,w₂,w₃,hj,hk,hl,hm,?_⟩
  have hrules := h.rules [i,j,k,l,m] hnd (by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl
    · exact hlen
    · exact hj.len.symm
    · exact hk.len.symm
    · exact hl.len.symm
    · exact hm.len.symm)
  have h₀ : RingEquiv [o,a,c₄,c₅,c₆,b] (ring i) := hc.symm ▸ ringEquiv_refl _
  have H : OrientedList _ ([i,j,k,l,m].map ring) :=
    .cons h₀ (.cons hj (.cons hk (.cons hl (.cons hm .nil))))
  exact H.rules R hs hrules

#print axioms incidence_extracts_host_rings
end ChartGates
