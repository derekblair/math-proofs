namespace PetersenFivePathWord

variable {V : Type*}

/-- The unoriented consecutive edges of a literal path word. -/
def wordEdge (w : List V) (u v : V) : Prop :=
  ∃ (i : Nat) (h : i+1<w.length),
    ((w[i]'(by omega))=u ∧ w[i+1]=v) ∨
    ((w[i]'(by omega))=v ∧ w[i+1]=u)

theorem wordEdge_symm (w : List V) {u v : V} :
    wordEdge w u v → wordEdge w v u := by
  rintro ⟨i,h,step⟩
  exact ⟨i,h,step.symm⟩

theorem wordEdge_actual (w : List V) (R : V→V→Prop) (symm : Symmetric R)
    (chain : w.IsChain R) {u v : V} (e : wordEdge w u v) : R u v := by
  obtain ⟨i,hi,edge⟩ := e
  have f := List.isChain_iff_getElem.mp chain i hi
  rcases edge with h|h
  · simpa only [h.1,h.2] using f
  · exact symm (by simpa only [h.1,h.2] using f)

theorem wordEdge_degree_cap (w : List V) (nd : w.Nodup) (v a b c : V)
    (ea : wordEdge w v a) (eb : wordEdge w v b) (ec : wordEdge w v c) :
    a=b ∨ a=c ∨ b=c := by
  obtain ⟨i,hi,A⟩ := ea
  obtain ⟨j,hj,B⟩ := eb
  obtain ⟨k,hk,C⟩ := ec
  have next_eq {p q : Nat} {ph : p+1<w.length} {qh : q+1<w.length}
      (e : (w[p]'(by omega))=(w[q]'(by omega))) : w[p+1]=w[q+1] :=
    nd.getElem_inj.mpr (by have h := nd.getElem_inj.mp e; omega)
  have prev_eq {p q : Nat} {ph : p+1<w.length} {qh : q+1<w.length}
      (e : (w[p+1])=(w[q+1])) : (w[p]'(by omega))=(w[q]'(by omega)) :=
    nd.getElem_inj.mpr (by have h := nd.getElem_inj.mp e; omega)
  rcases A with A|A <;> rcases B with B|B <;> rcases C with C|C
  · exact Or.inl (A.2.symm.trans ((next_eq (A.1.trans B.1.symm)).trans B.2))
  · exact Or.inl (A.2.symm.trans ((next_eq (A.1.trans B.1.symm)).trans B.2))
  · exact Or.inr (Or.inl (A.2.symm.trans ((next_eq (A.1.trans C.1.symm)).trans C.2)))
  · exact Or.inr (Or.inr (B.1.symm.trans ((prev_eq (B.2.trans C.2.symm)).trans C.1)))
  · exact Or.inr (Or.inr (B.2.symm.trans ((next_eq (B.1.trans C.1.symm)).trans C.2)))
  · exact Or.inr (Or.inl (A.1.symm.trans ((prev_eq (A.2.trans C.2.symm)).trans C.1)))
  · exact Or.inl (A.1.symm.trans ((prev_eq (A.2.trans B.2.symm)).trans B.1))
  · exact Or.inl (A.1.symm.trans ((prev_eq (A.2.trans B.2.symm)).trans B.1))

theorem wordEdge_one_at_head (w : List V) (nd : w.Nodup) {v a b : V}
    (hv : w.head?=some v) (ea : wordEdge w v a) (eb : wordEdge w v b) :
    a=b := by
  have zero : 0<w.length := by
    cases w with
    | nil => simp at hv
    | cons u r => simp
  have hv' : w[0]=v := by
    cases w with
    | nil => simp at zero
    | cons u r =>
      simpa using hv
  have unique {x : V} (e : wordEdge w v x) :
      ∃ (i : Nat) (h : i+1<w.length), i=0 ∧ w[i+1]=x := by
    obtain ⟨i,h,eq|eq⟩ := e
    · exact ⟨i,h,nd.getElem_inj.mp (eq.1.trans hv'.symm),eq.2⟩
    · have bad : i+1=0 := nd.getElem_inj.mp (eq.2.trans hv'.symm)
      omega
  obtain ⟨i,hi,rfl,H⟩ := unique ea
  obtain ⟨j,hj,rfl,J⟩ := unique eb
  exact H.symm.trans J

theorem wordEdge_one_at_last (w : List V) (nd : w.Nodup) {v a b : V}
    (hv : w.getLast?=some v) (ea : wordEdge w v a) (eb : wordEdge w v b) :
    a=b := by
  have ne : w≠[] := by intro e; simp [e] at hv
  have pos : 0<w.length := List.length_pos_iff.mpr ne
  have lastEq : w[w.length-1]'(by omega)=v := by
    rw [←List.getLast_eq_getElem ne]
    exact Option.some.inj ((List.getLast?_eq_some_getLast ne).symm.trans hv)
  have unique {x : V} (e : wordEdge w v x) :
      ∃ (i : Nat) (h : i+1<w.length), i+1=w.length-1 ∧ (w[i]'(by omega))=x := by
    obtain ⟨i,h,eq|eq⟩ := e
    · have bad := nd.getElem_inj.mp (eq.1.trans lastEq.symm)
      exfalso; omega
    · exact ⟨i,h,nd.getElem_inj.mp (eq.2.trans lastEq.symm),eq.1⟩
  obtain ⟨i,hi,L,H⟩ := unique ea
  obtain ⟨j,hj,R,J⟩ := unique eb
  have eq : w[i]'(by omega)=w[j]'(by omega) := nd.getElem_inj.mpr (by omega)
  exact H.symm.trans (eq.trans J)

theorem wordEdge_mem (w : List V) {u v : V} (e : wordEdge w u v) : u∈w ∧ v∈w := by
  obtain ⟨i,h,eq|eq⟩ := e
  · exact ⟨List.mem_iff_getElem.mpr ⟨i,by omega,eq.1⟩,List.mem_iff_getElem.mpr ⟨i+1,h,eq.2⟩⟩
  · exact ⟨List.mem_iff_getElem.mpr ⟨i+1,h,eq.2⟩,List.mem_iff_getElem.mpr ⟨i,by omega,eq.1⟩⟩

theorem wordEdge_chain (w : List V) : w.IsChain (wordEdge w) := by
  apply List.isChain_iff_getElem.mpr
  intro i hi
  exact ⟨i,hi,Or.inl ⟨rfl,rfl⟩⟩

#print axioms wordEdge_one_at_last
#print axioms wordEdge_degree_cap
#print axioms wordEdge_one_at_head
end PetersenFivePathWord

namespace PetersenFiveBase

/-- Natural code of the matching anchor in the long graph. -/
def longOutsideAnchor (n s t i : Nat) : Nat :=
  if i=12 then s+60 else if i=13 then t+60 else outPort n 35 i

theorem long_outside_anchor_eq_assembly {n s t i : Nat}
    (hn : 71≤n) (hi : i<14) :
    longOutsideAnchor n s t i = oldOutsideAnchor (n-30) s t i+60 := by
  by_cases a : i=12
  · simp [longOutsideAnchor,oldOutsideAnchor,a]
  by_cases b : i=13
  · simp [longOutsideAnchor,oldOutsideAnchor,a,b]
  have il : i<12 := by omega
  have eq := outPort_contract hn il
  have lb := (ports_are_crossing_edges (n:=n) (l:=35) (by decide) (by omega) il).2.1
  unfold longOutsideAnchor oldOutsideAnchor
  simp only [ite_eq_right a,ite_eq_right b]
  omega

/-- Exact transport of the entire retained selected exterior path word. -/
theorem transported_exterior_chain_assembly {n : Nat} (hn : 71≤n)
    {s t:Fin (2*(n-30))}
    (p : (graph (n-30) (by omega)).Walk s t) (seg : List Nat)
    (ext : ∀ x∈seg, 10≤x) (chain : seg.IsChain (chosenBy p)) :
    (seg.map (·+60)).IsChain (allowed n) := by
  apply (List.isChain_map _).mpr
  apply List.isChain_iff_getElem.mpr
  intro k hk
  have e := List.isChain_iff_getElem.mp chain k hk
  have la := ext _ (List.mem_iff_getElem.mpr ⟨k,by omega,rfl⟩)
  have lb := ext _ (List.mem_iff_getElem.mpr ⟨k+1,hk,rfl⟩)
  have va : (seg[k]'(by omega))<2*(n-30) := by obtain ⟨a,_,_⟩ := e; exact a
  have vb : seg[k+1]<2*(n-30) := by obtain ⟨_,b,_⟩ := e; exact b
  apply (exterior_allowed hn (by omega) (by omega) (by omega) (by omega)).mpr
  simpa using chosen_allowed_of_nat e

#print axioms transported_exterior_chain_assembly
end PetersenFiveBase

namespace PetersenFivePump
open PetersenFivePathWord

private theorem all_but_final_assembly {D : Type*} (R : D→Prop) (Q : D→D→Prop)
    (w : List D) (chk : w.IsChain (fun x y => R x ∧ Q x y)) :
    ∀ x∈w, R x ∨ w.getLast?=some x := by
  induction w with
  | nil => simp
  | cons x rest ih =>
    cases rest with
    | nil => intro y yy; have e := List.mem_singleton.mp yy; simp [e]
    | cons y tail =>
      obtain ⟨hr,ht⟩ := List.isChain_cons_cons.mp chk
      intro b hb
      rcases List.mem_cons.mp hb with rfl|hb
      · exact Or.inl hr.1
      · simpa only [List.getLast?_cons_cons] using ih ht b hb

theorem actual_fragment_layout_assembly {l mask : Nat} {a : Array Nat} {g : StripFragment}
    (hl:5≤l) (h : actualFragment l mask a g) :
    g.vertices.head?=some (2*l+g.enter) ∧
    g.vertices.getLast?=some (2*l+g.exit) ∧ g.vertices.Nodup ∧
    (∀ x∈g.vertices, x<2*l ∨ x=2*l+g.enter ∨ x=2*l+g.exit) ∧
    g.vertices.IsChain (fun x y => x<2*l ∨ y<2*l) := by
  obtain ⟨u,tail,first,word,last,nd,chain⟩ := h
  have began := exitNbr_bounds (a:=a) hl (show u∈exitNbr l mask a g.enter by simp [first])
  rw [word]
  refine ⟨rfl,by simpa only [List.getLast?_cons_cons] using last,by simpa only [word] using nd,?_,?_⟩
  · intro x hx
    rcases List.mem_cons.mp hx with rfl|hr
    · exact Or.inr (Or.inl rfl)
    · rcases all_but_final_assembly (·<2*l) (fun a b => b∈insideNbr l mask _ a) _ chain x hr with low|e
      · exact Or.inl low
      · exact Or.inr (Or.inr (Option.some.inj (e.symm.trans last)))
  · exact List.IsChain.cons_cons (Or.inr began.2) (chain.imp (fun _ _ e => Or.inl e.1))

theorem actual_fragment_boundary_edge_assembly {l mask : Nat} {a : Array Nat} {g : StripFragment}
    (hl : 5≤l) (h : actualFragment l mask a g) {v w : Nat}
    (edge : wordEdge g.vertices v w) (outside : 2*l≤v) :
    w<2*l ∧ (v=2*l+g.enter ∨ v=2*l+g.exit) := by
  obtain ⟨_,_,_,mems,c⟩ := actual_fragment_layout_assembly hl h
  have one := wordEdge_actual g.vertices (fun x y => x<2*l ∨ y<2*l) (by intro x y h; exact h.symm) c edge
  have vm := (wordEdge_mem _ edge).1
  exact ⟨one.resolve_left (by omega), (mems v vm).resolve_left (by omega)⟩

#print axioms actual_fragment_layout_assembly
#print axioms actual_fragment_boundary_edge_assembly
end PetersenFivePump

namespace PetersenFiveBase
open PetersenFivePump PetersenFivePathWord

def liftedEdge (n : Nat) (hn : 71≤n) {s t:Fin (2*(n-30))}
    (p : (graph (n-30) (by omega)).Walk s t) (log : List StripFragment) (v w : Nat) : Prop :=
  (70≤v ∧ 70≤w ∧ chosenBy p (v-60) (w-60)) ∨
    ∃ g∈log, ∃ i j, wordEdge g.vertices i j ∧ decodeStrip n 35 i=v ∧ decodeStrip n 35 j=w

def joinedStripGraph (n : Nat) (hn : 71≤n) {s t:Fin (2*(n-30))}
    (p : (graph (n-30) (by omega)).Walk s t) (log : List StripFragment) :
    SimpleGraph (Fin (2*n)) where
  Adj v w := allowed n v.val w.val ∧ liftedEdge n hn p log v.val w.val
  symm := by
    constructor
    intro v w h
    refine ⟨allowed_symmetric n h.1,?_⟩
    rcases h.2 with h|⟨g,gm,i,j,e,vi,wj⟩
    · exact Or.inl ⟨h.2.1,h.1,chosen_flip p h.2.2⟩
    · exact Or.inr ⟨g,gm,j,i,wordEdge_symm _ e,wj,vi⟩
  loopless := by
    constructor
    intro v h
    exact (graph n (by omega)).loopless.irrefl v h.1

theorem joined_graph_edge_le_assembly {n : Nat} (hn : 71≤n) {s t:Fin (2*(n-30))}
    (p : (graph (n-30) (by omega)).Walk s t) (log : List StripFragment) :
    joinedStripGraph n hn p log ≤ graph n (by omega) := fun _ _ h => h.1

theorem old_chosen_code_as_wordEdge_assembly {n : Nat} {hn : 12≤n} {s t:Fin (2*n)}
    (p : (graph n hn).Walk s t) {u v : Nat} (e : chosenBy p u v) :
    wordEdge (oldVertices p) u v := by
  obtain ⟨_,_,⟨j,lj,w⟩⟩ := e
  have jk : j+1<(oldVertices p).length := by
    rw [oldVertices,List.length_map,p.length_support]
    omega
  refine ⟨j,jk,?_⟩
  have valAt (k : Nat) (kp:k≤p.length) :
      (oldVertices p)[k]'(by rw [oldVertices,List.length_map,p.length_support]; omega)
        = (p.getVert k).val := by
    rw [p.getVert_eq_support_getElem kp]
    exact List.getElem_map Fin.val
  rw [valAt j (by omega),valAt (j+1) (by omega)]
  rcases w with a|a
  · exact Or.inl ⟨congrArg Fin.val a.1,congrArg Fin.val a.2⟩
  · exact Or.inr ⟨congrArg Fin.val a.1,congrArg Fin.val a.2⟩

theorem admissible_old_graph_word_assembly {n : Nat} {hn : 12≤n} {s t:Fin (2*n)}
    (p : (graph n hn).Walk s t) :
    (oldVertices p).head?=some s.val ∧ (oldVertices p).getLast?=some t.val := by
  constructor
  · rw [oldVertices,List.head?_map,List.head?_eq_some_head p.support_ne_nil,p.head_support]
    rfl
  · rw [oldVertices,List.getLast?_map,List.getLast?_eq_some_getLast p.support_ne_nil,p.getLast_support]
    rfl

/-- The long selected graph retains every old exterior chosen edge. -/
theorem inherited_exterior_selected_assembly {n : Nat} (hn : 71≤n) {s t:Fin (2*(n-30))}
    (p : (graph (n-30) (by omega)).Walk s t) (log : List StripFragment)
    (u v : Fin (2*n)) (hu:70≤u.val) (hv:70≤v.val)
    (e : chosenBy p (u.val-60) (v.val-60)) :
    (joinedStripGraph n hn p log).Adj u v := by
  exact ⟨(exterior_allowed hn hu hv u.isLt v.isLt).mpr (chosen_allowed_of_nat e),Or.inl ⟨hu,hv,e⟩⟩

private theorem mapped_wordEdge_assembly {A B : Type*} (f : A→B) (w : List A) {x y : A}
    (edge : wordEdge w x y) : wordEdge (w.map f) (f x) (f y) := by
  obtain ⟨i,h,e⟩ := edge
  refine ⟨i,by simpa using h,?_⟩
  simp only [List.getElem_map]
  rcases e with e|e
  · exact Or.inl ⟨congrArg f e.1,congrArg f e.2⟩
  · exact Or.inr ⟨congrArg f e.1,congrArg f e.2⟩

theorem decoded_fragment_selected_assembly {n mask : Nat} (hn : 71≤n) {s t:Fin (2*(n-30))}
    (p : (graph (n-30) (by omega)).Walk s t) (log : List StripFragment)
    (a : Array Nat) (g : StripFragment) (gm : g∈log) (frag : actualFragment 35 mask a g)
    (u v : Fin (2*n)) {i j : Nat}
    (ei : decodeStrip n 35 i=u.val) (ej : decodeStrip n 35 j=v.val)
    (e : wordEdge g.vertices i j) :
    (joinedStripGraph n hn p log).Adj u v := by
  have c := decoded_fragment_chain (n:=n) (by decide : 5≤35) (by omega) g frag
  have b := wordEdge_actual _ (allowed n) (allowed_symmetric n) c (mapped_wordEdge_assembly _ _ e)
  exact ⟨by simpa only [ei,ej] using b,Or.inr ⟨g,gm,i,j,e,ei,ej⟩⟩

#print axioms decoded_fragment_selected_assembly
#print axioms old_chosen_code_as_wordEdge_assembly
end PetersenFiveBase

namespace PetersenFiveSpliceAssembly

theorem reachable_along_word {V : Type*} (G : SimpleGraph V) (w : List V)
    (c : w.IsChain G.Adj) : ∀ a∈w, ∀ b∈w, G.Reachable a b := by
  have first (x : V) (xs : List V) (h : (x::xs).IsChain G.Adj) :
      ∀ y∈x::xs, G.Reachable x y := by
    induction xs generalizing x with
    | nil => intro y hy; have e := List.mem_singleton.mp hy; subst y; exact .rfl
    | cons z zs ih =>
      obtain ⟨e,rest⟩ := List.isChain_cons_cons.mp h
      intro y hy
      rcases List.mem_cons.mp hy with rfl|hy
      · exact .rfl
      · exact e.reachable.trans (ih z rest y hy)
  cases w with
  | nil => simp
  | cons x xs =>
    intro a am b bm
    exact (first x xs c a am).symm.trans (first x xs c b bm)

end PetersenFiveSpliceAssembly

namespace PetersenFiveBase
open PetersenFivePump PetersenFivePathWord

def liftCode (n : Nat) (hn : 71≤n) (x : Nat) : Fin (2*n) :=
  ⟨x%(2*n),Nat.mod_lt _ (by omega)⟩

theorem lift_code_val_assembly {n : Nat} (hn : 71≤n) {x : Nat} (hx:x<2*n) :
    (liftCode n hn x).val=x := Nat.mod_eq_of_lt hx

theorem old_path_codes_bounded_assembly {n : Nat} {hn : 12≤n} {s t:Fin (2*n)}
    (p : (graph n hn).Walk s t) (x : Nat) (h : x∈oldVertices p) :
    x<2*n := by
  obtain ⟨u,_,rfl⟩ := List.mem_map.mp h
  exact u.isLt

/-- The long selected graph contains the transported exterior segment,
not merely an ambient Petersen walk. -/
theorem transported_exterior_selected_chain_assembly {n : Nat} (hn : 71≤n)
    {s t:Fin (2*(n-30))} (p : (graph (n-30) (by omega)).Walk s t)
    (log : List StripFragment) (seg : List Nat)
    (ext : ∀ x∈seg, 10≤x) (valid : ∀ x∈seg, x<2*(n-30))
    (chain : seg.IsChain (chosenBy p)) :
    (seg.map (fun x => liftCode n hn (x+60))).IsChain (joinedStripGraph n hn p log).Adj := by
  apply (List.isChain_map _).mpr
  apply List.isChain_iff_getElem.mpr
  intro k hk
  have aM : (seg[k]'(by omega))∈seg := List.mem_iff_getElem.mpr ⟨k,by omega,rfl⟩
  have bM : seg[k+1]∈seg := List.mem_iff_getElem.mpr ⟨k+1,hk,rfl⟩
  have al := ext _ aM
  have bl := ext _ bM
  have ab := valid _ aM
  have bb := valid _ bM
  have e := List.isChain_iff_getElem.mp chain k hk
  apply inherited_exterior_selected_assembly hn p log
  · rw [lift_code_val_assembly hn (by omega)]; omega
  · rw [lift_code_val_assembly hn (by omega)]; omega
  · rw [lift_code_val_assembly hn (by omega),lift_code_val_assembly hn (by omega)]
    simpa using e

theorem transported_exterior_reach_assembly {n : Nat} (hn : 71≤n)
    {s t:Fin (2*(n-30))} (p : (graph (n-30) (by omega)).Walk s t)
    (log : List StripFragment) (seg : List Nat)
    (ext : ∀ x∈seg, 10≤x) (valid : ∀ x∈seg, x<2*(n-30))
    (chain : seg.IsChain (chosenBy p)) (u v : Nat)
    (um : u∈seg) (vm : v∈seg) :
    (joinedStripGraph n hn p log).Reachable (liftCode n hn (u+60)) (liftCode n hn (v+60)) := by
  have h := transported_exterior_selected_chain_assembly hn p log seg ext valid chain
  refine PetersenFiveSpliceAssembly.reachable_along_word _ _ h _ ?_ _ ?_
  · exact List.mem_map.mpr ⟨u,um,rfl⟩
  · exact List.mem_map.mpr ⟨v,vm,rfl⟩

private theorem fragment_code_bound_assembly {l m : Nat} {a : Array Nat} {g : StripFragment}
    (hl:5≤l) (p : actualFragment l m a g) {x : Nat} (xm:x∈g.vertices) : x<2*l+12 := by
  have shape := actual_fragment_layout_assembly hl p
  have ep := actualFragment_endpoints hl p
  rcases shape.2.2.2.1 x xm with i|i|i <;> omega

theorem decoded_replacement_reach_assembly {n m : Nat} (hn : 71≤n)
    {s t:Fin (2*(n-30))} (p : (graph (n-30) (by omega)).Walk s t)
    (log : List StripFragment) (g : StripFragment) (gm : g∈log)
    {a : Array Nat} (frag : actualFragment 35 m a g) {i j : Nat}
    (im : i∈g.vertices) (jm : j∈g.vertices) :
    (joinedStripGraph n hn p log).Reachable
      (liftCode n hn (decodeStrip n 35 i)) (liftCode n hn (decodeStrip n 35 j)) := by
  let G := joinedStripGraph n hn p log
  let f := fun i => liftCode n hn (decodeStrip n 35 i)
  have bounded (x : Nat) (hx:x∈g.vertices) : decodeStrip n 35 x<2*n :=
    decodeStrip_bound (by decide) (by omega) (fragment_code_bound_assembly (by decide) frag hx)
  have c : (g.vertices.map f).IsChain G.Adj := by
    apply (List.isChain_map _).mpr
    refine (wordEdge_chain _).imp (fun x y e => ?_)
    obtain ⟨xm,ym⟩ := wordEdge_mem _ e
    exact decoded_fragment_selected_assembly hn p log _ g gm frag (f x) (f y)
      (lift_code_val_assembly hn (bounded x xm)).symm
      (lift_code_val_assembly hn (bounded y ym)).symm e
  exact PetersenFiveSpliceAssembly.reachable_along_word G _ c (f i) (List.mem_map.mpr ⟨i,im,rfl⟩)
    (f j) (List.mem_map.mpr ⟨j,jm,rfl⟩)

#print axioms transported_exterior_reach_assembly
#print axioms decoded_replacement_reach_assembly
end PetersenFiveBase

namespace PetersenFiveBase
open PetersenFivePump PetersenFivePathWord

abbrev longFragmentEdge (n : Nat) (log : List StripFragment) (v w : Nat) : Prop :=
  ∃ g∈log, ∃ i j, wordEdge g.vertices i j ∧ decodeStrip n 35 i=v ∧ decodeStrip n 35 j=w

private theorem separate_members_assembly (log : List StripFragment)
    (sep : log.Pairwise (fun g h => ∀ z∈g.vertices, z∉h.vertices))
    {g h : StripFragment} (gm:g∈log) (hm:h∈log) (ne:g≠h) :
    ∀ z∈g.vertices, z∉h.vertices := by
  induction log with
  | nil => simp at gm
  | cons f fs ih =>
    have a := (List.pairwise_cons.mp sep).1
    have b := (List.pairwise_cons.mp sep).2
    rcases List.mem_cons.mp gm with eg|mg <;> rcases List.mem_cons.mp hm with eh|mh
    · exact (ne (eg.trans eh.symm)).elim
    · subst g
      exact a _ mh
    · subst h
      intro z zm hz
      exact a _ mg z hz zm
    · exact ih b mg mh

private theorem fiber_at_source_assembly {n m : Nat} (hn : 71≤n)
    (log : List StripFragment) {data : Array Nat}
    (forms : ∀ g∈log, actualFragment 35 m data g)
    (sep : log.Pairwise (fun g h => ∀ z∈g.vertices, z∉h.vertices))
    {g h : StripFragment} (gm:g∈log) (hm:h∈log) {i j : Nat}
    (im:i∈g.vertices) (jm:j∈h.vertices) (e : decodeStrip n 35 i=decodeStrip n 35 j) :
    g=h ∧ i=j := by
  have eq := decoded_strip_injective (l:=35) (by decide) (by omega)
    (fragment_code_bound_assembly (by decide) (forms g gm) im)
    (fragment_code_bound_assembly (by decide) (forms h hm) jm) e
  refine ⟨?_,eq⟩
  by_contra different
  exact separate_members_assembly log sep gm hm different i im (eq.symm ▸ jm)

theorem fragment_selected_degree_cap_assembly {n m : Nat} (hn : 71≤n)
    (log : List StripFragment) {data : Array Nat}
    (forms : ∀ g∈log, actualFragment 35 m data g)
    (sep : log.Pairwise (fun g h => ∀ z∈g.vertices, z∉h.vertices))
    {v a b c : Nat}
    (ea : longFragmentEdge n log v a) (eb : longFragmentEdge n log v b)
    (ec : longFragmentEdge n log v c) :
    a=b ∨ a=c ∨ b=c := by
  obtain ⟨g,gm,i,x,ex,ex1,ex2⟩ := ea
  obtain ⟨h,hm,j,y,ey,ey1,ey2⟩ := eb
  obtain ⟨k,km,l,z,ez,ez1,ez2⟩ := ec
  have im := (wordEdge_mem _ ex).1
  obtain ⟨rfl,rfl⟩ := fiber_at_source_assembly hn log forms sep gm hm im
    (wordEdge_mem _ ey).1 (ex1.trans ey1.symm)
  obtain ⟨rfl,rfl⟩ := fiber_at_source_assembly hn log forms sep gm km im
    (wordEdge_mem _ ez).1 (ex1.trans ez1.symm)
  have nd := (actual_fragment_layout_assembly (by decide) (forms g gm)).2.2.1
  rcases wordEdge_degree_cap _ nd i x y z ex ey ez with q|q|q
  · exact Or.inl (ex2.symm.trans ((congrArg (decodeStrip n 35) q).trans ey2))
  · exact Or.inr (Or.inl (ex2.symm.trans ((congrArg (decodeStrip n 35) q).trans ez2)))
  · exact Or.inr (Or.inr (ey2.symm.trans ((congrArg (decodeStrip n 35) q).trans ez2)))

theorem fragment_selected_one_outside_assembly {n m : Nat} (hn : 71≤n)
    (log : List StripFragment) {data : Array Nat}
    (forms : ∀ g∈log, actualFragment 35 m data g)
    (sep : log.Pairwise (fun g h => ∀ z∈g.vertices, z∉h.vertices))
    {v a b : Nat} (vout:70≤v)
    (ea : longFragmentEdge n log v a) (eb : longFragmentEdge n log v b) :
    a=b := by
  obtain ⟨g,gm,i,x,ex,ex1,ex2⟩ := ea
  obtain ⟨h,hm,j,y,ey,ey1,ey2⟩ := eb
  obtain ⟨rfl,rfl⟩ := fiber_at_source_assembly hn log forms sep gm hm
    (wordEdge_mem _ ex).1 (wordEdge_mem _ ey).1 (ex1.trans ey1.symm)
  have io : 70 ≤ i := by
    by_contra lo
    have ii : i<2*35 := by omega
    simp [decodeStrip,ii] at ex1
    omega
  obtain ⟨head,last,nd,_,_⟩ := actual_fragment_layout_assembly (by decide) (forms g gm)
  obtain ⟨_,ih|ih⟩ := actual_fragment_boundary_edge_assembly (by decide) (forms g gm) ex (by omega)
  · have eq := wordEdge_one_at_head _ nd (by simpa [ih] using head) ex ey
    exact ex2.symm.trans ((congrArg (decodeStrip n 35) eq).trans ey2)
  · have eq := wordEdge_one_at_last _ nd (by simpa [ih] using last) ex ey
    exact ex2.symm.trans ((congrArg (decodeStrip n 35) eq).trans ey2)

#print axioms fragment_selected_degree_cap_assembly
#print axioms fragment_selected_one_outside_assembly
end PetersenFiveBase

namespace PetersenFiveBase
open PetersenFivePump PetersenFivePathWord

theorem old_shadow_of_exterior_neighbor_assembly {n m : Nat} (hn : 71≤n)
    {s t:Fin (2*(n-30))} (p : (graph (n-30) (by omega)).Walk s t)
    (log : List StripFragment) {data : Array Nat} (M P : Array Nat)
    (forms : ∀ g∈log, actualFragment 35 m data g)
    (same : ∀ i, supported M i ↔ supported P i)
    (ports : ∀ i<12, P[i]!<12 ↔ ∃ g∈log, g.enter=i ∨ g.exit=i)
    (old : ∀ i<12, supported M i ↔ chosenBy p (inPort 5 i) (outPort (n-30) 5 i))
    {v w : Fin (2*n)} (vout : 70≤v.val) (edge : (joinedStripGraph n hn p log).Adj v w) :
    ∃ u, chosenBy p (v.val-60) u ∧
      ((70≤w.val ∧ u=w.val-60) ∨ (w.val<70 ∧ u<10)) := by
  rcases edge.2 with e|⟨g,gm,i,j,st,vi,wj⟩
  · exact ⟨w.val-60,e.2.2,Or.inl ⟨e.2.1,rfl⟩⟩
  have gi := forms g gm
  have io : 70 ≤ i := by
    by_contra no
    have il : i<2*35 := by omega
    simp [decodeStrip,il] at vi
    omega
  obtain ⟨jb,role⟩ := actual_fragment_boundary_edge_assembly (by decide) gi st (by omega)
  let r := i-70
  have lim : r<12 := by
    have bounds := (actualFragment_endpoints (by decide) gi)
    rcases role with h|h <;> dsimp [r] <;> omega
  have namedPort : g.enter=r ∨ g.exit=r := by
    rcases role with e|e <;> dsimp [r] <;> omega
  have code : outPort n 35 r=v.val := by
    simpa [decodeStrip,show ¬i<2*35 by omega,r] using vi
  have dest : w.val<70 := by
    have q : j<2*35 := jb
    simp [decodeStrip,q] at wj
    omega
  have used : supported P r := Or.inl ⟨lim,(ports r lim).mpr ⟨g,gm,namedPort⟩⟩
  have prev := (old r lim).mp ((same r).mpr used)
  have contract := outPort_contract hn lim
  have here : outPort (n-30) 5 r = v.val-60 := by rw [←contract,code]
  have inSmall := (ports_are_crossing_edges (n:=n-30) (l:=5) (by decide) (by omega) lim).1
  exact ⟨inPort 5 r,by rw [←here]; exact chosen_flip p prev,Or.inr ⟨dest,by omega⟩⟩

theorem joined_exterior_fiber_inj_assembly {n m : Nat} (hn : 71≤n)
    {s t:Fin (2*(n-30))} (p : (graph (n-30) (by omega)).Walk s t)
    (log : List StripFragment) {data : Array Nat}
    (forms : ∀ g∈log, actualFragment 35 m data g)
    (sep : log.Pairwise (fun g h => ∀ z∈g.vertices, z∉h.vertices))
    {v a b : Fin (2*n)} (vout:70≤v.val)
    (va : (joinedStripGraph n hn p log).Adj v a) (vb : (joinedStripGraph n hn p log).Adj v b)
    {i j : Nat} (bi : (70≤a.val ∧ i=a.val-60) ∨ (a.val<70 ∧ i<10))
    (bj : (70≤b.val ∧ j=b.val-60) ∨ (b.val<70 ∧ j<10)) (eq : i=j) :
    a=b := by
  apply Fin.ext
  rcases bi with aa|aa <;> rcases bj with bb|bb
  · omega
  · omega
  · omega
  · have ta : longFragmentEdge n log v.val a.val := by
      rcases va.2 with old|new
      · have := old.2.1; omega
      · exact new
    have tb : longFragmentEdge n log v.val b.val := by
      rcases vb.2 with old|new
      · have := old.2.1; omega
      · exact new
    exact fragment_selected_one_outside_assembly hn log forms sep vout ta tb

theorem joined_degree_bounds_assembly {n m : Nat} (hn : 71≤n)
    {s t:Fin (2*(n-30))} (p : (graph (n-30) (by omega)).Walk s t) (hp:p.IsHamiltonian)
    (log : List StripFragment) {data : Array Nat} (M P : Array Nat)
    (forms : ∀ g∈log, actualFragment 35 m data g)
    (sep : log.Pairwise (fun g h => ∀ z∈g.vertices, z∉h.vertices))
    (same : ∀ i, supported M i ↔ supported P i)
    (ports : ∀ i<12, P[i]!<12 ↔ ∃ g∈log, g.enter=i ∨ g.exit=i)
    (old : ∀ i<12, supported M i ↔ chosenBy p (inPort 5 i) (outPort (n-30) 5 i)) :
    let G := joinedStripGraph n hn p log
    (∀ v a b c, G.Adj v a → G.Adj v b → G.Adj v c → a=b ∨ a=c ∨ b=c) ∧
    (∀ v, 70≤v.val → v.val-60=s.val → ∀ a b, G.Adj v a → G.Adj v b → a=b) ∧
    (∀ v, 70≤v.val → v.val-60=t.val → ∀ a b, G.Adj v a → G.Adj v b → a=b) := by
  let G := joinedStripGraph n hn p log
  have sh {v a : Fin (2*n)} (hv:70≤v.val) (e:G.Adj v a) :=
    old_shadow_of_exterior_neighbor_assembly hn p log M P forms same ports old hv e
  have inj {v a b : Fin (2*n)} (hv:70≤v.val) (ea:G.Adj v a) (eb:G.Adj v b)
      {i j:Nat} (hi : (70≤a.val ∧ i=a.val-60) ∨ (a.val<70 ∧ i<10))
      (hj : (70≤b.val ∧ j=b.val-60) ∨ (b.val<70 ∧ j<10)) (e:i=j) :=
    joined_exterior_fiber_inj_assembly hn p log forms sep hv ea eb hi hj e
  have nd := old_path_nodup p hp
  have both := admissible_old_graph_word_assembly p
  refine ⟨?_,?_,?_⟩
  · intro v a b c va vb vc
    by_cases out : 70≤v.val
    · obtain ⟨i,ei,ai⟩ := sh out va
      obtain ⟨j,ej,bj⟩ := sh out vb
      obtain ⟨k,ek,ck⟩ := sh out vc
      rcases wordEdge_degree_cap _ nd _ _ _ _
        (old_chosen_code_as_wordEdge_assembly p ei)
        (old_chosen_code_as_wordEdge_assembly p ej)
        (old_chosen_code_as_wordEdge_assembly p ek) with q|q|q
      · exact Or.inl (inj out va vb ai bj q)
      · exact Or.inr (Or.inl (inj out va vc ai ck q))
      · exact Or.inr (Or.inr (inj out vb vc bj ck q))
    · have strip {x : Fin (2*n)} (e : G.Adj v x) : longFragmentEdge n log v.val x.val := by
        rcases e.2 with h|h
        · exact (out h.1).elim
        · exact h
      rcases fragment_selected_degree_cap_assembly hn log forms sep (strip va) (strip vb) (strip vc) with e|e|e
      · exact Or.inl (Fin.ext e)
      · exact Or.inr (Or.inl (Fin.ext e))
      · exact Or.inr (Or.inr (Fin.ext e))
  · intro v out uv a b va vb
    obtain ⟨i,ei,ai⟩ := sh out va
    obtain ⟨j,ej,bj⟩ := sh out vb
    have head : (oldVertices p).head?=some (v.val-60) := by rw [uv]; exact both.1
    exact inj out va vb ai bj (wordEdge_one_at_head _ nd head
      (old_chosen_code_as_wordEdge_assembly p ei) (old_chosen_code_as_wordEdge_assembly p ej))
  · intro v out uv a b va vb
    obtain ⟨i,ei,ai⟩ := sh out va
    obtain ⟨j,ej,bj⟩ := sh out vb
    have tail : (oldVertices p).getLast?=some (v.val-60) := by rw [uv]; exact both.2
    exact inj out va vb ai bj (wordEdge_one_at_last _ nd tail
      (old_chosen_code_as_wordEdge_assembly p ei) (old_chosen_code_as_wordEdge_assembly p ej))

#print axioms joined_degree_bounds_assembly
end PetersenFiveBase

namespace PetersenFiveBase
open PetersenFivePump PetersenFivePathWord

theorem lifted_graph_has_hamilton_assembly {n m : Nat} (hn : 71≤n)
    {s t:Fin (2*(n-30))} (p : (graph (n-30) (by omega)).Walk s t)
    (hp : p.IsHamiltonian) (hs : 10≤s.val) (ht : 10≤t.val) (diff : s≠t)
    (log : List StripFragment) {data : Array Nat} (M P E : Array Nat)
    (forms : ∀ g∈log, actualFragment 35 m data g ∧ P[g.enter]! = g.exit ∧ P[g.exit]! = g.enter)
    (sep : log.Pairwise (fun g h => ∀ z∈g.vertices, z∉h.vertices))
    (covers : ∀ z<70, ∃ g∈log, z∈g.vertices)
    (same : ∀ i, supported M i ↔ supported P i)
    (ports : ∀ i<12, P[i]!<12 ↔ ∃ g∈log, g.enter=i ∨ g.exit=i)
    (old : ∀ i<12, supported M i ↔ chosenBy p (inPort 5 i) (outPort (n-30) 5 i))
    (ordered : ∀ i, i∈zipper 12 (orderedOldPairs p) ↔ supported M i)
    (matchE : ∀ q∈exteriorPairs 12 (orderedOldPairs p), E[q.1]! = q.2 ∧ E[q.2]! = q.1)
    (accept : explicitRoute P E=true) :
    ∃ w : (joinedStripGraph n hn p log).Walk (liftCode n hn (s.val+60)) (liftCode n hn (t.val+60)), w.IsHamiltonian := by
  let G := joinedStripGraph n hn p log
  let anchor := fun i => liftCode n hn (longOutsideAnchor n s.val t.val i)
  have basic (i : Nat) (h : supported P i) : i<14 := by
    rcases h with h|h|h <;> omega
  have outer (i : Nat) (h : i<12) :
      anchor i = liftCode n hn (decodeStrip n 35 (70+i)) := by
    have no : ¬70+i<2*35 := by omega
    simp [anchor,longOutsideAnchor,decodeStrip,no,show i≠12 by omega,show i≠13 by omega,
      show 70+i-2*35=i by omega]
  have innerPath (a b : Nat) (active : supported P a) (ab : a<12) (bb : b<12)
      (read : P[a]! = b) : supported P b ∧ G.Reachable (anchor a) (anchor b) := by
    have enabled : P[a]!<12 := by rw [read]; exact bb
    obtain ⟨g,gm,sel⟩ := (ports a ab).mp enabled
    obtain ⟨piece,re,rx⟩ := forms g gm
    have info := actualFragment_endpoints (by decide) piece
    rcases sel with ex|ex
    · have other : b=g.exit := read.symm.trans (ex ▸ re)
      have sb : supported P b := Or.inl ⟨bb,by rw [other,rx]; exact info.1⟩
      have path := decoded_replacement_reach_assembly hn p log g gm piece info.2.2.2.1 info.2.2.2.2
      exact ⟨sb,by rw [outer a ab,outer b bb,←ex,other]; exact path⟩
    · have other : b=g.enter := read.symm.trans (ex ▸ rx)
      have sb : supported P b := Or.inl ⟨bb,by rw [other,re]; exact info.2.1⟩
      have path := decoded_replacement_reach_assembly hn p log g gm piece info.2.2.2.2 info.2.2.2.1
      exact ⟨sb,by rw [outer a ab,outer b bb,←ex,other]; exact path⟩
  let Q := exteriorPairs 12 (orderedOldPairs p)
  have Qsupp (i : Nat) : i∈endpoints Q ↔ supported P i := by
    rw [show endpoints Q=zipper 12 (orderedOldPairs p) from endpoints_exteriorPairs ..]
    exact (ordered i).trans (same i)
  have Qreach (e : Nat×Nat) (em : e∈Q) : G.Reachable (anchor e.1) (anchor e.2) := by
    have boundA := basic _ ((Qsupp _).mp (mem_endpoints.mpr ⟨e,em,Or.inl rfl⟩))
    have boundB := basic _ ((Qsupp _).mp (mem_endpoints.mpr ⟨e,em,Or.inr rfl⟩))
    obtain ⟨seg,inc,head,tail,ext,chain,_⟩ := actual_exterior_segments_assembly p hp (by omega) hs ht e em
    have al := List.mem_of_mem_head? (show oldOutsideAnchor (n-30) s.val t.val e.1∈seg.head? by simp [head])
    have ar := List.mem_of_getLast? tail
    have path := transported_exterior_reach_assembly hn p log seg ext
      (fun z hh => old_path_codes_bounded_assembly p z (inc.sublist.subset hh)) chain _ _ al ar
    unfold anchor
    rw [long_outside_anchor_eq_assembly hn boundA,long_outside_anchor_eq_assembly hn boundB]
    exact path
  have outPath (a b : Nat) (used : supported P a) (ab : a<14) (read : E[a]! = b) :
      supported P b ∧ G.Reachable (anchor a) (anchor b) := by
    obtain ⟨e,em,eh⟩ := mem_endpoints.mp ((Qsupp a).mpr used)
    obtain ⟨ex,ey⟩ := matchE e em
    rcases eh with rfl|rfl
    · have eq := read.symm.trans ex
      rw [eq]
      exact ⟨(Qsupp _).mp (mem_endpoints.mpr ⟨e,em,Or.inr rfl⟩),Qreach e em⟩
    · have eq := read.symm.trans ey
      rw [eq]
      exact ⟨(Qsupp _).mp (mem_endpoints.mpr ⟨e,em,Or.inl rfl⟩),(Qreach e em).symm⟩
  have allReach (v : Fin (2*n)) : ∃ i, supported P i ∧ G.Reachable v (anchor i) := by
    by_cases right : 70≤v.val
    · have vb := v.isLt
      obtain ⟨i,seg,mi,vm,hh,ex,chain,inc⟩ := every_exterior_vertex_on_anchored_segment_assembly p hp
        (by omega) M old (v.val-60) (by omega) (by omega)
      have pi := (same i).mp mi
      have last := List.mem_of_mem_head? (show oldOutsideAnchor (n-30) s.val t.val i∈seg.head? by simp [hh])
      have path := transported_exterior_reach_assembly hn p log seg ex
        (fun z hh => old_path_codes_bounded_assembly p z (inc.sublist.subset hh)) chain _ _ vm last
      have ve : liftCode n hn (v.val-60+60)=v := by
        apply Fin.ext
        rw [lift_code_val_assembly hn (by omega)]; omega
      refine ⟨i,pi,?_⟩
      unfold anchor
      rw [long_outside_anchor_eq_assembly hn (basic i pi)]
      exact ve ▸ path
    · obtain ⟨g,gm,vm⟩ := covers v.val (by omega)
      obtain ⟨piece,read,_⟩ := forms g gm
      have info := actualFragment_endpoints (by decide) piece
      have path := decoded_replacement_reach_assembly hn p log g gm piece vm info.2.2.2.1
      have ve : liftCode n hn (decodeStrip n 35 v.val)=v := by
        apply Fin.ext
        change (liftCode n hn (decodeStrip n 35 v.val)).val=v.val
        simp [decodeStrip,show v.val<2*35 by omega,lift_code_val_assembly hn v.isLt]
      refine ⟨g.enter,Or.inl ⟨info.1,by rw [read]; exact info.2.1⟩,?_⟩
      rw [outer _ info.1]
      exact ve ▸ path
  obtain ⟨cap,src,dst⟩ := joined_degree_bounds_assembly hn p hp log M P
    (fun g gm => (forms g gm).1) sep same ports old
  have ss : (liftCode n hn (s.val+60)).val=s.val+60 := lift_code_val_assembly hn (by have := s.isLt; omega)
  have tt : (liftCode n hn (t.val+60)).val=t.val+60 := lift_code_val_assembly hn (by have := t.isLt; omega)
  have se : liftCode n hn (s.val+60)≠liftCode n hn (t.val+60) := by
    intro e
    have eq := congrArg Fin.val e
    rw [ss,tt] at eq
    exact diff (Fin.ext (by omega))
  exact PetersenFiveSplice.hamilton_of_checked_boundary_route P E anchor accept innerPath outPath allReach se
    (src _ (by omega) (by omega)) (dst _ (by omega) (by omega)) cap

#print axioms lifted_graph_has_hamilton_assembly
end PetersenFiveBase

namespace PetersenFiveBase
open PetersenFivePump

private theorem old_hamilton_terminals_ne_assembly {n : Nat} {hn : 12≤n} {s t:Fin (2*n)}
    (p : (graph n hn).Walk s t) (hp:p.IsHamiltonian) :
    s≠t := by
  intro eq
  have h := (SimpleGraph.Walk.isHamiltonian_iff_isPath_and_length_eq.mp hp).2
  simp only [Fintype.card_fin] at h
  have pos : 0<p.length := by omega
  have start : p.support[0]'(by rw [p.length_support]; omega)=s := by
    rw [←p.getVert_eq_support_getElem (by omega),p.getVert_zero]
  have final : p.support[p.length]'(by rw [p.length_support]; omega)=t := by
    rw [←p.getVert_eq_support_getElem (by omega),p.getVert_length]
  have z := hp.isPath.support_nodup.getElem_inj.mp (start.trans (eq.trans final.symm))
  omega

/-- Actual graph-level lifting for every endpoint-free strip. The only
input is acceptance of a finite catalogue of candidate expansion words. -/
theorem liftStrip_of_finite_certificates
    (catalogue : ∀ mask<64, ∃ codes : List (List Nat), test mask codes=true) :
    LiftStrip := by
  intro n hn s t hs ht old
  obtain ⟨p,hp⟩ := old
  have hS : 10≤s.val-60 := by omega
  have hT : 10≤t.val-60 := by omega
  have diff := old_hamilton_terminals_ne_assembly p hp
  obtain ⟨k,kb,M,E,word,literal,registered,joins,route,matchE,ports0,order⟩ :=
    actual_old_path_certifies_local_pump_assembly p hp (by omega) hS hT
  have mask := (actual_small_word_is_enumerated p hp hS hT).1
  obtain ⟨codes,cert⟩ := catalogue (shortInitial p) mask
  obtain ⟨data,dm,P,log,_,same,good,forms,covered,ports,separate⟩ :=
    local_paths_replacement (shortInitial p) k codes (shortAll p) M E
      cert kb word literal registered joins route
  obtain ⟨walk,walkH⟩ := lifted_graph_has_hamilton_assembly hn p hp hS hT diff log M P E forms
    separate covered same ports ports0 order matchE good
  let f := SimpleGraph.Hom.ofLE (joined_graph_edge_le_assembly hn p log)
  have injectiveF : Function.Injective f := fun _ _ e => e
  have hsEq : liftCode n hn (s.val-60+60)=s := by
    apply Fin.ext
    have sb := s.isLt
    rw [lift_code_val_assembly hn (by omega)]
    omega
  have htEq : liftCode n hn (t.val-60+60)=t := by
    apply Fin.ext
    have tb := t.isLt
    rw [lift_code_val_assembly hn (by omega)]
    omega
  have walkMap := SimpleGraph.Walk.isHamiltonian_iff_isPath_and_length_eq.mp walkH
  have isHam : (walk.map f).IsHamiltonian :=
    SimpleGraph.Walk.isHamiltonian_iff_isPath_and_length_eq.mpr
      ⟨(SimpleGraph.Walk.isPath_map_iff_of_injective injectiveF).mpr walkMap.1,by simpa using walkMap.2⟩
  let q := (walk.map f).copy hsEq htEq
  have qr := SimpleGraph.Walk.isHamiltonian_iff_isPath_and_length_eq.mp isHam
  exact ⟨q,SimpleGraph.Walk.isHamiltonian_iff_isPath_and_length_eq.mpr
    ⟨(SimpleGraph.Walk.isPath_copy _ _ _).mpr qr.1,by
      change ((walk.map f).copy hsEq htEq).length = _
      rw [SimpleGraph.Walk.length_copy]
      exact qr.2⟩⟩

#print axioms liftStrip_of_finite_certificates
end PetersenFiveBase
