namespace PetersenFivePump

theorem zipper_projection_assembly (v : Nat) (pairs : List (Nat×Nat)) :
    zipper v pairs=v::(endpoints pairs++[13]) := by
  induction pairs generalizing v with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨a,b⟩ := p
    rw [zipper,ih b]
    rfl

end PetersenFivePump

namespace PetersenFiveBase
open PetersenFiveCut PetersenFivePump

private theorem map_pair_endpoints_assembly {V : Type*} (f : V×V → Nat)
    (p : List ((V×V)×(V×V))) :
    endpoints (p.map (fun e => (f e.1,f e.2))) = (flattenPairs p).map f := by
  induction p with
  | nil => rfl
  | cons e rest ih =>
    change f e.1::f e.2::endpoints (rest.map (fun r => (f r.1,f r.2))) =
      f e.1::f e.2::(flattenPairs rest).map f
    rw [ih]

theorem old_boundary_outside_alternation_assembly {n : Nat} {hn : 12≤n} {s t:Fin (2*n)}
    (p : (graph n hn).Walk s t) (hs:10≤s.val) (ht:10≤t.val) :
    alternate shortInside false false (boundaryEdges shortInside (oldVertices p)) := by
  have he : (oldVertices p).head?=some s.val := by
    rw [oldVertices,List.head?_map,List.head?_eq_some_head p.support_ne_nil,p.head_support]
    rfl
  have hl : (oldVertices p).getLast?=some t.val := by
    rw [oldVertices,List.getLast?_map,List.getLast?_eq_some_getLast p.support_ne_nil,p.getLast_support]
    rfl
  cases eq : oldVertices p with
  | nil => simp [eq] at he
  | cons a rest =>
    have hA : a=s.val := by simpa [eq] using he
    have hZ : (a::rest).getLast (List.cons_ne_nil _ _)=t.val := by
      simpa [eq,List.getLast?_eq_some_getLast (List.cons_ne_nil a rest)] using hl
    have ha : shortInside a=false := by simp [shortInside,hA,show ¬s.val<10 by omega]
    have hz : shortInside ((a::rest).getLast (List.cons_ne_nil _ _))=false := by
      simp [shortInside,hZ,show ¬t.val<10 by omega]
    simpa only [ha,hz] using boundary_alternates shortInside a rest

noncomputable def orderedOldPairs {n : Nat} {hn : 12≤n} {s t:Fin (2*n)}
    (p : (graph n hn).Walk s t) : List (Nat×Nat) :=
    (alternatingPairs (boundaryEdges shortInside (oldVertices p))).map
      (fun ab => (oldPortLabel n ab.1,oldPortLabel n ab.2))

theorem actual_old_zipper_projection_assembly {n : Nat} {hn : 12≤n} {s t:Fin (2*n)}
    (p : (graph n hn).Walk s t) (hs:10≤s.val) (ht:10≤t.val) :
    zipper 12 (orderedOldPairs p)=
      12::((boundaryEdges shortInside (oldVertices p)).map (oldPortLabel n)++[13]) := by
  rw [zipper_projection_assembly,orderedOldPairs,map_pair_endpoints_assembly,
    (alternate_pairs_exact _ _ (old_boundary_outside_alternation_assembly p hs ht)).1]

theorem old_label_bound_assembly {n : Nat} {hn : 12≤n} {s t:Fin (2*n)}
    (p : (graph n hn).Walk s t) (room:15≤n) (i:Nat)
    (label : i∈(boundaryEdges shortInside (oldVertices p)).map (oldPortLabel n)) : i<12 := by
  obtain ⟨e,old,eq⟩ := List.mem_map.mp label
  obtain ⟨adj,diff⟩ := boundary_edges_are_actual shortInside (chosenBy p)
    (oldVertices p) (old_path_edges p) e old
  obtain ⟨small,_⟩ := old_cut_port_codes p room e.1 e.2 adj diff
  exact eq ▸ small

theorem exact_old_zipper_support_assembly {n : Nat} {hn : 12≤n} {s t:Fin (2*n)}
    (p : (graph n hn).Walk s t) (hp:p.IsHamiltonian) (room:15≤n)
    (hs:10≤s.val) (ht:10≤t.val) (M : Array Nat) (groups : List StripFragment)
    (cert : TraceInventory 5 (shortInitial p) (shortAll p).toArray groups)
    (values : ∀ g∈groups, M[g.enter]! = g.exit ∧ M[g.exit]! = g.enter)
    (absent : ∀ i<12, (∀ g∈groups, g.enter≠i ∧ g.exit≠i) → M[i]! = B) :
    (zipper 12 (orderedOldPairs p)).Nodup ∧ ∀ i, i∈zipper 12 (orderedOldPairs p) ↔ supported M i := by
  rw [actual_old_zipper_projection_assembly p hs ht]
  let C := (boundaryEdges shortInside (oldVertices p)).map (oldPortLabel n)
  have bound : ∀ i∈C, i<12 := old_label_bound_assembly p room
  have support (i : Nat) (il : i<12) : i∈C ↔ supported M i :=
    (old_cut_port_mem_iff p room i il).trans (trace_support_is_actual_cut p room M groups cert values absent i il).symm
  change (12::(C++[13])).Nodup ∧ _
  refine ⟨List.nodup_cons.mpr ⟨?_,?_⟩,?_⟩
  · intro h
    rcases List.mem_append.mp h with h|h
    · have := bound _ h; omega
    · simp at h
  · refine List.nodup_append.mpr ⟨ordered_old_port_labels_nodup p hp room,by simp,?_⟩
    intro a ha b hb bad
    have sa := bound a ha
    simp at hb
    omega
  · intro i
    change i∈12::(C++[13]) ↔ _
    rw [List.mem_cons,List.mem_append,List.mem_singleton]
    constructor
    · rintro (e|h|e)
      · exact Or.inr (Or.inl e)
      · exact (support _ (bound _ h)).mp h
      · exact Or.inr (Or.inr e)
    · rintro (small|e|e)
      · exact Or.inr (Or.inl ((support _ small.1).mpr (Or.inl small)))
      · exact Or.inl e
      · exact Or.inr (Or.inr e)

#print axioms exact_old_zipper_support_assembly
end PetersenFiveBase

namespace PetersenFiveCut

theorem same_label_eq_of_nodup_map_assembly {V W : Type*} (f : V→W) (xs : List V)
    (u : (xs.map f).Nodup) (a b : V) (ha:a∈xs) (hb:b∈xs) (eq:f a=f b) : a=b := by
  induction xs with
  | nil => simp at ha
  | cons x xs ih =>
    have nd := List.nodup_cons.mp u
    rcases List.mem_cons.mp ha with rfl|h <;> rcases List.mem_cons.mp hb with rfl|j
    · rfl
    · exact (nd.1 (List.mem_map.mpr ⟨b,j,eq.symm⟩)).elim
    · exact (nd.1 (List.mem_map.mpr ⟨a,h,eq⟩)).elim
    · exact ih nd.2 h j

theorem pairs_unique_by_entry_assembly {V : Type*} (p : List ((V×V)×(V×V)))
    (nd : (flattenPairs p).Nodup) {a b : (V×V)×(V×V)}
    (ha:a∈p) (hb:b∈p) (e:a.1=b.1) : a=b := by
  induction p with
  | nil => simp at ha
  | cons z zs ih =>
    change (z.1::z.2::flattenPairs zs).Nodup at nd
    have left := (List.nodup_cons.mp nd).1
    have rest := (List.nodup_cons.mp (List.nodup_cons.mp nd).2).2
    have entry {k : (V×V)×(V×V)} (h:k∈zs) : k.1∈flattenPairs zs := by
      exact List.mem_flatMap.mpr ⟨k,h,by simp⟩
    rcases List.mem_cons.mp ha with rfl|h <;> rcases List.mem_cons.mp hb with rfl|j
    · rfl
    · exact (left (List.mem_cons_of_mem _ (e.symm ▸ entry j))).elim
    · exact (left (List.mem_cons_of_mem _ (e ▸ entry h))).elim
    · exact ih rest h j

#print axioms same_label_eq_of_nodup_map_assembly
#print axioms pairs_unique_by_entry_assembly
end PetersenFiveCut

namespace PetersenFiveBase
open PetersenFiveCut PetersenFivePump

theorem actual_ordered_old_matching_assembly {n : Nat} {hn : 12≤n} {s t : Fin (2*n)}
    (p : (graph n hn).Walk s t) (hp : p.IsHamiltonian) (room : 15≤n)
    (hs:10≤s.val) (ht:10≤t.val) (M : Array Nat) (groups : List StripFragment)
    (cert : TraceInventory 5 (shortInitial p) (shortAll p).toArray groups)
    (real : ∀ run∈runs shortInside (oldVertices p), (∀ u∈run, u<10) →
      ∃ g∈groups, g.vertices=((10+g.enter)::run++[10+g.exit]) ∧
      (outPort n 5 g.enter :: run++[outPort n 5 g.exit]) <:+: oldVertices p)
    (values : ∀ g∈groups, M[g.enter]! = g.exit ∧ M[g.exit]! = g.enter) :
    interiorPairs M (orderedOldPairs p) := by
  let X := oldVertices p
  let crossed := boundaryEdges shortInside X
  let raw := alternatingPairs crossed
  have alt := old_boundary_outside_alternation_assembly p hs ht
  obtain ⟨flat,polar⟩ := alternate_pairs_exact shortInside crossed alt
  change flattenPairs raw=crossed at flat
  have ndLabel : (crossed.map (oldPortLabel n)).Nodup := ordered_old_port_labels_nodup p hp room
  have ndRaw : (flattenPairs raw).Nodup := by
    rw [flat]
    exact List.Nodup.of_map _ ndLabel
  have edgeMem (q : (Nat×Nat)×(Nat×Nat)) (qm:q∈raw) :
      q.1∈crossed ∧ q.2∈crossed := by
    rw [←flat]
    exact ⟨List.mem_flatMap.mpr ⟨q,qm,by simp⟩,List.mem_flatMap.mpr ⟨q,qm,by simp⟩⟩
  intro e em
  obtain ⟨Q,Qm,rfl⟩ := List.mem_map.mp em
  have orient := polar Q Qm
  let i := oldPortLabel n Q.1
  have mem1 := (edgeMem Q Qm).1
  have oldEdge := (boundary_edges_are_actual shortInside (chosenBy p) X (old_path_edges p) Q.1 mem1).1
  have codes := old_cut_port_codes p room Q.1.1 Q.1.2 oldEdge (by simp [orient.1,orient.2.1])
  have ib : i<12 := codes.1
  have core : inPort 5 i=Q.1.2 ∧ outPort n 5 i=Q.1.1 := by
    rcases codes.2 with h|h
    · have port := (ports_are_crossing_edges (n:=n) (l:=5) (by decide) (by omega) ib).1
      change inPort 5 i=Q.1.1 ∧ outPort n 5 i=Q.1.2 at h
      have e : shortInside (inPort 5 i)=true := by simpa [shortInside] using port
      rw [h.1,orient.1] at e
      contradiction
    · exact h
  have selected : chosenBy p (inPort 5 i) (outPort n 5 i) := by
    rw [core.1,core.2]
    exact chosen_flip p oldEdge
  have in_l : inPort 5 i<10 := by
    rw [core.1]
    simpa [shortInside] using orient.2.1
  obtain ⟨g,gmem,gport,gshort⟩ := all_old_inner_runs_cover p hp (inPort 5 i) in_l
  obtain ⟨l,lb,r,rb,_,_,lmem,rmem,_,_,_,_,frame,_,complete⟩ :=
    old_run_encoded_forward p hp room hs ht g gmem gshort
  let unused : g≠[] := List.ne_nil_of_mem_splitBy gmem
  let a := outPort n 5 l
  let b := outPort n 5 r
  let ent : Nat×Nat := (a,g.head unused)
  let exi : Nat×Nat := (g.getLast unused,b)
  have aOut : shortInside a=false := by
    have ol := (ports_are_crossing_edges (n:=n) (l:=5) (by decide) (by omega) lb).2.1
    simp [a,shortInside,show ¬outPort n 5 l<10 by omega]
  have bOut : shortInside b=false := by
    have ol := (ports_are_crossing_edges (n:=n) (l:=5) (by decide) (by omega) rb).2.1
    simp [b,shortInside,show ¬outPort n 5 r<10 by omega]
  have words := ordered_boundary_infix shortInside frame
  have shape := framed_exact_two_crossings shortInside true a b g unused
    (fun u uin => by simp [shortInside,gshort u uin]) (by simp [aOut]) (by simp [bOut])
  change boundaryEdges shortInside (a::g++[b]) = [ent,exi] at shape
  rw [shape] at words
  change [ent,exi] <:+: crossed at words
  have pairMem : (ent,exi)∈raw := by
    apply entry_pair_at_infix shortInside raw (fun z zm => (polar z zm).2.2.1) aOut
    rwa [flat]
  obtain ⟨entMem,exiMem⟩ := edgeMem (ent,exi) pairMem
  have labE : oldPortLabel n ent=l :=
    oldPortLabel_of_out n room ent l lb (by
      have neg : ¬a<10 := by simpa [shortInside] using aOut
      simp [ent,neg,a])
  have labX : oldPortLabel n exi=r :=
    oldPortLabel_of_out n room exi r rb (by simp [exi,b,gshort _ (List.getLast_mem unused)])
  have eqStart : Q.1=ent := by
    rcases complete i ib gport selected with e|e
    · exact same_label_eq_of_nodup_map_assembly (oldPortLabel n) crossed ndLabel _ _ mem1 entMem
        (e.trans labE.symm)
    · have k := same_label_eq_of_nodup_map_assembly (oldPortLabel n) crossed ndLabel _ _ mem1 exiMem
        (e.trans labX.symm)
      have least := orient.1
      rw [k] at least
      have contra : shortInside exi.1=true := by
        simp [exi,shortInside,gshort _ (List.getLast_mem unused)]
      rw [contra] at least
      contradiction
  have qEq : Q=(ent,exi) := pairs_unique_by_entry_assembly raw ndRaw Qm pairMem eqStart
  have m := exact_ordered_old_frame_pair p hp room groups M cert real values g gmem gshort l r lb rb frame
  simpa only [qEq,labE,labX] using And.intro lb (And.intro rb m.1)

#print axioms actual_ordered_old_matching_assembly
end PetersenFiveBase

namespace PetersenFiveBase
open PetersenFiveCut PetersenFivePump

/-- The actual old Hamilton path supplies every finite premise of the strip
replacement checker, including the exact ordered exterior matching. -/
theorem actual_old_path_certifies_local_pump_assembly {n : Nat} {hn : 12≤n} {s t:Fin (2*n)}
    (p : (graph n hn).Walk s t) (hp : p.IsHamiltonian) (room : 15≤n)
    (hs:10≤s.val) (ht:10≤t.val) :
    ∃ k<32, ∃ M E,
      oldWord k 5 0 (shortInitial p)=some (shortAll p) ∧
      literal 5 (shortInitial p) (shortAll p)=some M ∧
      E ∈ perfect 7 (((List.range 12).filter (fun i => decide (M[i]!<B)))++[12,13])
        (Array.replicate 14 14) ∧
      joins M E 8 12 ((List.range 12).filter (fun i => decide (M[i]!<B))).length=true ∧
      explicitRoute M E=true ∧
      (∀ e∈exteriorPairs 12 (orderedOldPairs p), E[e.1]! = e.2 ∧ E[e.2]! = e.1) ∧
      (∀ i<12, supported M i ↔ chosenBy p (inPort 5 i) (outPort n 5 i)) ∧
      (∀ i, i∈zipper 12 (orderedOldPairs p) ↔ supported M i) := by
  obtain ⟨k,kb,M,groups,word,literal,cert,real,values,absent⟩ :=
    actual_old_word_is_recognized p hp room hs ht
  obtain ⟨unique,support⟩ := exact_old_zipper_support_assembly p hp room hs ht M groups cert values absent
  have pro := actual_ordered_old_matching_assembly p hp room hs ht M groups cert real values
  obtain ⟨E,e,joins,route,read⟩ := exterior_from_order_is_enumerated M (orderedOldPairs p) unique pro support
  exact ⟨k,kb,M,E,word,literal,e,joins,route,read,trace_support_is_actual_cut p room M groups cert values absent,support⟩

#print axioms actual_old_path_certifies_local_pump_assembly
end PetersenFiveBase
