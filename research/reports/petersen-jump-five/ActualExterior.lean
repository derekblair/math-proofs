namespace PetersenFiveCut
variable {V : Type*}

/-- A nonempty boundary word has a homogeneous prefix ending at the
tail of its first crossing, and the remaining boundary word starts
after that crossing. -/
theorem before_first_cut_assembly (inside : V→Bool) (xs : List V)
    (a b : V) (later : List (V×V)) (h : boundaryEdges inside xs=(a,b)::later) :
    ∃ pre tail, xs=pre++b::tail ∧ pre.getLast?=some a ∧
      (∀ u∈pre, inside u=inside a) ∧ boundaryEdges inside (b::tail)=later := by
  induction xs with
  | nil => simp [boundaryEdges] at h
  | cons u us ih =>
    cases us with
    | nil => simp [boundaryEdges] at h
    | cons v vs =>
      by_cases same : inside u=inside v
      · have h' : boundaryEdges inside (v::vs)=(a,b)::later := by
          simpa only [boundaryEdges,ite_eq_left same] using h
        obtain ⟨p,q,shape,last,tag,remain⟩ := ih h'
        have non : p≠[] := by
          intro e
          simp [e] at last
        have first : v∈p := by
          cases p with
          | nil => contradiction
          | cons w rest =>
            have ww := (List.cons.inj shape).1
            simp [ww]
        refine ⟨u::p,q,by simp [shape,List.cons_append],?_,?_,remain⟩
        · cases p with
          | nil => contradiction
          | cons w rest => simpa only [List.getLast?_cons_cons] using last
        · intro z zm
          rcases List.mem_cons.mp zm with rfl|m
          · exact same.trans (tag v first)
          · exact tag z m
      · have h' : (u,v)::boundaryEdges inside (v::vs)=(a,b)::later := by
          simpa only [boundaryEdges,ite_eq_right same] using h
        obtain ⟨eq,rest⟩ := List.cons.inj h'
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
        exact ⟨[u],vs,rfl,rfl,by simp,rest⟩

/-- Any observed crossing can be localized to its own suffix of the vertex
word, with the remaining projected crossings exactly preserved. -/
theorem from_chosen_crossing_assembly (inside : V→Bool) (xs : List V)
    (older later : List (V×V)) (a b : V)
    (h : boundaryEdges inside xs=older++(a,b)::later) :
    ∃ pre tail, xs=pre++a::b::tail ∧ boundaryEdges inside (b::tail)=later := by
  induction xs generalizing older with
  | nil => simp [boundaryEdges] at h
  | cons u us ih =>
    cases us with
    | nil => simp [boundaryEdges] at h
    | cons v vs =>
      by_cases same : inside u=inside v
      · have h' : boundaryEdges inside (v::vs)=older++(a,b)::later := by
          simpa only [boundaryEdges,ite_eq_left same] using h
        obtain ⟨p,q,shape,rest⟩ := ih older h'
        exact ⟨u::p,q,by simp [shape,List.cons_append],rest⟩
      · have h' : (u,v)::boundaryEdges inside (v::vs)=older++(a,b)::later := by
          simpa only [boundaryEdges,ite_eq_right same] using h
        cases older with
        | nil =>
          obtain ⟨eq,rest⟩ := List.cons.inj h'
          obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
          exact ⟨[],vs,rfl,rest⟩
        | cons hd tl =>
          have h'' := (List.cons.inj h').2
          obtain ⟨p,q,shape,rest⟩ := ih tl h''
          exact ⟨u::p,q,by simp [shape,List.cons_append],rest⟩

/-- The interval between successive crossings is wholly on one side. -/
theorem between_consecutive_cuts_assembly (inside : V→Bool) (xs : List V)
    (older newer : List (V×V)) (u a b v : V)
    (h : boundaryEdges inside xs=older++(u,a)::(b,v)::newer) :
    ∃ segment, segment <:+: xs ∧ segment.head?=some a ∧ segment.getLast?=some b ∧
      ∀ w∈segment, inside w=inside b := by
  obtain ⟨p,q,shape,rem⟩ := from_chosen_crossing_assembly inside xs older ((b,v)::newer) u a h
  obtain ⟨segment,tail,suffix,last,tag,rest⟩ := before_first_cut_assembly inside (a::q) b v newer rem
  have non : segment≠[] := by
    intro e
    simp [e] at last
  have first : segment.head?=some a := by
    have top := congrArg List.head? suffix
    exact (by simpa [List.head?_append_of_ne_nil _ non] using top.symm)
  refine ⟨segment,⟨p++[u],v::tail,?_⟩,first,last,tag⟩
  rw [shape]
  simp [List.append_assoc,←suffix]

#print axioms before_first_cut_assembly
#print axioms between_consecutive_cuts_assembly
end PetersenFiveCut

namespace PetersenFiveCut
variable {V : Type*}

/-- Before, between, and after inside visits, naming the bordering directed
crossings. A missing crossing means the corresponding terminal. -/
def outsideSlots (prev : Option (V×V)) :
    List ((V×V)×(V×V)) → List (Option (V×V)×Option (V×V))
  | [] => [(prev,none)]
  | (enter,exit)::tail => (prev,some enter)::outsideSlots (some exit) tail

private theorem split_at_last_assembly (pre : List (V×V)) (a : V×V) (h:pre.getLast?=some a) :
    pre=pre.dropLast++[a] := by
  have n : pre≠[] := by intro z; simp [z] at h
  have matchA : pre.getLast n=a := Option.some.inj ((List.getLast?_eq_some_getLast n).symm.trans h)
  exact (List.dropLast_append_getLast n).symm.trans (by rw [matchA])

theorem outside_slot_shape_assembly
    (pre : List (V×V)) (prev : Option (V×V))
    (ends : match prev with | none => pre=[] | some a => pre.getLast?=some a)
    (pairs : List ((V×V)×(V×V))) (L R : Option (V×V)) (member : (L,R)∈outsideSlots prev pairs) :
    let all := pre++flattenPairs pairs
    (L=none ∧ R=none ∧ all=[]) ∨
    (∃ e tail, L=none ∧ R=some e ∧ all=e::tail) ∨
    (∃ e f a b, L=some e ∧ R=some f ∧ all=a++e::f::b) ∨
    (∃ e a, L=some e ∧ R=none ∧ all=a++[e]) := by
  induction pairs generalizing pre prev with
  | nil =>
    have eqs : L=prev ∧ R=none := Prod.mk.inj (List.mem_singleton.mp member)
    rcases eqs with ⟨rfl,rfl⟩
    cases L with
    | none => exact Or.inl ⟨rfl,rfl,by simp [flattenPairs,ends]⟩
    | some a => exact Or.inr (Or.inr (Or.inr ⟨a,pre.dropLast,rfl,rfl,by simpa [flattenPairs] using split_at_last_assembly pre a ends⟩))
  | cons z zs ih =>
    obtain ⟨a,b⟩ := z
    change (L,R)∈(prev,some a)::outsideSlots (some b) zs at member
    rcases List.mem_cons.mp member with head|tail
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj head
      cases L with
      | none => exact Or.inr (Or.inl ⟨a,b::flattenPairs zs,rfl,rfl,by simp [flattenPairs,ends]⟩)
      | some d =>
        right; right; left
        refine ⟨d,a,pre.dropLast,b::flattenPairs zs,rfl,rfl,?_⟩
        change pre++a::b::flattenPairs zs=pre.dropLast++d::a::b::flattenPairs zs
        rw [split_at_last_assembly pre d ends]
        simp [List.append_assoc]
    · have h := ih (pre++[a,b]) (some b) (by simp [List.getLast?_append]) tail
      simpa only [flattenPairs,List.flatMap_cons,List.cons_append,List.nil_append,List.append_assoc] using h

theorem empty_boundary_same_side_assembly (inside : V→Bool) (xs : List V)
    (h : boundaryEdges inside xs=[]):
    ∀ a∈xs, ∀ b∈xs, inside a=inside b := by
  have first (x : V) (ys : List V) (t : boundaryEdges inside (x::ys)=[]) :
      ∀ y∈x::ys, inside x=inside y := by
    induction ys generalizing x with
    | nil => intro z hz; simp at hz; simp [hz]
    | cons y rest ih =>
      by_cases same : inside x=inside y
      · have sub : boundaryEdges inside (y::rest)=[] := by simpa [boundaryEdges,same] using t
        intro z hz
        rcases List.mem_cons.mp hz with rfl|h
        · rfl
        · exact same.trans (ih y sub z h)
      · simp [boundaryEdges,same] at t
  cases xs with
  | nil => simp
  | cons x ys => exact fun a am b bm => (first x ys h a am).symm.trans (first x ys h b bm)

end PetersenFiveCut

namespace PetersenFivePump

theorem exterior_slot_map_assembly {V : Type*} (f : V×V → Nat) (previous : Option (V×V))
    (pairs : List ((V×V)×(V×V))) :
    (PetersenFiveCut.outsideSlots previous pairs).map
      (fun e => ((e.1.map f).getD 12,(e.2.map f).getD 13)) =
    exteriorPairs ((previous.map f).getD 12) (pairs.map (fun q => (f q.1,f q.2))) := by
  induction pairs generalizing previous with
  | nil => rfl
  | cons z zs ih =>
    obtain ⟨a,b⟩ := z
    simp only [PetersenFiveCut.outsideSlots,List.map_cons,Option.map_some,Option.getD_some,exteriorPairs]
    exact congrArg (List.cons ((previous.map f).getD 12, f a)) (ih (some b))

#print axioms exterior_slot_map_assembly
end PetersenFivePump

namespace PetersenFiveCut
variable {V : Type*}

def leftAnchor (s : V) : Option (V×V) → V
  | none => s
  | some e => e.2

def rightAnchor (t : V) : Option (V×V) → V
  | none => t
  | some e => e.1

theorem outside_slot_polarity_assembly
    (inside : V→Bool) (s t : V) (tOut:inside t=false) (p : Option (V×V))
    (previous : inside (leftAnchor s p)=false)
    (pairs : List ((V×V)×(V×V)))
    (polar : ∀ q∈pairs, inside q.1.1=false ∧ inside q.2.2=false)
    (L R : Option (V×V)) (h : (L,R)∈outsideSlots p pairs) :
    inside (leftAnchor s L)=false ∧ inside (rightAnchor t R)=false := by
  induction pairs generalizing p with
  | nil =>
    have hh : L=p ∧ R=none := Prod.mk.inj (List.mem_singleton.mp h)
    rw [hh.1,hh.2]
    exact ⟨previous,tOut⟩
  | cons q rest ih =>
    obtain ⟨e,f⟩ := q
    have here := polar (e,f) (by simp)
    change (L,R)∈(p,some e)::outsideSlots (some f) rest at h
    rcases List.mem_cons.mp h with h|h
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
      exact ⟨previous,here.1⟩
    · exact ih (some f) here.2 (fun z zm => polar z (List.mem_cons_of_mem _ zm)) h

theorem actual_outside_slot_segment_assembly
    (inside : V→Bool) (xs : List V) (s t : V)
    (hs : xs.head?=some s) (ht : xs.getLast?=some t)
    (pairs : List ((V×V)×(V×V))) (cross : flattenPairs pairs=boundaryEdges inside xs)
    (L R : Option (V×V)) (member : (L,R)∈outsideSlots none pairs)
    (outL : inside (leftAnchor s L)=false) (outR : inside (rightAnchor t R)=false) :
    ∃ seg, seg <:+: xs ∧ seg.head?=some (leftAnchor s L) ∧
      seg.getLast?=some (rightAnchor t R) ∧ (∀ v∈seg, inside v=false) := by
  have shapes := outside_slot_shape_assembly [] none rfl pairs L R member
  simp only [List.nil_append,cross] at shapes
  rcases shapes with ⟨rfl,rfl,eq⟩|⟨e,tail,rfl,rfl,eq⟩|⟨e,f,a,b,rfl,rfl,eq⟩|⟨e,a,rfl,rfl,eq⟩
  · refine ⟨xs,⟨[],[],by simp⟩,hs,ht,?_⟩
    have mem : s∈xs := List.mem_of_mem_head? (by simp [hs])
    intro v hv
    exact (empty_boundary_same_side_assembly inside xs eq v hv s mem).trans outL
  · obtain ⟨p,q,shape,last,side,rest⟩ := before_first_cut_assembly inside xs e.1 e.2 tail eq
    have pn : p≠[] := by intro z; simp [z] at last
    have h' : p.head?=some s := by
      rw [shape,List.head?_append_of_ne_nil _ pn] at hs
      exact hs
    exact ⟨p,⟨[],e.2::q,by simp [shape]⟩,h',last,fun v vm => (side v vm).trans outR⟩
  · obtain ⟨seg,fr,st,en,tag⟩ := between_consecutive_cuts_assembly inside xs a b e.1 e.2 f.1 f.2 eq
    exact ⟨seg,fr,st,en,fun v vm => (tag v vm).trans outR⟩
  · have k : boundaryEdges inside xs=a++(e.1,e.2)::[] := by simpa using eq
    obtain ⟨p,q,shape,old⟩ := from_chosen_crossing_assembly inside xs a [] e.1 e.2 k
    have sh : xs=(p++[e.1])++e.2::q := by simpa [List.append_assoc] using shape
    have fin : (e.2::q).getLast?=some t := by
      rw [sh,List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)] at ht
      exact ht
    refine ⟨e.2::q,⟨p++[e.1],[],by simpa using sh.symm⟩,rfl,fin,?_⟩
    intro v vm
    exact (empty_boundary_same_side_assembly inside (e.2::q) old v vm e.2 (by simp)).trans outL

#print axioms actual_outside_slot_segment_assembly
end PetersenFiveCut

namespace PetersenFiveBase
open PetersenFiveCut PetersenFivePump

def oldOutsideAnchor (n s t j : Nat) : Nat :=
  if j=12 then s else if j=13 then t else outPort n 5 j

theorem actual_exterior_segments_assembly {n : Nat} {hn : 12≤n} {s t:Fin (2*n)}
    (p : (graph n hn).Walk s t) (hp : p.IsHamiltonian) (room : 15≤n)
    (hs:10≤s.val) (ht:10≤t.val) :
    ∀ e∈exteriorPairs 12 (orderedOldPairs p), ∃ seg : List Nat,
      seg <:+: oldVertices p ∧
      seg.head?=some (oldOutsideAnchor n s.val t.val e.1) ∧
      seg.getLast?=some (oldOutsideAnchor n s.val t.val e.2) ∧
      (∀ v∈seg, 10≤v) ∧ seg.IsChain (chosenBy p) ∧ seg.Nodup := by
  let X := oldVertices p
  let crossed := boundaryEdges shortInside X
  let raw := alternatingPairs crossed
  let f := oldPortLabel n
  have hh : X.head?=some s.val := by
    change (oldVertices p).head?=some s.val
    rw [oldVertices,List.head?_map,List.head?_eq_some_head p.support_ne_nil,p.head_support]
    rfl
  have hl : X.getLast?=some t.val := by
    change (oldVertices p).getLast?=some t.val
    rw [oldVertices,List.getLast?_map,List.getLast?_eq_some_getLast p.support_ne_nil,p.getLast_support]
    rfl
  obtain ⟨flat,side⟩ := alternate_pairs_exact shortInside crossed (old_boundary_outside_alternation_assembly p hs ht)
  change flattenPairs raw=crossed at flat
  intro label mem
  have source : (outsideSlots none raw).map (fun e => ((e.1.map f).getD 12,(e.2.map f).getD 13)) =
      exteriorPairs 12 (orderedOldPairs p) := exterior_slot_map_assembly f none raw
  rw [←source] at mem
  obtain ⟨⟨L,R⟩,slot,rfl⟩ := List.mem_map.mp mem
  have outS : shortInside s.val=false := by simp [shortInside,show ¬s.val<10 by omega]
  have outT : shortInside t.val=false := by simp [shortInside,show ¬t.val<10 by omega]
  obtain ⟨outL,outR⟩ :=
    outside_slot_polarity_assembly shortInside s.val t.val outT none outS raw
      (fun e hm => ⟨(side e hm).1,(side e hm).2.2.2⟩) L R slot
  obtain ⟨seg,inc,hStart,hEnd,ext⟩ :=
    actual_outside_slot_segment_assembly shortInside X s.val t.val hh hl raw flat L R slot outL outR
  have shapes := outside_slot_shape_assembly [] none rfl raw L R slot
  simp only [List.nil_append,flat] at shapes
  have leftMem (i : Nat×Nat) (h : L=some i) : i∈crossed := by
    rcases shapes with z|z|z|z
    · rw [z.1] at h; contradiction
    · obtain ⟨_,_,k,_,_⟩ := z; rw [k] at h; contradiction
    · obtain ⟨e,f,a,b,eq,_,sh⟩ := z
      have ee : e=i := Option.some.inj (eq.symm.trans h)
      rw [sh,ee]; simp
    · obtain ⟨e,a,eq,_,sh⟩ := z
      have ee : e=i := Option.some.inj (eq.symm.trans h)
      rw [sh,ee]; simp
  have rightMem (i : Nat×Nat) (h : R=some i) : i∈crossed := by
    rcases shapes with z|z|z|z
    · rw [z.2.1] at h; contradiction
    · obtain ⟨e,a,_,eq,sh⟩ := z
      have ee : e=i := Option.some.inj (eq.symm.trans h)
      rw [sh,ee]; simp
    · obtain ⟨e,f,a,b,_,eq,sh⟩ := z
      have ee : f=i := Option.some.inj (eq.symm.trans h)
      rw [sh,ee]; simp
    · obtain ⟨_,_,_,eq,_⟩ := z; rw [eq] at h; contradiction
  have anchor {e : Nat×Nat} (eh:e∈crossed) :
      f e<12 ∧ ((shortInside e.1=false → outPort n 5 (f e)=e.1) ∧
                  (shortInside e.2=false → outPort n 5 (f e)=e.2)) := by
    obtain ⟨ad,diff⟩ := boundary_edges_are_actual shortInside (chosenBy p) X (old_path_edges p) e eh
    obtain ⟨lim,h⟩ := old_cut_port_codes p room e.1 e.2 ad diff
    refine ⟨lim,?_⟩
    have inBound : inPort 5 (f e)<10 := by
      have q := (ports_are_crossing_edges (l:=5) (n:=n) (by decide) (by omega) (show f e<12 from lim)).1
      omega
    have it : shortInside (inPort 5 (f e))=true := by simp [shortInside,inBound]
    rcases h with h|h
    · have h' : inPort 5 (f e)=e.1 := h.1
      exact ⟨fun q => (by rw [h',q] at it; contradiction),fun _ => h.2⟩
    · have h' : inPort 5 (f e)=e.2 := h.1
      exact ⟨fun _ => h.2,fun q => (by rw [h',q] at it; contradiction)⟩
  have startAnchor : oldOutsideAnchor n s.val t.val ((L.map f).getD 12) = leftAnchor s.val L := by
    cases L with
    | none => simp [oldOutsideAnchor,leftAnchor]
    | some e =>
      obtain ⟨en,_,v⟩ := anchor (leftMem e rfl)
      have h := v outL
      simpa [oldOutsideAnchor,leftAnchor,show f e≠12 by omega,show f e≠13 by omega] using h
  have endAnchor : oldOutsideAnchor n s.val t.val ((R.map f).getD 13) = rightAnchor t.val R := by
    cases R with
    | none => simp [oldOutsideAnchor,rightAnchor]
    | some e =>
      obtain ⟨en,v,_⟩ := anchor (rightMem e rfl)
      have h := v outR
      simpa [oldOutsideAnchor,rightAnchor,show f e≠12 by omega,show f e≠13 by omega] using h
  refine ⟨seg,inc,?_,?_,?_,(old_path_edges p).infix inc,(old_path_nodup p hp).sublist inc.sublist⟩
  · simpa only [startAnchor] using hStart
  · simpa only [endAnchor] using hEnd
  · intro v hv
    have e := ext v hv
    simpa [shortInside] using e

#print axioms actual_exterior_segments_assembly
end PetersenFiveBase

namespace PetersenFiveBase
open PetersenFiveCut PetersenFivePump

/-- Every retained old vertex is on a homogeneous exterior component with
a terminal or an active crossing anchor. -/
theorem every_exterior_vertex_on_anchored_segment_assembly
    {n : Nat} {hn : 12≤n} {s t:Fin (2*n)}
    (p : (graph n hn).Walk s t) (hp : p.IsHamiltonian) (room : 15≤n)
    (M : Array Nat) (support : ∀ i<12, supported M i ↔ chosenBy p (inPort 5 i) (outPort n 5 i))
    (v : Nat) (lo:10≤v) (hi:v<2*n) :
    ∃ (i : Nat) (seg : List Nat), supported M i ∧ v∈seg ∧ seg.head?=some (oldOutsideAnchor n s.val t.val i) ∧
      (∀ x∈seg, 10≤x) ∧ seg.IsChain (chosenBy p) ∧ seg <:+: oldVertices p := by
  let X := oldVertices p
  let B0 := runs shortInside X
  obtain ⟨flatten,nonempty,_,inside,links,alternate⟩ :=
    consecutive_runs shortInside (chosenBy p) X (old_path_edges p) (old_path_nodup p hp)
  change B0.flatten=X at flatten
  change []∉B0 at nonempty
  have here : v∈X := by
    change v∈oldVertices p
    unfold oldVertices
    exact List.mem_map.mpr ⟨⟨v,hi⟩,hp.mem_support _,rfl⟩
  obtain ⟨g,gm,vg⟩ := List.mem_flatten.mp (flatten.symm ▸ here)
  obtain ⟨chain,_,tags⟩ := inside g gm
  have uniform : ∀ x∈g, 10≤x := by
    intro x xg
    have e := tags x xg v vg
    have vo : shortInside v=false := by simp [shortInside,show ¬v<10 by omega]
    rw [vo] at e
    simpa [shortInside] using e
  obtain ⟨pre,post,sh⟩ := List.mem_iff_append.mp gm
  change B0=pre++g::post at sh
  have split : X=pre.flatten++g++post.flatten := by
    rw [←flatten,sh]
    simp [List.flatten_append,List.append_assoc]
  have ga : g <:+: oldVertices p := ⟨pre.flatten,post.flatten,split.symm⟩
  have gn : g≠[] := fun h => nonempty (h ▸ gm)
  cases ee : pre with
  | nil =>
    have hh : X.head?=some s.val := by
      change (oldVertices p).head?=some s.val
      rw [oldVertices,List.head?_map,List.head?_eq_some_head p.support_ne_nil,p.head_support]
      rfl
    rw [split,ee,List.flatten_nil,List.nil_append,List.head?_append_of_ne_nil _ gn] at hh
    exact ⟨12,g,Or.inr (Or.inl rfl),vg,by simpa [oldOutsideAnchor] using hh,uniform,chain,ga⟩
  | cons a more =>
    have pn : pre≠[] := by simp [ee]
    let prev := pre.getLast pn
    have pr : pre=pre.dropLast++[prev] := (List.dropLast_append_getLast pn).symm
    have sr : B0=pre.dropLast++prev::g::post := by rw [sh,pr]; simp [List.append_assoc]
    have pm : prev∈B0 := by rw [sr]; simp
    have prevent : prev≠[] := fun h => nonempty (h ▸ pm)
    let a := prev.getLast prevent
    let h := g.head gn
    have hOut : 10≤h := uniform h (List.head_mem gn)
    have alt : ∃ x y, shortInside (prev.getLast x)≠shortInside (g.head y) := by
      change B0.IsChain (fun l r => ∃ x y, shortInside (l.getLast x)≠shortInside (r.head y)) at alternate
      rw [sr] at alternate
      exact (List.isChain_cons_cons.mp alternate.right_of_append).1
    obtain ⟨ap,ag,toggle⟩ := alt
    have td : shortInside a≠shortInside h := toggle
    have aIn : a<10 := by
      by_contra nope
      simp [shortInside,nope,show ¬h<10 by omega] at td
    have step : chosenBy p a h := by
      change B0.IsChain (fun l r => ∀ᵉ (u∈l.getLast?) (w∈r.head?), chosenBy p u w) at links
      rw [sr] at links
      have localEdge := (List.isChain_cons_cons.mp links.right_of_append).1
      apply localEdge a _ h _
      · simp [a,List.getLast?_eq_some_getLast prevent]
      · simp [h,List.head?_eq_some_head gn]
    have hB : h<2*n := by obtain ⟨_,hh,_⟩ := step; exact hh
    obtain ⟨i,⟨lim,inEq,outEq⟩,_⟩ := (actual_cut_port (l:=5) (by decide) room (by omega) (by omega) hB).mp
      (chosen_allowed_of_nat step)
    have spt := (support i lim).mpr (by simpa [inEq,outEq] using step)
    refine ⟨i,g,spt,vg,?_,uniform,chain,ga⟩
    rw [List.head?_eq_some_head gn]
    simp [oldOutsideAnchor,show i≠12 by omega,show i≠13 by omega,outEq,h]

#print axioms every_exterior_vertex_on_anchored_segment_assembly
end PetersenFiveBase
