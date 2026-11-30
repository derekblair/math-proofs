import Mathlib.Combinatorics.SimpleGraph.Paths
namespace OppositeHexAtlas
abbrev Face := List Nat
abbrev Chart := List Face
abbrev Edge := Nat × Nat

def ed (a b : Nat) : Edge := (min a b,max a b)
def fed (p : Face) : List Edge :=
  (p.zip (p.drop 1 ++ p.take 1)).map fun (a,b) => ed a b
def fwed (p : Face) : List (Nat × Edge) :=
  (((p.drop 1 ++ p.take 1).zip p).zip
      (p.drop 2 ++ p.take 2)).map fun ((b,a),c) => (b,ed a c)
def es (F : Chart) : List Edge := (F.flatMap fed).eraseDups
def adj (F : Chart) (a b : Nat) : Prop := ed a b ∈ es F
def vs (F : Chart) : List Nat := F.flatten.eraseDups
def neighbors (E : List Edge) (a : Nat) : List Nat :=
  E.filterMap fun (u,v) => if u==a then some v else if v==a then some u else none

def distinct [BEq α] : List α → Bool
  | [] => true
  | a::as => !as.contains a && distinct as
def allPairs (p : α → α → Bool) : List α → Bool
  | [] => true
  | a::as => as.all (p a) && allPairs p as
def properPair (p q : Face) : Bool :=
  match p.filter (fun x => q.contains x) with
  | [] | [_] => true
  | [a,b] => (fed p).contains (ed a b) && (fed q).contains (ed a b)
  | _ => false
def gate (F : Chart) : Bool :=
  let E := es F
  F.all (fun p => p.length == 6 && distinct p) &&
  allPairs properPair F &&
  distinct (F.flatMap fwed) &&
  E.all (fun e => ((F.flatMap fed).filter (· == e)).length ≤ 2) &&
  (vs F).all (fun a => (neighbors E a).length ≤ 3)

def base : Chart := [[0,1,4,5,6,2],[0,2,7,8,9,3],[0,3,10,11,12,1]]

def slot (F : Chart) (i : Nat) : List Nat :=
  (vs F).filter (fun x => !(base.head!).contains x) ++
    [(vs F).foldl max 0 + 1 + i]

def appendCases (F : Chart) (a b : Nat) : List Face :=
  ((slot F 0).flatMap fun x =>
    (slot F 1).flatMap fun y =>
    (slot F 2).flatMap fun w =>
    (slot F 3).map fun v => [a,x,y,w,v,b]).filter distinct

theorem mem_appendCases (F : Chart) (a b x y w v : Nat)
    (hx : x ∈ slot F 0) (hy : y ∈ slot F 1)
    (hw : w ∈ slot F 2) (hv : v ∈ slot F 3)
    (hd : distinct [a,x,y,w,v,b] = true) :
    [a,x,y,w,v,b] ∈ appendCases F a b := by
  unfold appendCases
  apply List.mem_filter.mpr
  refine ⟨?_,hd⟩
  exact List.mem_flatMap.mpr ⟨x,hx,List.mem_flatMap.mpr
    ⟨y,hy,List.mem_flatMap.mpr ⟨w,hw,List.mem_map.mpr ⟨v,hv,rfl⟩⟩⟩⟩

def witnessOK (F : Chart) (p : List Nat) : Bool :=
  ((p.length == 4 || p.length == 8) || p.length == 16) &&
  distinct p && (fed p).all (fun e => (es F).contains e)

def searchAux (E : List Edge) (root : Nat) : Nat → Nat → List Nat → Option (List Nat)
  | 0,x,path => if E.contains (ed x root) then some path else none
  | n+1,x,path =>
    ((neighbors E x).filter (fun y => root < y && !path.contains y)).findSome?
       (fun y => searchAux E root n y (y::path))
def search (F : Chart) : Option (List Nat) :=
  [4,8,16].findSome? fun n =>
    (vs F).findSome? fun root => searchAux (es F) root (n-1) root [root]
def closes (F : Chart) : Bool :=
  match search F with
  | none => false
  | some p => witnessOK F p

def first : List Face := (appendCases base 4 5).filter (fun p => gate (base ++ [p]))
def survivors : List Face := first.filter (fun p => !closes (base ++ [p]))
def second (p : Face) : List Face :=
  (appendCases (base ++ [p]) 5 6).filter (fun q => gate (base ++ [p,q]))

theorem census : first.length = 61 ∧ survivors.length = 14 ∧
    (survivors.flatMap second).length = 118 := by native_decide

theorem checkedAtlas : survivors.all (fun p => (second p).all
    (fun q => closes (base ++ [p,q]))) = true := by native_decide

theorem closes_reflect (F : Chart) (h : closes F = true) :
    ∃ p : List Nat, witnessOK F p = true := by
  unfold closes at h
  split at h
  · contradiction
  · exact ⟨_,h⟩

theorem accepted_literals (p q : Face)
    (hp : p ∈ first)
    (hq : q ∈ second p) :
    (∃ w, witnessOK (base ++ [p]) w = true) ∨
    (∃ w, witnessOK (base ++ [p,q]) w = true) := by
  cases hh : closes (base ++ [p])
  · have hs : p ∈ survivors := by unfold survivors; simp [hp,hh]
    have hall := List.all_eq_true.mp checkedAtlas p hs
    exact .inr (closes_reflect _ (List.all_eq_true.mp hall q hq))
  · exact .inl (closes_reflect _ hh)

def LiteralCycle (F : Chart) (p : Face) : Prop :=
  (p.length = 4 ∨ p.length = 8 ∨ p.length = 16) ∧
  p.Nodup ∧ ∀ e, e ∈ fed p → e ∈ es F

theorem distinct_reflect (p : Face) (h : distinct p = true) : p.Nodup := by
  induction p with
  | nil => exact List.nodup_nil
  | cons a as ih =>
    simp only [distinct, Bool.and_eq_true, Bool.not_eq_true'] at h
    apply List.nodup_cons.mpr
    exact ⟨fun ha => by
      have bad := (List.contains_iff_mem.mpr ha).symm.trans h.1
      contradiction, ih h.2⟩

theorem witness_reflect (F : Chart) (p : Face) (h : witnessOK F p = true) :
    LiteralCycle F p := by
  unfold witnessOK at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  refine ⟨?_,distinct_reflect _ h.1.2,?_⟩
  · rcases h.1.1 with (h4 | h8) | h16
    · exact Or.inl h4
    · exact Or.inr (Or.inl h8)
    · exact Or.inr (Or.inr h16)
  · intro e he
    exact List.contains_iff_mem.mp (List.all_eq_true.mp h.2 e he)

theorem accepted_cycles (p q : Face) (hp : p ∈ first) (hq : q ∈ second p) :
    (∃ w, LiteralCycle (base ++ [p]) w) ∨
    (∃ w, LiteralCycle (base ++ [p,q]) w) := by
  rcases accepted_literals p q hp hq with ⟨w,hw⟩ | ⟨w,hw⟩
  · exact .inl ⟨w,witness_reflect _ _ hw⟩
  · exact .inr ⟨w,witness_reflect _ _ hw⟩

theorem all_old_fresh_choices (p q : Face)
    (hp : p ∈ appendCases base 4 5) (hg : gate (base ++ [p]) = true)
    (hq : q ∈ appendCases (base ++ [p]) 5 6)
    (hh : gate (base ++ [p,q]) = true) :
    (∃ w, LiteralCycle (base ++ [p]) w) ∨
    (∃ w, LiteralCycle (base ++ [p,q]) w) :=
  accepted_cycles p q (List.mem_filter.mpr ⟨hp,hg⟩)
    (List.mem_filter.mpr ⟨hq,hh⟩)

#print axioms mem_appendCases
#print axioms all_old_fresh_choices
#print axioms witness_reflect
#print axioms accepted_cycles
#print axioms census
#print axioms checkedAtlas
#print axioms closes_reflect
#print axioms accepted_literals
end OppositeHexAtlas
namespace OppositeHexAtlas
open SimpleGraph
universe u
variable {V : Type u} (G : SimpleGraph V)
open scoped Sym2

def chainEdges : Nat → List Nat → Nat → List Edge
  | a, [], z => [ed a z]
  | a, b::xs,z => ed a b :: chainEdges b xs z

lemma chain_zip (a : Nat) (xs : List Nat) (z : Nat) :
    ((a::xs).zip (xs ++ [z])).map (fun (u,v) => ed u v) =
      chainEdges a xs z := by
  induction xs generalizing a with
  | nil => rfl
  | cons b xs ih =>
    simp only [List.cons_append, List.zip_cons_cons, List.map_cons, chainEdges]
    rw [ih]

lemma chain_outgoing (a : Nat) (xs : List Nat) (z x : Nat) (hx : x ∈ a::xs) :
    ∃ y, ed x y ∈ chainEdges a xs z := by
  induction xs generalizing a with
  | nil =>
    have h : x=a := by simpa using hx
    subst x
    exact ⟨z,by simp [chainEdges]⟩
  | cons b xs ih =>
    rcases List.mem_cons.mp hx with h | hm
    · subst x
      exact ⟨b,by simp [chainEdges]⟩
    · obtain ⟨y,hy⟩ := ih b hm
      exact ⟨y,List.mem_cons_of_mem _ hy⟩

lemma fed_chain (a : Nat) (xs : List Nat) :
    fed (a::xs) = chainEdges a xs a := by
  simpa [fed] using chain_zip a xs a

theorem build_walk (f : Nat → V) (a : Nat) (xs : List Nat) (z : Nat)
    (h : ∀ m n, ed m n ∈ chainEdges a xs z → G.Adj (f m) (f n)) :
    ∃ p : G.Walk (f a) (f z),
      p.support = ((a::xs) ++ [z]).map f := by
  induction xs generalizing a with
  | nil =>
    exact ⟨.cons (h a z (by simp [chainEdges])) .nil,rfl⟩
  | cons b xs ih =>
    obtain ⟨q,hq⟩ := ih b (fun m n hm => h m n (by simp [chainEdges, hm]))
    refine ⟨.cons (h a b (by simp [chainEdges])) q,?_⟩
    simpa using congrArg (fun l => f a :: l) hq

lemma simple_close_cons {a b c : V} {xs : List V}
    (h : G.Adj a b) (q : G.Walk b a)
    (hq : q.support = b::c::xs)
    (hd : (b::c::xs).Nodup) (hne : a ≠ c) :
    (SimpleGraph.Walk.cons h q).IsCycle := by
  apply (SimpleGraph.Walk.cons_isCycle_iff q h).mpr
  refine ⟨SimpleGraph.Walk.IsPath.mk' (hq.symm ▸ hd),?_⟩
  intro he
  cases q with
  | nil => simp at hq
  | cons hb r =>
    rename_i v
    rw [SimpleGraph.Walk.support_cons] at hq
    have hs : r.support = c::xs := (List.cons.inj hq).2
    simp only [SimpleGraph.Walk.edges_cons, List.mem_cons] at he
    rcases he with hf | ht
    · have hv : v = c := by
        have hhead := congrArg List.head? hs
        cases r <;> simpa [SimpleGraph.Walk.support] using hhead
      rw [hv] at hf
      rw [Sym2.eq_iff] at hf
      rcases hf with hdir | hrev
      · exact h.ne hdir.1
      · exact hne hrev.1
    · have hm : b ∈ r.support := r.snd_mem_support_of_mem_edges ht
      rw [hs] at hm
      exact (List.nodup_cons.mp hd).1 hm

theorem literalCycle_to_walk (F : Chart) (p : Face)
    (hc : LiteralCycle F p) (f : Nat → V)
    (hi : ∀ a, (∃ b, ed a b ∈ es F) → ∀ b, (∃ c, ed b c ∈ es F) → f a = f b → a = b)
    (he : ∀ a b, ed a b ∈ es F → G.Adj (f a) (f b)) :
    ∃ u, ∃ w : G.Walk u u, w.IsCycle ∧ w.length = p.length := by
  rcases hc with ⟨hlen,hd,hw⟩
  cases p with
  | nil => simp at hlen
  | cons a p =>
    cases p with
    | nil => simp at hlen
    | cons b p =>
      cases p with
      | nil => simp at hlen
      | cons c cs =>
        have hadj : ∀ m n, ed m n ∈ chainEdges a (b::c::cs) a →
            G.Adj (f m) (f n) := by
          intro m n hm; apply he m n; apply hw; rw [fed_chain]; exact hm
        have hfirst := hadj a b (by simp [chainEdges])
        obtain ⟨q,hq⟩ := build_walk G f b (c::cs) a (fun m n hm =>
          hadj m n (List.mem_cons_of_mem _ hm))
        have endpoints : ∀ x ∈ (a::b::c::cs), ∃ y, ed x y ∈ es F := by
          intro x hx
          obtain ⟨y,hy⟩ := chain_outgoing a (b::c::cs) a x hx
          exact ⟨y,hw _ ((fed_chain a (b::c::cs)).symm ▸ hy)⟩
        have hmap : ((a::b::c::cs).map f).Nodup :=
          hd.map_on (fun m hm n hn h => hi m (endpoints m hm) n (endpoints n hn) h)
        have hr : (f b::f c::(cs.map f ++ [f a])).Nodup := by
          have hroll := (List.nodup_append_comm (l₁ := [f a])
            (l₂ := (b::c::cs).map f)).mp (by simpa using hmap)
          simpa using hroll
        have hne : f a ≠ f c := fun h => (List.nodup_cons.mp hmap).1 (by simp [h])
        have hs : q.support = f b::f c::(cs.map f ++ [f a]) := by simpa using hq
        refine ⟨f a,.cons hfirst q,simple_close_cons G hfirst q hs hr hne,?_⟩
        have hl := q.length_support
        rw [hq] at hl
        simp only [List.length_map,List.length_append,List.length_cons,List.length_nil,
          SimpleGraph.Walk.length_cons] at hl ⊢
        omega
theorem erase_loop_mem (x : Edge) (l acc : List Edge) :
    x ∈ List.eraseDupsBy.loop (· == ·) l acc ↔ x ∈ l ∨ x ∈ acc := by
  induction l generalizing acc with
  | nil => simp [List.eraseDupsBy.loop]
  | cons a l ih =>
    have htest : acc.any (fun b => a == b) = true ↔ a ∈ acc := by
      simp [List.any_eq_true]
    cases hh : acc.any (fun b => a == b)
    · simp only [List.eraseDupsBy.loop, hh, ih, List.mem_cons]
      tauto
    · have ha : a ∈ acc := htest.mp hh
      simp only [List.eraseDupsBy.loop, hh, ih, List.mem_cons]
      constructor
      · tauto
      · intro hs
        rcases hs with hs | hs
        · rcases hs with hEq | hin
          · subst x
            exact Or.inr ha
          · exact Or.inl hin
        · exact Or.inr hs

theorem chart_edge_mem (F : Chart) (e : Edge) :
    e ∈ es F ↔ ∃ p ∈ F, e ∈ fed p := by
  simp [es, List.eraseDups, List.eraseDupsBy, erase_loop_mem, List.mem_flatMap]

theorem mem_slot_old_or_fresh (F : Chart) (i x : Nat) :
    x ∈ slot F i ↔ (x ∈ vs F ∧ x ∉ base.head!) ∨
      x = (vs F).foldl max 0 + 1 + i := by
  simp [slot]

theorem chart_edges_mono {F H : Chart}
    (hs : ∀ p, p ∈ F → p ∈ H) (e : Edge) (he : e ∈ es F) : e ∈ es H := by
  rw [chart_edge_mem] at he ⊢
  obtain ⟨p,hp,he⟩ := he
  exact ⟨p,hs p hp,he⟩

theorem literalCycle_mono {F H : Chart} (p : Face)
    (hc : LiteralCycle F p) (hs : ∀ q, q ∈ F → q ∈ H) : LiteralCycle H p :=
  ⟨hc.1,hc.2.1,fun e he => chart_edges_mono hs e (hc.2.2 e he)⟩

theorem verified_choices_to_mathlib (p q : Face)
    (hp : p ∈ appendCases base 4 5) (hg : gate (base ++ [p]) = true)
    (hq : q ∈ appendCases (base ++ [p]) 5 6)
    (hh : gate (base ++ [p,q]) = true)
    (f : Nat → V)
    (hi : ∀ a, (∃ b, ed a b ∈ es (base ++ [p,q])) →
      ∀ b, (∃ c, ed b c ∈ es (base ++ [p,q])) → f a = f b → a = b)
    (he : ∀ a b, ed a b ∈ es (base ++ [p,q]) → G.Adj (f a) (f b)) :
    ∃ u, ∃ w : G.Walk u u, w.IsCycle ∧
      (w.length = 4 ∨ w.length = 8 ∨ w.length = 16) := by
  rcases all_old_fresh_choices p q hp hg hq hh with ⟨w,hw⟩ | ⟨w,hw⟩
  · have hbig := literalCycle_mono w hw (H := base ++ [p,q]) (by
      intro r hr
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
      exact hr.imp_right Or.inl)
    obtain ⟨u,z,hz,hlen⟩ := literalCycle_to_walk G _ w hbig f hi he
    exact ⟨u,z,hz,by simpa [hlen] using hw.1⟩
  · obtain ⟨u,z,hz,hlen⟩ := literalCycle_to_walk G _ w hw f hi he
    exact ⟨u,z,hz,by simpa [hlen] using hw.1⟩

#print axioms verified_choices_to_mathlib
#print axioms literalCycle_to_walk
end OppositeHexAtlas
namespace ChartRename
universe u v
variable {V : Type u}

def HasOld (old : List Nat) (f : Nat → V) (v : V) :=
  ∃ a, a ∈ old ∧ f a = v

noncomputable def code {k : Nat} (old : List Nat) (f : Nat → V)
    (v : Fin k → V) (z : Nat) (i : Fin k) : Nat :=
  haveI := Classical.propDecidable
  if h : HasOld old f (v i) then Classical.choose h else z+i.val

noncomputable def extend {k : Nat} (f : Nat → V) (v : Fin k → V) (z a : Nat) : V :=
  haveI := Classical.propDecidable
  if h : ∃ i : Fin k, a = z+i.val then v (Classical.choose h) else f a

theorem extend_old {k : Nat} (old : List Nat) (f : Nat → V) (v : Fin k → V)
    (z : Nat) (hz : ∀ a ∈ old, a < z) (a : Nat) (ha : a ∈ old) :
    extend f v z a = f a := by
  have h : ¬ ∃ i : Fin k, a=z+i.val := by
    rintro ⟨i,hi⟩
    have := hz a ha
    omega
  simp [extend,h]

theorem extend_reserved {k : Nat} (f : Nat → V) (v : Fin k → V)
    (z : Nat) (i : Fin k) : extend f v z (z+i.val) = v i := by
  classical
  have h : ∃ j : Fin k, z+i.val=z+j.val := ⟨i,rfl⟩
  have hh := Classical.choose_spec h
  have hi : Classical.choose h = i := by
    apply Fin.ext
    omega
  unfold extend
  rw [dif_pos h,hi]

theorem code_admits {k : Nat} (old : List Nat) (f : Nat → V)
    (v : Fin k → V) (z : Nat) (i : Fin k) :
    (code old f v z i ∈ old ∧ f (code old f v z i) = v i) ∨
    (code old f v z i = z+i.val ∧ ¬ HasOld old f (v i)) := by
  classical
  by_cases h : HasOld old f (v i)
  · left
    simpa [code,h] using Classical.choose_spec h
  · right
    simp [code,h]

theorem extend_code {k : Nat} (old : List Nat) (f : Nat → V) (v : Fin k → V)
    (z : Nat) (hz : ∀ a ∈ old, a < z) (i : Fin k) :
    extend f v z (code old f v z i) = v i := by
  rcases code_admits old f v z i with ⟨ho,hv⟩ | ⟨hc,_⟩
  · exact (extend_old old f v z hz _ ho).trans hv
  · rw [hc,extend_reserved]

def Used {k : Nat} (old : List Nat) (f : Nat → V) (v : Fin k → V)
    (z a : Nat) : Prop := a ∈ old ∨ ∃ i, code old f v z i = a

theorem extend_inj {k : Nat} (old : List Nat) (f : Nat → V) (v : Fin k → V)
    (z : Nat) (hz : ∀ a ∈ old, a < z)
    (hf : ∀ a ∈ old, ∀ b ∈ old, f a = f b → a = b)
    (hv : ∀ i j, v i = v j → i = j)
    (a b : Nat) (ha : Used old f v z a) (hb : Used old f v z b)
    (hab : extend f v z a = extend f v z b) : a=b := by
  have cross : ∀ x ∈ old, ∀ i, f x = v i → x = code old f v z i := by
    intro x hx i hi
    rcases code_admits old f v z i with ⟨ho,himg⟩ | ⟨_,hne⟩
    · exact hf x hx _ ho (hi.trans himg.symm)
    · exact False.elim (hne ⟨x,hx,hi⟩)
  rcases ha with ha | ⟨i,rfl⟩ <;> rcases hb with hb | ⟨j,rfl⟩
  · exact hf a ha b hb ((extend_old old f v z hz a ha).symm.trans
      (hab.trans (extend_old old f v z hz b hb)))
  · exact cross a ha j ((extend_old old f v z hz a ha).symm.trans
      (hab.trans (extend_code old f v z hz j)))
  · exact (cross b hb i ((extend_old old f v z hz b hb).symm.trans
      (hab.symm.trans (extend_code old f v z hz i)))).symm
  · have he := hv i j ((extend_code old f v z hz i).symm.trans
      (hab.trans (extend_code old f v z hz j)))
    rw [he]

theorem code_not_forbidden {k : Nat} (old forbidden : List Nat)
    (f : Nat → V) (v : Fin k → V) (z : Nat)
    (hforbid : ∀ a ∈ forbidden, ∀ i, f a ≠ v i) (i : Fin k) :
    (code old f v z i ∈ old ∧ code old f v z i ∉ forbidden) ∨
    code old f v z i = z+i.val := by
  rcases code_admits old f v z i with ⟨hmem,him⟩ | ⟨he,_⟩
  · exact Or.inl ⟨hmem,fun hb => hforbid _ hb i him⟩
  · exact Or.inr he

noncomputable def fourFace (old : List Nat) (f : Nat → V) (v : Fin 4 → V) (z a b : Nat) :
    List Nat :=
  [a,code old f v z 0,code old f v z 1,code old f v z 2,code old f v z 3,b]

theorem fourFace_image (old : List Nat) (f : Nat → V) (v : Fin 4 → V)
    (z a b : Nat) (ha : a ∈ old) (hb : b ∈ old) (hz : ∀ x ∈ old, x<z) :
    (fourFace old f v z a b).map (extend f v z) =
      [f a,v 0,v 1,v 2,v 3,f b] := by
  simp only [fourFace, List.map_cons, List.map_nil]
  rw [extend_old old f v z hz a ha,extend_old old f v z hz b hb]
  rw [extend_code old f v z hz,extend_code old f v z hz,
      extend_code old f v z hz,extend_code old f v z hz]

theorem fourFace_used (old : List Nat) (f : Nat → V) (v : Fin 4 → V)
    (z a b : Nat) (ha : a ∈ old) (hb : b ∈ old) (x : Nat)
    (hx : x ∈ fourFace old f v z a b) : Used old f v z x := by
  simp only [fourFace, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with h | h | h | h | h | h
  · subst x; exact Or.inl ha
  · exact Or.inr ⟨0,h.symm⟩
  · exact Or.inr ⟨1,h.symm⟩
  · exact Or.inr ⟨2,h.symm⟩
  · exact Or.inr ⟨3,h.symm⟩
  · subst x; exact Or.inl hb

theorem old_edges_preserved (old : List Nat) (f : Nat → V) (v : Fin 4 → V)
    (R : V → V → Prop) (z : Nat) (hz : ∀ x ∈ old, x < z)
    (a b : Nat) (ha : a ∈ old) (hb : b ∈ old) (h : R (f a) (f b)) :
    R (extend f v z a) (extend f v z b) := by
  rw [extend_old old f v z hz a ha,extend_old old f v z hz b hb]
  exact h

def Ring {A : Type u} (R : A → A → Prop) (p : List A) : Prop :=
  ∀ a b, (a,b) ∈ p.zip (p.drop 1 ++ p.take 1) → R a b

theorem zip_map_mem {A : Type u} {B : Type v} (f : A → B)
    (xs ys : List A) (a b : A) (h : (a,b) ∈ xs.zip ys) :
    (f a,f b) ∈ (xs.map f).zip (ys.map f) := by
  induction xs generalizing ys with
  | nil => simp at h
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      simp only [List.zip_cons_cons, List.map_cons, List.mem_cons] at h ⊢
      rcases h with hp | hp
      · cases hp
        exact Or.inl rfl
      · exact Or.inr (ih ys hp)

theorem ring_reflect {A : Type u} {B : Type v} (f : A → B)
    (p : List A) (R : B → B → Prop) (h : Ring R (p.map f)) :
    Ring (fun a b => R (f a) (f b)) p := by
  intro a b hab
  apply h (f a) (f b)
  have hm := zip_map_mem f p (p.drop 1 ++ p.take 1) a b hab
  simpa only [List.map_append,List.map_drop,List.map_take] using hm

theorem nodup_of_image {A : Type u} {B : Type v} (f : A → B)
    (p : List A) (h : (p.map f).Nodup) : p.Nodup := by
  induction p with
  | nil => exact List.nodup_nil
  | cons a p ih =>
    simp only [List.map_cons,List.nodup_cons] at h ⊢
    exact ⟨fun ha => h.1 (List.mem_map.mpr ⟨a,ha,rfl⟩),ih h.2⟩

theorem bound_used {k : Nat} (old : List Nat) (f : Nat → V) (v : Fin k → V)
    (z : Nat) (hz : ∀ x ∈ old, x<z) (a : Nat)
    (ha : Used old f v z a) : a < z+k := by
  rcases ha with ha | ⟨i,rfl⟩
  · have := hz a ha
    omega
  · rcases code_admits old f v z i with ⟨ho,_⟩ | ⟨hc,_⟩
    · have := hz _ ho
      omega
    · have := i.isLt
      omega

noncomputable def newOld (old : List Nat) (f : Nat → V) (v : Fin 4 → V)
    (z a b : Nat) : List Nat := old ++ fourFace old f v z a b

theorem newOld_used (old : List Nat) (f : Nat → V) (v : Fin 4 → V)
    (z a b : Nat) (ha : a∈old) (hb : b∈old) (x : Nat)
    (hx : x ∈ newOld old f v z a b) : Used old f v z x := by
  rcases List.mem_append.mp hx with h | h
  · exact Or.inl h
  · exact fourFace_used old f v z a b ha hb x h

theorem extend_on_ring {k : Nat} (old : List Nat) (f : Nat → V) (v : Fin k → V)
    (z : Nat) (hz : ∀ x ∈ old, x<z) (p : List Nat)
    (hp : ∀ x ∈ p, x ∈ old) :
    p.map (extend f v z) = p.map f := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    simp only [List.map_cons]
    rw [extend_old old f v z hz a (hp a (by simp))]
    rw [ih (fun x hx => hp x (List.mem_cons_of_mem _ hx))]

theorem two_face_images (old : List Nat) (f : Nat → V) (v w : Fin 4 → V)
    (z z₂ a b c d : Nat) (hz : ∀ x ∈ old, x<z) (hz₂ : z+4≤z₂)
    (ha : a∈old) (hb : b∈old) (hc : c∈old) (hd : d∈old)
    (hf : ∀ a ∈ old, ∀ b ∈ old, f a=f b → a=b)
    (hv : ∀ i j, v i=v j → i=j) (hw : ∀ i j, w i=w j → i=j) :
    let p := fourFace old f v z a b
    let old₂ := newOld old f v z a b
    let f₂ := extend f v z
    let q := fourFace old₂ f₂ w z₂ c d
    let g := extend f₂ w z₂
    (∀ x∈old, g x=f x) ∧
    p.map g = [f a,v 0,v 1,v 2,v 3,f b] ∧
    q.map g = [f c,w 0,w 1,w 2,w 3,f d] ∧
    (∀ x ∈ old₂++q, ∀ y ∈ old₂++q, g x=g y → x=y) := by
  dsimp only
  have hmem : ∀ x∈old, x∈newOld old f v z a b :=
    fun x hx => List.mem_append.mpr (Or.inl hx)
  have hspan : ∀ x ∈ newOld old f v z a b, x < z₂ := by
    intro x hx
    have h := bound_used old f v z hz x (newOld_used old f v z a b ha hb x hx)
    omega
  have he₁ : ∀ x∈old, extend (extend f v z) w z₂ x=f x := by
    intro x hx
    exact (extend_old _ _ _ _ hspan x (hmem x hx)).trans
      (extend_old _ _ _ _ hz x hx)
  have hinj : ∀ x ∈ newOld old f v z a b, ∀ y ∈ newOld old f v z a b,
      extend f v z x=extend f v z y → x=y := by
    intro x hx y hy h
    exact extend_inj old f v z hz hf hv x y (newOld_used old f v z a b ha hb x hx)
      (newOld_used old f v z a b ha hb y hy) h
  refine ⟨he₁,?_,?_,?_⟩
  · rw [extend_on_ring _ _ _ _ hspan _
          (fun x hx => List.mem_append.mpr (Or.inr hx))]
    exact fourFace_image old f v z a b ha hb hz
  · rw [fourFace_image _ _ _ _ c d (hmem c hc) (hmem d hd) hspan,
        extend_old old f v z hz c hc,extend_old old f v z hz d hd]
  · intro x hx y hy h
    exact extend_inj _ _ _ _ hspan hinj hw x y
      (newOld_used _ _ _ _ c d (hmem c hc) (hmem d hd) x hx)
      (newOld_used _ _ _ _ c d (hmem c hc) (hmem d hd) y hy) h

#print axioms two_face_images
#print axioms ring_reflect
#print axioms nodup_of_image
#print axioms fourFace_image
#print axioms fourFace_used
#print axioms old_edges_preserved
#print axioms extend_inj
#print axioms code_not_forbidden
end ChartRename
namespace ChartRename
open OppositeHexAtlas

theorem foldmax_lower (l : List Nat) (z : Nat) : z ≤ l.foldl max z := by
  induction l generalizing z with
  | nil => exact Nat.le_refl _
  | cons a as ih =>
    exact Nat.le_trans (Nat.le_max_left _ _) (ih _)

theorem foldmax_mem (l : List Nat) (z a : Nat) (h : a ∈ l) :
    a ≤ l.foldl max z := by
  induction l generalizing z with
  | nil => simp at h
  | cons b bs ih =>
    rcases List.mem_cons.mp h with h | h
    · subst a
      exact Nat.le_trans (Nat.le_max_right _ _) (foldmax_lower bs _)
    · exact ih _ h

theorem distinct_of_nodup (p : List Nat) (h : p.Nodup) :
    distinct p = true := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    obtain ⟨hn,hd⟩ := List.nodup_cons.mp h
    simp [distinct,hn,ih hd]

theorem normalized_face_in_atlas (F : Chart) (f : Nat → V) (v : Fin 4 → V)
    (a b : Nat) (ha : a∈vs F) (hb : b∈vs F)
    (hforbid : ∀ x ∈ base.head!, ∀ i, f x ≠ v i)
    (hn : [f a,v 0,v 1,v 2,v 3,f b].Nodup) :
    let z := (vs F).foldl max 0+1
    fourFace (vs F) f v z a b ∈ appendCases F a b := by
  dsimp only
  let z := (vs F).foldl max 0+1
  have hz : ∀ x∈vs F, x<z := by
    intro x hx
    have h := foldmax_mem (vs F) 0 x hx
    omega
  have slots : ∀ i : Fin 4, code (vs F) f v z i ∈ slot F i.val := by
    intro i
    rcases code_not_forbidden (vs F) (base.head!) f v z hforbid i with
      ⟨hold,hnb⟩ | hnew
    · apply List.mem_append.mpr
      apply Or.inl
      apply List.mem_filter.mpr
      refine ⟨hold,?_⟩
      have ht : (base.head!).contains (code (vs F) f v z i) = false := by
        cases ht : (base.head!).contains (code (vs F) f v z i)
        · rfl
        · exact False.elim (hnb (List.contains_iff_mem.mp ht))
      simp [hnb]
    · apply List.mem_append.mpr
      exact Or.inr (by simp [z,hnew])
  have hn' : (fourFace (vs F) f v z a b).Nodup :=
    nodup_of_image _ _ ((fourFace_image (vs F) f v z a b ha hb hz).symm ▸ hn)
  exact mem_appendCases F a b _ _ _ _ (slots 0) (slots 1) (slots 2) (slots 3)
    (distinct_of_nodup _ hn')

#print axioms normalized_face_in_atlas
end ChartRename

namespace ChartRename
open OppositeHexAtlas
universe u
variable {V : Type u}

theorem erase_nat_mem (x : Nat) (l acc : List Nat) :
    x ∈ List.eraseDupsBy.loop (· == ·) l acc ↔ x ∈ l ∨ x ∈ acc := by
  induction l generalizing acc with
  | nil => simp [List.eraseDupsBy.loop]
  | cons a l ih =>
    have ht : acc.any (fun b => a == b) = true ↔ a ∈ acc := by
      simp [List.any_eq_true]
    cases h : acc.any (fun b => a == b)
    · simp only [List.eraseDupsBy.loop,h,ih,List.mem_cons]
      constructor
      · intro hh
        rcases hh with h1 | h1
        · exact Or.inl (Or.inr h1)
        · rcases h1 with h2 | h2
          · exact Or.inl (Or.inl h2)
          · exact Or.inr h2
      · intro hh
        rcases hh with h1 | h1
        · rcases h1 with h2 | h2
          · exact Or.inr (Or.inl h2)
          · exact Or.inl h2
        · exact Or.inr (Or.inr h1)
    · have ha := ht.mp h
      simp only [List.eraseDupsBy.loop,h,ih,List.mem_cons]
      constructor
      · intro hh
        exact hh.imp_left Or.inr
      · intro hh
        rcases hh with h1 | h1
        · rcases h1 with h2 | h2
          · subst x
            exact Or.inr ha
          · exact Or.inl h2
        · exact Or.inr h1

theorem vs_append_single (F : Chart) (p : Face) (x : Nat) :
    x ∈ vs (F++[p]) ↔ x ∈ vs F ∨ x ∈ p := by
  simp [vs,List.eraseDups,List.eraseDupsBy,erase_nat_mem]

def reserve (F : Chart) : Nat := (vs F).foldl max 0+1
theorem reserve_gt (F : Chart) (x : Nat) (h : x ∈ vs F) : x < reserve F :=
  Nat.lt_succ_of_le (foldmax_mem _ _ x h)

theorem canonical_two_extensions (F : Chart) (f : Nat → V) (v w : Fin 4 → V)
    (a b c d : Nat) (ha : a∈vs F) (hb : b∈vs F) (hc : c∈vs F) (hd : d∈vs F)
    (hf : ∀ x∈vs F, ∀ y∈vs F, f x=f y → x=y)
    (hv : ∀ i j, v i=v j → i=j) (hw : ∀ i j, w i=w j → i=j)
    (hbase : ∀ x∈base.head!, x∈vs F)
    (hno₁ : ∀ x∈base.head!, ∀ i, f x≠v i)
    (hno₂ : ∀ x∈base.head!, ∀ i, f x≠w i)
    (hn₁ : [f a,v 0,v 1,v 2,v 3,f b].Nodup)
    (hn₂ : [f c,w 0,w 1,w 2,w 3,f d].Nodup) :
    let z := reserve F
    let p := fourFace (vs F) f v z a b
    let F₂ := F++[p]
    let z₂ := reserve F₂
    let f₂ := extend f v z
    let q := fourFace (vs F₂) f₂ w z₂ c d
    let g := extend f₂ w z₂
    p ∈ appendCases F a b ∧ q ∈ appendCases F₂ c d ∧
    (∀ x∈vs F, g x=f x) ∧
    p.map g = [f a,v 0,v 1,v 2,v 3,f b] ∧
    q.map g = [f c,w 0,w 1,w 2,w 3,f d] ∧
    (∀ x∈vs (F₂++[q]), ∀ y∈vs (F₂++[q]), g x=g y → x=y) := by
  dsimp only
  let z := reserve F
  let p := fourFace (vs F) f v z a b
  let F₂ := F++[p]
  let z₂ := reserve F₂
  let f₂ := extend f v z
  let q := fourFace (vs F₂) f₂ w z₂ c d
  let g := extend f₂ w z₂
  have liftOld : ∀ x∈vs F, x∈vs F₂ :=
    fun x hx => (vs_append_single F p x).mpr (Or.inl hx)
  have hz : ∀ x∈vs F, x<z := reserve_gt F
  have hz₂ : ∀ x∈vs F₂, x<z₂ := reserve_gt F₂
  have hold₁ : ∀ x∈vs F, f₂ x=f x :=
    fun x hx => extend_old _ _ _ _ hz x hx
  have hold₂ : ∀ x∈vs F₂, g x=f₂ x :=
    fun x hx => extend_old _ _ _ _ hz₂ x hx
  have use₁ : ∀ x∈vs F₂, Used (vs F) f v z x := by
    intro x hx
    rcases (vs_append_single F p x).mp hx with h | h
    · exact Or.inl h
    · exact fourFace_used _ _ _ _ _ _ ha hb x h
  have hi₁ : ∀ x∈vs F₂, ∀ y∈vs F₂, f₂ x=f₂ y → x=y := by
    intro x hx y hy h
    exact extend_inj _ _ _ _ hz hf hv x y (use₁ x hx) (use₁ y hy) h
  have hno₂' : ∀ x∈base.head!, ∀ i, f₂ x≠w i := by
    intro x hx i
    rw [hold₁ x (hbase x hx)]
    exact hno₂ x hx i
  have hn₂' : [f₂ c,w 0,w 1,w 2,w 3,f₂ d].Nodup := by
    rw [hold₁ c hc,hold₁ d hd]
    exact hn₂
  refine ⟨normalized_face_in_atlas F f v a b ha hb hno₁ hn₁,
    normalized_face_in_atlas F₂ f₂ w c d (liftOld c hc) (liftOld d hd) hno₂' hn₂',
    ?_,?_,?_,?_⟩
  · exact fun x hx => (hold₂ x (liftOld x hx)).trans (hold₁ x hx)
  · rw [show p.map g = p.map f₂ from
      extend_on_ring _ _ _ _ hz₂ _ (fun x hx =>
        (vs_append_single F p x).mpr (Or.inr hx))]
    exact fourFace_image _ _ _ _ _ _ ha hb hz
  · have hq : q.map g = [f₂ c,w 0,w 1,w 2,w 3,f₂ d] :=
      fourFace_image _ _ _ _ _ _ (liftOld c hc) (liftOld d hd) hz₂
    rw [hold₁ c hc,hold₁ d hd] at hq
    exact hq
  · have use₂ : ∀ x∈vs (F₂++[q]), Used (vs F₂) f₂ w z₂ x := by
      intro x hx
      rcases (vs_append_single F₂ q x).mp hx with h | h
      · exact Or.inl h
      · exact fourFace_used _ _ _ _ _ _ (liftOld c hc) (liftOld d hd) x h
    intro x hx y hy h
    exact extend_inj _ _ _ _ hz₂ hi₁ hw x y (use₂ x hx) (use₂ y hy) h

#print axioms canonical_two_extensions
end ChartRename
namespace ChartGates
open OppositeHexAtlas
universe u
variable {V : Type u}

def rawPairs {A : Type u} (p : List A) : List (A × A) :=
  p.zip (p.drop 1 ++ p.take 1)

def Touch {A : Type u} (p : List A) (a b : A) :=
  (a,b) ∈ rawPairs p ∨ (b,a) ∈ rawPairs p

def ProperFaces [BEq V] (p q : List V) : Prop :=
  match p.filter (fun x => q.contains x) with
  | [] | [_] => True
  | [a,b] => Touch p a b ∧ Touch q a b
  | _ => False

theorem mapped_contains [BEq V] [LawfulBEq V] (f : Nat → V)
    (q : List Nat) (x : Nat)
    (hi : ∀ y ∈ q, f x = f y → x=y) :
    (q.map f).contains (f x) = q.contains x := by
  have he : (q.map f).contains (f x) = true ↔ q.contains x = true := by
    repeat rw [List.contains_iff_mem]
    constructor
    · intro h
      obtain ⟨y,hy,hxy⟩ := List.mem_map.mp h
      simpa [hi y hy hxy.symm] using hy
    · intro h
      exact List.mem_map.mpr ⟨x,h,rfl⟩
  cases h₁ : (q.map f).contains (f x) <;> cases h₂ : q.contains x <;>
    simp_all

theorem shared_map [BEq V] [LawfulBEq V] (f : Nat → V)
    (p q : List Nat) (hi : ∀ x∈p, ∀ y∈q, f x=f y → x=y) :
    ((p.map f).filter (fun x => (q.map f).contains x)) =
      (p.filter (fun x => q.contains x)).map f := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    rw [List.map_cons,List.filter_cons,List.filter_cons]
    rw [mapped_contains f q a (fun y hy h => hi a (by simp) y hy h)]
    have he := ih (fun x hx y hy h => hi x (List.mem_cons_of_mem _ hx) y hy h)
    split <;> simp_all

theorem zip_plain_map {A : Type u} {B : Type v} (f : A → B) (xs ys : List A) :
    (xs.map f).zip (ys.map f) = (xs.zip ys).map (fun (a,b) => (f a,f b)) := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    cases ys with
    | nil => simp
    | cons y ys => simp [ih]

theorem raw_map (f : Nat → V) (p : List Nat) :
    rawPairs (p.map f) = (rawPairs p).map (fun (a,b) => (f a,f b)) := by
  unfold rawPairs
  rw [← List.map_drop, ← List.map_take, ← List.map_append, zip_plain_map]

theorem zip_endpoints (l m : List Nat) (a b : Nat) (h : (a,b) ∈ l.zip m) :
    a∈l ∧ b∈m := by
  induction l generalizing m with
  | nil => simp at h
  | cons x xs ih =>
    cases m with
    | nil => simp at h
    | cons y ys =>
      simp only [List.zip_cons_cons,List.mem_cons] at h ⊢
      rcases h with h | h
      · cases h
        exact ⟨Or.inl rfl,Or.inl rfl⟩
      · exact ⟨Or.inr (ih ys h).1,Or.inr (ih ys h).2⟩

theorem raw_endpoints (p : List Nat) (a b : Nat) (h : (a,b) ∈ rawPairs p) :
    a∈p ∧ b∈p := by
  obtain ⟨ha,hb⟩ := zip_endpoints _ _ a b h
  refine ⟨ha,?_⟩
  rcases List.mem_append.mp hb with hb | hb
  · exact List.mem_of_mem_drop hb
  · exact List.mem_of_mem_take hb

theorem touch_reflect (f : Nat → V) (p : List Nat) (a b : Nat)
    (hs : a∈p ∧ b∈p)
    (hi : ∀ x∈p, ∀ y∈p, f x=f y → x=y)
    (h : Touch (p.map f) (f a) (f b)) :
    (fed p).contains (ed a b) = true := by
  have bridge : ∀ x y : Nat, x∈p → y∈p →
      (f x,f y) ∈ rawPairs (p.map f) → ed x y ∈ fed p := by
    intro x y hx hy hxy
    rw [raw_map] at hxy
    obtain ⟨⟨u,v⟩,hm,he⟩ := List.mem_map.mp hxy
    have e1 : f u=f x := congrArg Prod.fst he
    have e2 : f v=f y := congrArg Prod.snd he
    have hp := raw_endpoints p u v hm
    have hux := hi u hp.1 x hx e1
    have hvy := hi v hp.2 y hy e2
    subst u
    subst v
    exact List.mem_map.mpr ⟨(x,y),hm,rfl⟩
  apply List.contains_iff_mem.mpr
  rcases h with h | h
  · exact bridge a b hs.1 hs.2 h
  · have hh := bridge b a hs.2 hs.1 h
    simpa [ed,Nat.min_comm,Nat.max_comm] using hh

theorem proper_reflect [BEq V] [LawfulBEq V] (f : Nat → V) (p q : List Nat)
    (hi : ∀ x, x∈p ∨ x∈q → ∀ y, y∈p ∨ y∈q → f x=f y → x=y)
    (h : ProperFaces (p.map f) (q.map f)) : properPair p q = true := by
  unfold ProperFaces at h
  rw [shared_map f p q (fun x hx y hy h => hi x (.inl hx) y (.inr hy) h)] at h
  unfold properPair
  generalize he : p.filter (fun x => q.contains x) = L at h ⊢
  cases L with
  | nil => rfl
  | cons a xs =>
    cases xs with
    | nil => rfl
    | cons b ys =>
      cases ys with
      | nil =>
        have hs : ∀ x∈[a,b], x ∈ p ∧ x∈q := by
          intro x hx
          rw [← he] at hx
          exact ⟨(List.mem_filter.mp hx).1,List.contains_iff_mem.mp (List.mem_filter.mp hx).2⟩
        change Touch (p.map f) (f a) (f b) ∧ Touch (q.map f) (f a) (f b) at h
        simp only [Bool.and_eq_true]
        exact ⟨touch_reflect f p a b ⟨(hs a (by simp)).1,(hs b (by simp)).1⟩
            (fun x hx y hy h => hi x (.inl hx) y (.inl hy) h) h.1,
          touch_reflect f q a b ⟨(hs a (by simp)).2,(hs b (by simp)).2⟩
            (fun x hx y hy h => hi x (.inr hx) y (.inr hy) h) h.2⟩
      | cons c zs =>
        exact False.elim h

theorem all_proper_reflect [BEq V] [LawfulBEq V] (f : Nat → V) (F : Chart)
    (hi : ∀ x∈F.flatten, ∀ y∈F.flatten, f x=f y → x=y)
    (h : (F.map (·.map f)).Pairwise ProperFaces) :
    allPairs properPair F = true := by
  induction F with
  | nil => rfl
  | cons p F ih =>
    simp only [List.map_cons,List.pairwise_cons] at h
    simp only [allPairs,Bool.and_eq_true]
    constructor
    · apply List.all_eq_true.mpr
      intro q hq
      have hq' : q.map f ∈ F.map (·.map f) := List.mem_map.mpr ⟨q,hq,rfl⟩
      apply proper_reflect f p q _ (h.1 _ hq')
      intro x hx y hy he
      apply hi x _ y _ he
      · rcases hx with hx | hx
        · exact List.mem_flatten.mpr ⟨p,by simp,hx⟩
        · exact List.mem_flatten.mpr ⟨q,List.mem_cons_of_mem _ hq,hx⟩
      · rcases hy with hy | hy
        · exact List.mem_flatten.mpr ⟨p,by simp,hy⟩
        · exact List.mem_flatten.mpr ⟨q,List.mem_cons_of_mem _ hq,hy⟩
    · apply ih _ h.2
      intro x hx y hy he
      apply hi x _ y _ he
      · obtain ⟨q,hq,hm⟩ := List.mem_flatten.mp hx
        exact List.mem_flatten.mpr ⟨q,List.mem_cons_of_mem _ hq,hm⟩
      · obtain ⟨q,hq,hm⟩ := List.mem_flatten.mp hy
        exact List.mem_flatten.mpr ⟨q,List.mem_cons_of_mem _ hq,hm⟩

#print axioms all_proper_reflect
#print axioms proper_reflect
end ChartGates
namespace ChartGates
open OppositeHexAtlas
universe u
variable {V : Type u}

theorem dedup_loop_mem {A : Type u} [BEq A] [LawfulBEq A]
    (x : A) (l acc : List A) :
    x ∈ List.eraseDupsBy.loop (· == ·) l acc ↔ x∈l ∨ x∈acc := by
  induction l generalizing acc with
  | nil => simp [List.eraseDupsBy.loop]
  | cons a l ih =>
    have ht : acc.any (fun b => a == b) = true ↔ a ∈ acc := by
      simp [List.any_eq_true]
    cases h : acc.any (fun b => a == b)
    · simp only [List.eraseDupsBy.loop,h,ih,List.mem_cons]
      constructor
      · intro hh
        rcases hh with h1 | h1
        · exact Or.inl (Or.inr h1)
        · rcases h1 with h2 | h2
          · exact Or.inl (Or.inl h2)
          · exact Or.inr h2
      · intro hh
        rcases hh with h1 | h1
        · rcases h1 with h2 | h2
          · exact Or.inr (Or.inl h2)
          · exact Or.inl h2
        · exact Or.inr (Or.inr h1)
    · have ha := ht.mp h
      simp only [List.eraseDupsBy.loop,h,ih,List.mem_cons]
      constructor
      · intro hh
        exact hh.imp_left Or.inr
      · intro hh
        rcases hh with h1 | h1
        · rcases h1 with h2 | h2
          · subst x
            exact Or.inr ha
          · exact Or.inl h2
        · exact Or.inr h1

theorem mem_dedup {A : Type u} [BEq A] [LawfulBEq A] (x : A) (l : List A) :
    x ∈ l.eraseDups ↔ x ∈ l := by
  simp [List.eraseDups,List.eraseDupsBy,dedup_loop_mem]

theorem nodup_reverse_init {A : Type u} (l : List A) (h : l.Nodup) :
    l.reverse.Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a l ih =>
    obtain ⟨ha,hl⟩ := List.nodup_cons.mp h
    rw [List.reverse_cons]
    apply List.nodup_append.mpr
    refine ⟨ih hl,by simp,?_⟩
    intro b hb c hc he
    have hc' : c=a := by simpa using hc
    rw [hc'] at he
    exact ha (he ▸ List.mem_reverse.mp hb)

theorem dedup_loop_nodup {A : Type u} [BEq A] [LawfulBEq A]
    (l acc : List A) (hacc : acc.Nodup) :
    (List.eraseDupsBy.loop (· == ·) l acc).Nodup := by
  induction l generalizing acc with
  | nil =>
    simpa [List.eraseDupsBy.loop] using nodup_reverse_init acc hacc
  | cons a l ih =>
    have ht : acc.any (fun b => a == b) = true ↔ a ∈ acc := by
      simp [List.any_eq_true]
    cases h : acc.any (fun b => a == b)
    · have hna : a∉acc := by
        intro ha
        have hb := ht.mpr ha
        rw [h] at hb
        contradiction
      simpa [List.eraseDupsBy.loop,h] using ih (a::acc) (List.nodup_cons.mpr ⟨hna,hacc⟩)
    · simpa [List.eraseDupsBy.loop,h] using ih acc hacc

theorem dedup_nodup {A : Type u} [BEq A] [LawfulBEq A] (l : List A) :
    l.eraseDups.Nodup :=
  dedup_loop_nodup l [] List.nodup_nil

theorem es_sorted (F : Chart) (e : Edge) (h : e∈es F) : e.1 ≤ e.2 := by
  obtain ⟨p,hp,he⟩ := List.mem_flatMap.mp ((mem_dedup _ _).mp h)
  obtain ⟨⟨a,b⟩,hab,rfl⟩ := List.mem_map.mp he
  exact Nat.le_trans (Nat.min_le_left _ _) (Nat.le_max_left _ _)

theorem norm_ed (a b : Nat) (h : a≤b) : ed a b=(a,b) := by
  simp [ed,Nat.min_eq_left h,Nat.max_eq_right h]

theorem neighbor_edge (E : List Edge) (x y : Nat)
    (hs : ∀ e∈E, e.1≤e.2) (h : y∈neighbors E x) : ed x y∈E := by
  induction E with
  | nil => simp [neighbors] at h
  | cons e E ih =>
    rcases e with ⟨a,b⟩
    have hab : a≤b := hs (a,b) (by simp)
    have htail : ∀ e∈E, e.1≤e.2 := fun e he => hs e (List.mem_cons_of_mem _ he)
    by_cases ha : a=x
    · subst a
      rw [show neighbors ((x,b)::E) x = b::neighbors E x by
        simp only [neighbors,List.filterMap_cons,beq_self_eq_true,if_true]] at h
      rcases List.mem_cons.mp h with ey | h
      · subst y
        simp [norm_ed x b hab]
      · exact List.mem_cons_of_mem _ (ih htail h)
    · by_cases hb : b=x
      · subst b
        rw [show neighbors ((a,x)::E) x = a::neighbors E x by
          simp only [neighbors,List.filterMap_cons,beq_iff_eq,ha,if_false,if_true]] at h
        rcases List.mem_cons.mp h with ey | h
        · subst y
          simp [ed,Nat.min_eq_right hab,Nat.max_eq_left hab]
        · exact List.mem_cons_of_mem _ (ih htail h)
      · have ht : y∈neighbors E x := by simpa [neighbors,ha,hb] using h
        exact List.mem_cons_of_mem _ (ih htail ht)

theorem neighbor_nodup (E : List Edge) (x : Nat)
    (hs : ∀ e∈E, e.1≤e.2) (hn : E.Nodup) : (neighbors E x).Nodup := by
  induction E with
  | nil => exact List.nodup_nil
  | cons e E ih =>
    rcases e with ⟨a,b⟩
    obtain ⟨hne,htn⟩ := List.nodup_cons.mp hn
    have hab : a≤b := hs (a,b) (by simp)
    have htail : ∀ e∈E, e.1≤e.2 := fun e he => hs e (List.mem_cons_of_mem _ he)
    have ht := ih htail htn
    by_cases ha : a=x
    · subst a
      rw [show neighbors ((x,b)::E) x = b::neighbors E x by
        simp only [neighbors,List.filterMap_cons,beq_self_eq_true,if_true]]
      apply List.nodup_cons.mpr
      exact ⟨fun hh => hne (norm_ed x b hab ▸ neighbor_edge E x b htail hh),ht⟩
    · by_cases hb : b=x
      · subst b
        rw [show neighbors ((a,x)::E) x = a::neighbors E x by
          simp only [neighbors,List.filterMap_cons,beq_iff_eq,ha,if_false,if_true]]
        apply List.nodup_cons.mpr
        have hn' : ed x a = (a,x) := by simp [ed,Nat.min_eq_right hab,Nat.max_eq_left hab]
        exact ⟨fun hh => hne (hn' ▸ neighbor_edge E x a htail hh),ht⟩
      · simpa [neighbors,ha,hb] using ht

theorem nodup_map_local {A : Type u} {B : Type v} (f : A → B) (p : List A)
    (hn : p.Nodup) (hi : ∀ x∈p, ∀ y∈p, f x=f y → x=y) : (p.map f).Nodup := by
  induction p with
  | nil => exact List.nodup_nil
  | cons a p ih =>
    obtain ⟨hna,hnd⟩ := List.nodup_cons.mp hn
    apply List.nodup_cons.mpr
    constructor
    · intro h
      obtain ⟨x,hx,he⟩ := List.mem_map.mp h
      exact hna ((hi x (List.mem_cons_of_mem _ hx) a (by simp) he) ▸ hx)
    · exact ih hnd (fun x hx y hy h => hi x (List.mem_cons_of_mem _ hx)
        y (List.mem_cons_of_mem _ hy) h)

theorem chart_vertex_mem (F : Chart) (a b : Nat) (h : ed a b∈es F) :
    a∈F.flatten ∧ b∈F.flatten := by
  obtain ⟨p,hp,he⟩ := List.mem_flatMap.mp ((mem_dedup _ _).mp h)
  obtain ⟨⟨x,y⟩,hxy,heq⟩ := List.mem_map.mp he
  have hv := raw_endpoints p x y hxy
  have pairs : (x=a ∧ y=b) ∨ (x=b ∧ y=a) := by
    unfold ed at heq
    have h₁ := congrArg Prod.fst heq
    have h₂ := congrArg Prod.snd heq
    simp only at h₁ h₂
    omega
  rcases pairs with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨List.mem_flatten.mpr ⟨p,hp,hv.1⟩,List.mem_flatten.mpr ⟨p,hp,hv.2⟩⟩
  · exact ⟨List.mem_flatten.mpr ⟨p,hp,hv.2⟩,List.mem_flatten.mpr ⟨p,hp,hv.1⟩⟩

def DegreeAtMostThree (R : V → V → Prop) : Prop :=
  ∀ u (l : List V), l.Nodup → (∀ v∈l,R u v) → l.length≤3

theorem degree_reflect (F : Chart) (f : Nat → V) (R : V→V→Prop)
    (hd : DegreeAtMostThree R)
    (hi : ∀ a∈F.flatten, ∀ b∈F.flatten, f a=f b → a=b)
    (he : ∀ a b, ed a b∈es F → R (f a) (f b)) :
    (vs F).all (fun a => (neighbors (es F) a).length ≤ 3) = true := by
  apply List.all_eq_true.mpr
  intro a ha
  let L := neighbors (es F) a
  have hs := es_sorted F
  have hL : ∀ b∈L, ed a b∈es F := fun b hb => neighbor_edge (es F) a b hs hb
  have hn : L.Nodup := neighbor_nodup (es F) a hs (dedup_nodup _)
  have hn' : (L.map f).Nodup :=
    nodup_map_local f L hn (fun x hx y hy hh =>
      hi x (chart_vertex_mem F a x (hL x hx)).2 y (chart_vertex_mem F a y (hL y hy)).2 hh)
  have hr : ∀ x∈L.map f, R (f a) x := by
    intro x hx
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hx
    exact he a b (hL b hb)
  have hamb := hd (f a) (L.map f) hn' hr
  simpa [L] using hamb

#print axioms degree_reflect
end ChartGates
namespace ChartGates
open OppositeHexAtlas
universe u v
variable {V : Type u}

def rawWedges {A : Type u} (p : List A) : List ((A×A)×A) :=
  (((p.drop 1 ++ p.take 1).zip p).zip (p.drop 2 ++ p.take 2))

def mapPair {A : Type u} {B : Type v} (f : A→B) (ab : A×A) : B×B :=
  (f ab.1,f ab.2)
def mapWedge {A : Type u} {B : Type v} (f : A→B) (w : (A×A)×A) : (B×B)×B :=
  (mapPair f w.1,f w.2)

def WedgeConflict {A : Type u} (w z : (A×A)×A) : Prop :=
  w.1.1=z.1.1 ∧ ((w.1.2=z.1.2 ∧ w.2=z.2) ∨
      (w.1.2=z.2 ∧ w.2=z.1.2))

def edgeMatch {A : Type u} [BEq A] (a b : A) (w : A×A) : Bool :=
  (w.1==a && w.2==b) || (w.1==b && w.2==a)

theorem zip_cross_map {A B : Type u} {C D : Type v}
    (f : A→C) (g : B→D) (xs : List A) (ys : List B) :
    (xs.map f).zip (ys.map g)=(xs.zip ys).map (fun (a,b) => (f a,g b)) := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    cases ys with
    | nil => simp
    | cons y ys => simp [ih]

theorem rawWedges_map (f : Nat→V) (p : Face) :
    rawWedges (p.map f) = (rawWedges p).map (mapWedge f) := by
  unfold rawWedges
  rw [← List.map_drop,← List.map_take,← List.map_drop,← List.map_take]
  rw [← List.map_append,← List.map_append,zip_cross_map,zip_cross_map]
  rfl

theorem flatMap_map_comm {A B : Type u} {C D : Type v}
    (f : A→C) (g : B→D) (h₁ : A→List B) (h₂ : C→List D)
    (l : List A) (h : ∀ a, h₂ (f a)=(h₁ a).map g) :
    (l.map f).flatMap h₂ = (l.flatMap h₁).map g := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [h,ih,List.map_append]

theorem raw_wedge_tape (F : Chart) :
    F.flatMap fwed = (F.flatMap rawWedges).map (fun ((b,a),c) => (b,ed a c)) := by
  induction F with
  | nil => rfl
  | cons p F ih => simp [fwed,rawWedges,ih,List.map_append]

theorem raw_edge_tape (F : Chart) :
    F.flatMap fed = (F.flatMap rawPairs).map (fun (a,b) => ed a b) := by
  induction F with
  | nil => rfl
  | cons p F ih => simp [fed,rawPairs,ih,List.map_append]

theorem eq_edge_cases (a b c d : Nat) (h : ed a b = ed c d) :
    (a=c ∧ b=d) ∨ (a=d ∧ b=c) := by
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  simp only [ed] at h₁ h₂
  omega

theorem pairwise_map_transfer {A : Type u} {B : Type v} (l : List A)
    (f : A→B) (R : A→A→Prop) (S : B→B→Prop)
    (h : (l.map f).Pairwise S) (hi : ∀ x y, S (f x) (f y) → R x y) :
    l.Pairwise R := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons a l ih =>
    simp only [List.map_cons,List.pairwise_cons] at h ⊢
    exact ⟨fun b hb => hi a b (h.1 _ (List.mem_map.mpr ⟨b,hb,rfl⟩)),ih h.2⟩

theorem pairwise_map_output {A : Type u} {B : Type v} (l : List A)
    (f : A→B) (S : B→B→Prop)
    (h : l.Pairwise (fun x y => S (f x) (f y))) :
    (l.map f).Pairwise S := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons a l ih =>
    simp only [List.pairwise_cons,List.map_cons] at h ⊢
    refine ⟨?_,ih h.2⟩
    intro b hb
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hb
    exact h.1 c hc

theorem nodup_distinct {A : Type u} [BEq A] [LawfulBEq A] (p : List A)
    (h : p.Nodup) : distinct p = true := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    obtain ⟨hn,hd⟩ := List.nodup_cons.mp h
    simp [distinct,hn,ih hd]

theorem wedges_reflect (F : Chart) (f : Nat→V)
    (h : ((F.map (·.map f)).flatMap rawWedges).Pairwise
      (fun a b => ¬ WedgeConflict a b)) :
    distinct (F.flatMap fwed) = true := by
  have hw := flatMap_map_comm (fun p : Face => p.map f) (mapWedge f)
    rawWedges rawWedges F (rawWedges_map f)
  rw [hw] at h
  rw [raw_wedge_tape]
  apply nodup_distinct
  apply pairwise_map_output
  apply pairwise_map_transfer _ (mapWedge f) _ _ h
  rintro ⟨⟨b,a⟩,c⟩ ⟨⟨y,x⟩,z⟩ hn eq
  have hcenter : b=y := congrArg Prod.fst eq
  have hend : ed a c=ed x z := congrArg Prod.snd eq
  apply hn
  rcases eq_edge_cases a c x z hend with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨congrArg f hcenter,Or.inl ⟨rfl,rfl⟩⟩
  · exact ⟨congrArg f hcenter,Or.inr ⟨rfl,rfl⟩⟩

theorem filter_count_mono {A : Type u} (l : List A) (p q : A→Bool)
    (h : ∀ x, p x=true → q x=true) :
    (l.filter p).length ≤ (l.filter q).length := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons a l ih =>
    cases hp : p a <;> cases hq : q a
    · simpa [hp,hq] using ih
    · simp [hp,hq]
      omega
    · have hit := h a hp
      rw [hq] at hit
      contradiction
    · simpa [hp,hq] using ih

theorem filter_count_map {A : Type u} {B : Type v} (l : List A) (f : A→B) (q : B→Bool) :
    ((l.map f).filter q).length = (l.filter (fun x => q (f x))).length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases h : q (f a) <;> simp [h,ih]

theorem edgeCounts_reflect [BEq V] [LawfulBEq V] (F : Chart) (f : Nat→V)
    (h : ∀ a b : V, (((F.map (·.map f)).flatMap rawPairs).filter
      (edgeMatch a b)).length ≤ 2) :
    (es F).all (fun e => ((F.flatMap fed).filter (· == e)).length ≤ 2) = true := by
  apply List.all_eq_true.mpr
  rintro ⟨a,b⟩ _
  have hs := h (f a) (f b)
  rw [flatMap_map_comm (fun p : Face => p.map f) (mapPair f)
       rawPairs rawPairs F (raw_map f),filter_count_map] at hs
  rw [raw_edge_tape,filter_count_map]
  have hm := filter_count_mono (F.flatMap rawPairs)
    (fun p => ed p.1 p.2==(a,b)) (fun p => edgeMatch (f a) (f b) (mapPair f p)) (by
      rintro ⟨x,y⟩ he
      have he' : ed x y=(a,b) := by exact beq_iff_eq.mp he
      unfold ed at he'
      have hx := congrArg Prod.fst he'
      have hy := congrArg Prod.snd he'
      simp only at hx hy
      have hp : (x=a ∧ y=b) ∨ (x=b ∧ y=a) := by omega
      rcases hp with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp [mapPair,edgeMatch])
  exact decide_eq_true (Nat.le_trans hm hs)

#print axioms wedges_reflect
#print axioms edgeCounts_reflect
end ChartGates
namespace ChartGates
open OppositeHexAtlas
universe u v
variable {V : Type u}

theorem nodup_of_map_init {A : Type u} {B : Type v} (f : A→B)
    (p : List A) (h : (p.map f).Nodup) : p.Nodup := by
  induction p with
  | nil => exact List.nodup_nil
  | cons a p ih =>
    simp only [List.map_cons,List.nodup_cons] at h ⊢
    exact ⟨fun ha => h.1 (List.mem_map.mpr ⟨a,ha,rfl⟩),ih h.2⟩

structure FacialRules [BEq V] (R : V→V→Prop) (P : List (List V)) : Prop where
  rings : ∀ p∈P, p.length=6 ∧ p.Nodup
  proper : P.Pairwise ProperFaces
  wedges : (P.flatMap rawWedges).Pairwise (fun a b => ¬ WedgeConflict a b)
  edges : ∀ a b, ((P.flatMap rawPairs).filter (edgeMatch a b)).length≤2
  adjacency : ∀ p∈P, ∀ a b, (a,b)∈rawPairs p → R a b

theorem rules_prefix [BEq V] (R : V→V→Prop) (P Q : List (List V))
    (h : FacialRules R (P++Q)) : FacialRules R P := by
  constructor
  · intro p hp; exact h.rings p (List.mem_append.mpr (Or.inl hp))
  · exact (List.pairwise_append.mp h.proper).1
  · have hw := h.wedges
    rw [List.flatMap_append] at hw
    exact (List.pairwise_append.mp hw).1
  · intro a b
    have he := h.edges a b
    rw [List.flatMap_append,List.filter_append,List.length_append] at he
    omega
  · intro p hp a b he
    exact h.adjacency p (List.mem_append.mpr (Or.inl hp)) a b he

theorem mapped_edges_preserved [BEq V] (F : Chart) (f : Nat→V) (R : V→V→Prop)
    (hR : ∀ a b, R a b→R b a)
    (h : FacialRules R (F.map (·.map f))) :
    ∀ a b, ed a b∈es F → R (f a) (f b) := by
  intro a b he
  obtain ⟨p,hp,hf⟩ := List.mem_flatMap.mp ((mem_dedup _ _).mp he)
  obtain ⟨⟨u,v⟩,hm,heq⟩ := List.mem_map.mp hf
  have hr : (f u,f v)∈rawPairs (p.map f) := by
    rw [raw_map]
    exact List.mem_map.mpr ⟨(u,v),hm,rfl⟩
  have hadj := h.adjacency (p.map f) (List.mem_map.mpr ⟨p,hp,rfl⟩) (f u) (f v) hr
  rcases eq_edge_cases u v a b heq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact hadj
  · exact hR _ _ hadj

theorem full_gate_reflect [BEq V] [LawfulBEq V] (F : Chart) (f : Nat→V)
    (R : V→V→Prop) (hs : ∀ a b, R a b → R b a)
    (hd : DegreeAtMostThree R)
    (hi : ∀ a∈F.flatten,∀ b∈F.flatten,f a=f b → a=b)
    (h : FacialRules R (F.map (·.map f))) : gate F = true := by
  have hr : F.all (fun p => p.length==6 && distinct p) = true := by
    apply List.all_eq_true.mpr
    intro p hp
    have hh := h.rings (p.map f) (List.mem_map.mpr ⟨p,hp,rfl⟩)
    have hlen : p.length=6 := by simpa using hh.1
    simp [hlen,nodup_distinct p (nodup_of_map_init f p hh.2)]
  have hp := all_proper_reflect f F hi h.proper
  have hw := wedges_reflect F f h.wedges
  have he := edgeCounts_reflect F f h.edges
  have hg := degree_reflect F f R hd hi (mapped_edges_preserved F f R hs h)
  simp only [gate,hr,hp,hw,he,hg,Bool.and_true]

#print axioms full_gate_reflect
#print axioms mapped_edges_preserved
end ChartGates
namespace ChartGates
open OppositeHexAtlas
open ChartRename
universe u
variable {V : Type u} [BEq V] [LawfulBEq V]

theorem normalized_abstract_rings_to_cycle (G : SimpleGraph V)
    (f : Nat→V) (v w : Fin 4→V)
    (hf : ∀ x∈vs base, ∀ y∈vs base, f x=f y → x=y)
    (hv : ∀ i j, v i=v j → i=j) (hw : ∀ i j, w i=w j → i=j)
    (hno₁ : ∀ x∈base.head!, ∀ i, f x≠v i)
    (hno₂ : ∀ x∈base.head!, ∀ i, f x≠w i)
    (hd : DegreeAtMostThree G.Adj)
    (hRules : FacialRules G.Adj ((base.map (·.map f)) ++
      [[f 4,v 0,v 1,v 2,v 3,f 5],[f 5,w 0,w 1,w 2,w 3,f 6]])) :
    ∃ u, ∃ c : G.Walk u u, c.IsCycle ∧
      (c.length=4 ∨ c.length=8 ∨ c.length=16) := by
  have hn₁ := (hRules.rings [f 4,v 0,v 1,v 2,v 3,f 5] (by simp)).2
  have hn₂ := (hRules.rings [f 5,w 0,w 1,w 2,w 3,f 6] (by simp)).2
  have hbase : ∀ x∈base.head!, x∈vs base := by
    intro x hx
    unfold vs
    exact (mem_dedup _ _).mpr (List.mem_flatten.mpr ⟨base.head!,by decide,hx⟩)
  let z := reserve base
  let p := fourFace (vs base) f v z 4 5
  let F₂ := base++[p]
  let z₂ := reserve F₂
  let f₂ := extend f v z
  let q := fourFace (vs F₂) f₂ w z₂ 5 6
  let g := extend f₂ w z₂
  obtain ⟨hp,hq,hold,hpI,hqI,hi⟩ := canonical_two_extensions base f v w 4 5 5 6
    (by decide) (by decide) (by decide) (by decide) hf hv hw hbase hno₁ hno₂ hn₁ hn₂
  change p∈appendCases base 4 5 at hp
  change q∈appendCases F₂ 5 6 at hq
  change p.map g = _ at hpI
  change q.map g = _ at hqI
  have hiVS : ∀ x∈vs (base++[p,q]), ∀ y∈vs (base++[p,q]), g x=g y→x=y := by
    simpa [F₂,List.append_assoc] using hi
  have hiFlat : ∀ x∈(base++[p,q]).flatten, ∀ y∈(base++[p,q]).flatten,
      g x=g y→x=y := by
    intro x hx y hy h
    exact hiVS x ((mem_dedup _ _).mpr hx) y ((mem_dedup _ _).mpr hy) h
  have hiSmall : ∀ x∈(base++[p]).flatten, ∀ y∈(base++[p]).flatten,
      g x=g y→x=y := by
    intro x hx y hy h
    apply hiFlat x _ y _ h
    · obtain ⟨r,hr,hx⟩ := List.mem_flatten.mp hx
      exact List.mem_flatten.mpr ⟨r,by simpa only [List.mem_append,
        List.mem_cons,List.not_mem_nil,or_false] using
          (show r∈base ∨ r=p ∨ r=q from
            (show r∈base ∨ r=p by simpa using hr).imp_right Or.inl),hx⟩
    · obtain ⟨r,hr,hy⟩ := List.mem_flatten.mp hy
      exact List.mem_flatten.mpr ⟨r,by simpa only [List.mem_append,
        List.mem_cons,List.not_mem_nil,or_false] using
          (show r∈base ∨ r=p ∨ r=q from
            (show r∈base ∨ r=p by simpa using hr).imp_right Or.inl),hy⟩
  have hbaseMap : base.map (·.map g)=base.map (·.map f) := by
    apply List.map_congr_left
    intro r hr
    apply List.map_congr_left
    intro x hx
    apply hold
    unfold vs
    exact (mem_dedup _ _).mpr (List.mem_flatten.mpr ⟨r,hr,hx⟩)
  have hLarge : FacialRules G.Adj ((base++[p,q]).map (·.map g)) := by
    simpa only [List.map_append,List.map_cons,List.map_nil,hbaseMap,hpI,hqI] using hRules
  have hSmall : FacialRules G.Adj ((base++[p]).map (·.map g)) := by
    apply rules_prefix G.Adj ((base++[p]).map (·.map g)) [q.map g]
    simpa [List.append_assoc] using hLarge
  have hs : ∀ a b, G.Adj a b→G.Adj b a := fun _ _ h => G.symm h
  have he := mapped_edges_preserved (base++[p,q]) g G.Adj hs hLarge
  apply verified_choices_to_mathlib G p q hp (full_gate_reflect _ _ _ hs hd hiSmall hSmall)
    hq (full_gate_reflect _ _ _ hs hd hiFlat hLarge) g _ he
  intro a ha b hb h
  obtain ⟨x,hax⟩ := ha
  obtain ⟨y,hby⟩ := hb
  exact hiFlat a (chart_vertex_mem _ _ _ hax).1 b (chart_vertex_mem _ _ _ hby).1 h

#print axioms normalized_abstract_rings_to_cycle
end ChartGates
namespace ChartGates
universe u
variable {V : Type u} [BEq V] [LawfulBEq V]

theorem proper_has_no_third (P Q : List V) (a b c : V)
    (hap : a∈P) (hbp : b∈P) (hcp : c∈P)
    (haq : a∈Q) (hbq : b∈Q) (hcq : c∈Q)
    (hab : a≠b) (hac : a≠c) (hbc : b≠c)
    (hp : ProperFaces P Q) : False := by
  have ma : a ∈ P.filter (fun x => Q.contains x) :=
    List.mem_filter.mpr ⟨hap,List.contains_iff_mem.mpr haq⟩
  have mb : b ∈ P.filter (fun x => Q.contains x) :=
    List.mem_filter.mpr ⟨hbp,List.contains_iff_mem.mpr hbq⟩
  have mc : c ∈ P.filter (fun x => Q.contains x) :=
    List.mem_filter.mpr ⟨hcp,List.contains_iff_mem.mpr hcq⟩
  unfold ProperFaces at hp
  generalize h : P.filter (fun x => Q.contains x) = L at hp ma mb mc
  cases L with
  | nil => simp at ma
  | cons x xs =>
    cases xs with
    | nil =>
      have ha : a=x := by simpa using ma
      have hb : b=x := by simpa using mb
      exact hab (ha.trans hb.symm)
    | cons y ys =>
      cases ys with
      | nil =>
        simp only [List.mem_cons,List.not_mem_nil,or_false] at ma mb mc
        rcases ma with ha|ha <;> rcases mb with hb|hb <;> rcases mc with hc|hc
        all_goals first | exact hab (ha.trans hb.symm) | exact hac (ha.trans hc.symm) |
          exact hbc (hb.trans hc.symm)
      | cons z zs => exact hp

theorem finFour_cases (i : Fin 4) : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega

theorem no_interior_from_proper (B : List V) (a b : V) (v : Fin 4→V)
    (ha : a∈B) (hb : b∈B) (hab : a≠b)
    (hn : [a,v 0,v 1,v 2,v 3,b].Nodup)
    (hr : ProperFaces B [a,v 0,v 1,v 2,v 3,b]) :
    ∀ i, v i ∉ B := by
  intro i hi
  have hv : v i ∈ [a,v 0,v 1,v 2,v 3,b] := by
    rcases finFour_cases i with rfl|rfl|rfl|rfl <;> simp
  have hva : a≠v i := by
    rcases finFour_cases i with rfl|rfl|rfl|rfl <;>
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn
    · exact hn.1.1
    · exact hn.1.2.1
    · exact hn.1.2.2.1
    · exact hn.1.2.2.2.1
  have hvb : b≠v i := by
    rcases finFour_cases i with rfl|rfl|rfl|rfl <;>
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn
    · exact fun he => hn.2.1.2.2.2 he.symm
    · exact fun he => hn.2.2.1.2.2 he.symm
    · exact fun he => hn.2.2.2.1.2 he.symm
    · exact fun he => hn.2.2.2.2.1 he.symm
  exact proper_has_no_third B _ a b (v i) ha hb hi (by simp) (by simp) hv hab hva hvb hr

theorem four_inj_of_ring_nodup (a b : V) (v : Fin 4→V)
    (h : [a,v 0,v 1,v 2,v 3,b].Nodup) :
    ∀ i j, v i=v j → i=j := by
  intro i j hEq
  rcases finFour_cases i with rfl|rfl|rfl|rfl <;>
    rcases finFour_cases j with rfl|rfl|rfl|rfl <;>
    simp_all [List.nodup_cons]

#print axioms four_inj_of_ring_nodup
#print axioms no_interior_from_proper
end ChartGates
namespace ChartGates
open OppositeHexAtlas
universe u
variable {V : Type u} [BEq V] [LawfulBEq V]

theorem five_facial_rings_to_cycle (G : SimpleGraph V)
    (f : Nat→V) (v w : Fin 4→V)
    (hf : ∀ x∈vs base, ∀ y∈vs base, f x=f y → x=y)
    (hd : DegreeAtMostThree G.Adj)
    (hRules : FacialRules G.Adj ((base.map (·.map f)) ++
      [[f 4,v 0,v 1,v 2,v 3,f 5],[f 5,w 0,w 1,w 2,w 3,f 6]])) :
    ∃ u, ∃ c : G.Walk u u, c.IsCycle ∧
      (c.length=4 ∨ c.length=8 ∨ c.length=16) := by
  let B := base.head!.map f
  let p := [f 4,v 0,v 1,v 2,v 3,f 5]
  let q := [f 5,w 0,w 1,w 2,w 3,f 6]
  have hp : ProperFaces B p := by
    have hh := hRules.proper
    change (B :: ([f 0,f 2,f 7,f 8,f 9,f 3] ::
        [f 0,f 3,f 10,f 11,f 12,f 1] :: [p,q])).Pairwise ProperFaces at hh
    exact (List.pairwise_cons.mp hh).1 p (by simp)
  have hq : ProperFaces B q := by
    have hh := hRules.proper
    change (B :: ([f 0,f 2,f 7,f 8,f 9,f 3] ::
        [f 0,f 3,f 10,f 11,f 12,f 1] :: [p,q])).Pairwise ProperFaces at hh
    exact (List.pairwise_cons.mp hh).1 q (by simp)
  have h₄ : f 4∈B := List.mem_map.mpr ⟨4,by decide,rfl⟩
  have h₅ : f 5∈B := List.mem_map.mpr ⟨5,by decide,rfl⟩
  have h₆ : f 6∈B := List.mem_map.mpr ⟨6,by decide,rfl⟩
  have hn₁ := (hRules.rings p (by simp [p])).2
  have hn₂ := (hRules.rings q (by simp [q])).2
  have h45 : f 4 ≠ f 5 := fun he => (by decide : (4:Nat)≠5)
    (hf 4 (by decide) 5 (by decide) he)
  have h56 : f 5 ≠ f 6 := fun he => (by decide : (5:Nat)≠6)
    (hf 5 (by decide) 6 (by decide) he)
  have no₁ := no_interior_from_proper B (f 4) (f 5) v h₄ h₅ h45 hn₁ hp
  have no₂ := no_interior_from_proper B (f 5) (f 6) w h₅ h₆ h56 hn₂ hq
  apply normalized_abstract_rings_to_cycle G f v w hf
    (four_inj_of_ring_nodup _ _ _ hn₁) (four_inj_of_ring_nodup _ _ _ hn₂) _ _ hd hRules
  · intro x hx i he
    exact no₁ i (List.mem_map.mpr ⟨x,hx,he⟩)
  · intro x hx i he
    exact no₂ i (List.mem_map.mpr ⟨x,hx,he⟩)

#print axioms five_facial_rings_to_cycle
end ChartGates
