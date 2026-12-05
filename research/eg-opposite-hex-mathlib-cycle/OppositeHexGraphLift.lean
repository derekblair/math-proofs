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
