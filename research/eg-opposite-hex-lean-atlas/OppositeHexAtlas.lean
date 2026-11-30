import Init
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
