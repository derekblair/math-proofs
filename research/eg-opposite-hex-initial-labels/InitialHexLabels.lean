import Init.Omega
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

end OppositeHexAtlas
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

theorem common_only (P Q : List V) (a b : V)
    (hap : a∈P) (hbp : b∈P) (haq : a∈Q) (hbq : b∈Q)
    (hab : a≠b) (hr : ProperFaces P Q) :
    ∀ x, x∈P → x∈Q → x=a ∨ x=b := by
  intro x hx hy
  by_cases h : x=a ∨ x=b
  · exact h
  · exact False.elim (proper_has_no_third P Q a b x hap hbp hx haq hbq hy
      hab (fun he => h (.inl he.symm)) (fun he => h (.inr he.symm)) hr)

theorem getD_mem_bounded (T : List V) (d : V) (i : Nat) (hi : i<T.length) :
    T.getD i d ∈ T := by
  induction T generalizing i with
  | nil => simp at hi
  | cons a T ih =>
    cases i with
    | zero => simp
    | succ i =>
      rw [List.getD_cons_succ]
      exact List.mem_cons_of_mem _ (ih i (by simpa using hi))

theorem getD_inj_bounded (T : List V) (d : V) (hn : T.Nodup)
    (a b : Nat) (ha : a<T.length) (hb : b<T.length)
    (h : T.getD a d=T.getD b d) : a=b := by
  induction T generalizing a b with
  | nil => simp at ha
  | cons e T ih =>
    obtain ⟨hne,hnd⟩ := List.nodup_cons.mp hn
    cases a with
    | zero =>
      cases b with
      | zero => rfl
      | succ b =>
        rw [List.getD_cons_zero,List.getD_cons_succ] at h
        exact False.elim (hne (h ▸ getD_mem_bounded T d b (by simpa using hb)))
    | succ a =>
      cases b with
      | zero =>
        rw [List.getD_cons_succ,List.getD_cons_zero] at h
        exact False.elim (hne (h ▸ getD_mem_bounded T d a (by simpa using ha)))
      | succ b =>
        rw [List.getD_cons_succ,List.getD_cons_succ] at h
        exact congrArg Nat.succ (ih hnd a b (by simpa using ha) (by simpa using hb) h)

theorem initial_hex_labels (R : V→V→Prop) (hs : ∀ a b, R a b→R b a)
    (hd : DegreeAtMostThree R)
    (o a b d e c₄ c₅ c₆ l₁ l₂ l₃ r₁ r₂ r₃ : V) (rest : List (List V))
    (hr : FacialRules R
      ([o,a,c₄,c₅,c₆,b] :: [o,b,l₁,l₂,l₃,d] :: [o,e,r₁,r₂,r₃,a] :: rest)) :
    ∃ f : Nat→V,
      (∀ x∈vs base, ∀ y∈vs base, f x=f y→x=y) ∧
      base.map (·.map f) = [[o,a,c₄,c₅,c₆,b],[o,b,l₁,l₂,l₃,d],[o,e,r₁,r₂,r₃,a]]
      ∧ f 4=c₄ ∧ f 5=c₅ ∧ f 6=c₆ := by
  let C := [o,a,c₄,c₅,c₆,b]
  let L := [o,b,l₁,l₂,l₃,d]
  let U := [o,e,r₁,r₂,r₃,a]
  have hc : C.Nodup := (hr.rings C (by simp [C])).2
  have hl : L.Nodup := (hr.rings L (by simp [L])).2
  have hu : U.Nodup := (hr.rings U (by simp [U])).2
  have rules := hr.proper
  have hCL : ProperFaces C L := (List.pairwise_cons.mp rules).1 _ (by simp [L])
  have hCU : ProperFaces C U := (List.pairwise_cons.mp rules).1 _ (by simp [U])
  have hLU : ProperFaces L U :=
    (List.pairwise_cons.mp (List.pairwise_cons.mp rules).2).1 _ (by simp [U])
  have hoa : o≠a := (List.nodup_cons.mp hc).1 ∘ (fun he => by simp [he,C])
  have hob : o≠b := (List.nodup_cons.mp hc).1 ∘ (fun he => by simp [he,C])
  have hab : a≠b := (List.nodup_cons.mp (List.nodup_cons.mp hc).2).1 ∘
    (fun he => by simp [he,C])
  have hod : o≠d := (List.nodup_cons.mp hl).1 ∘ (fun he => by simp [he,L])
  have hbd : b≠d := (List.nodup_cons.mp (List.nodup_cons.mp hl).2).1 ∘
    (fun he => by simp [he,L])
  have hoe : o≠e := (List.nodup_cons.mp hu).1 ∘ (fun he => by simp [he,U])
  have hea : e≠a := (List.nodup_cons.mp (List.nodup_cons.mp hu).2).1 ∘
    (fun he => by simp [he,U])
  have commonCL : ∀ x, x∈C → x∈L → x=o∨x=b :=
    common_only C L o b (by simp [C]) (by simp [C]) (by simp [L]) (by simp [L]) hob hCL
  have commonCU : ∀ x, x∈C → x∈U → x=o∨x=a :=
    common_only C U o a (by simp [C]) (by simp [C]) (by simp [U]) (by simp [U]) hoa hCU
  have hda : d≠a := by
    intro h
    rcases commonCL d (by simp [h,C]) (by simp [L]) with hh | hh
    · exact hod hh.symm
    · exact hbd hh.symm
  have heb : e≠b := by
    intro h
    rcases commonCU e (by simp [h,C]) (by simp [U]) with hh | hh
    · exact hoe hh.symm
    · exact hea hh
  have hadj : R o a := hr.adjacency C (by simp [C]) o a (by simp [C,rawPairs])
  have hadjb : R o b := hs _ _ (hr.adjacency C (by simp [C]) b o (by simp [C,rawPairs]))
  have hadjd : R o d := hs _ _ (hr.adjacency L (by simp [L]) d o (by simp [L,rawPairs]))
  have hadje : R o e := hr.adjacency U (by simp [U]) o e (by simp [U,rawPairs])
  have hde : d=e := by
    by_cases h : d=e
    · exact h
    · have hnd : [a,b,d,e].Nodup := by
        simp [List.nodup_cons,hab,Ne.symm hda,Ne.symm hea,hbd,Ne.symm heb,h]
      have hbad := hd o [a,b,d,e] hnd (by
        intro x hx
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
        rcases hx with rfl|rfl|rfl|rfl <;> assumption)
      change 4 ≤ 3 at hbad
      omega
  have commonLU : ∀ x, x∈L → x∈U → x=o∨x=d :=
    common_only L U o d (by simp [L]) (by simp [L]) (by simp [U])
      (by simp [U,hde]) hod hLU
  let ln := [l₁,l₂,l₃,d]
  let rn := [r₁,r₂,r₃]
  have hln : ln.Nodup := (List.nodup_cons.mp (List.nodup_cons.mp hl).2).2
  have hrn : rn.Nodup :=
    (List.nodup_append.mp (show (rn++[a]).Nodup from
      (List.nodup_cons.mp (List.nodup_cons.mp hu).2).2)).1
  have inL : ∀ x∈ln, x∈L := fun x hx =>
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)
  have inU : ∀ x∈rn, x∈U := fun x hx =>
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append.mpr (.inl hx)))
  have noL0 : ∀ x∈ln, x≠o := by
    intro x hx h; subst x; exact (List.nodup_cons.mp hl).1 (List.mem_cons_of_mem _ hx)
  have noL2 : ∀ x∈ln, x≠b := by
    intro x hx h; subst x; exact (List.nodup_cons.mp (List.nodup_cons.mp hl).2).1 hx
  have noU0 : ∀ x∈rn, x≠o := by
    intro x hx h; subst x
    exact (List.nodup_cons.mp hu).1 (List.mem_cons_of_mem _ (List.mem_append.mpr (.inl hx)))
  have noU3 : ∀ x∈rn, x≠d := by
    intro x hx h
    rw [hde] at h
    subst x
    exact (List.nodup_cons.mp (List.nodup_cons.mp hu).2).1 (List.mem_append.mpr (.inl hx))
  have noU1 : ∀ x∈rn, x≠a := by
    intro x hx h
    have hh := (List.nodup_append.mp (show (rn++[a]).Nodup from
      (List.nodup_cons.mp (List.nodup_cons.mp hu).2).2)).2.2
    exact hh x hx a (by simp) h
  have hCLn : (C++ln).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨hc,hln,?_⟩
    intro x hx y hy h
    subst x
    rcases commonCL y hx (inL y hy) with hh | hh
    · exact noL0 y hy hh
    · exact noL2 y hy hh
  have hall : ((C++ln)++rn).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨hCLn,hrn,?_⟩
    intro x hx y hy he
    subst x
    rcases List.mem_append.mp hx with hx | hx
    · rcases commonCU y hx (inU y hy) with hh | hh
      · exact noU0 y hy hh
      · exact noU1 y hy hh
    · rcases commonLU y (inL y hx) (inU y hy) with hh | hh
      · exact noU0 y hy hh
      · exact noU3 y hy hh
  let T := [o,a,b,d,c₄,c₅,c₆,l₁,l₂,l₃,r₁,r₂,r₃]
  have p₁ : C.Perm [o,a,b,c₄,c₅,c₆] :=
    (List.perm_append_singleton b [c₄,c₅,c₆]).cons a |>.cons o
  have pm : ((C++ln)++rn).Perm T := by
    have hA := (p₁.append_right ln).append_right rn
    apply hA.trans
    exact ((List.perm_append_singleton d [c₄,c₅,c₆,l₁,l₂,l₃]).append_right
      [r₁,r₂,r₃]).cons b |>.cons a |>.cons o
  have hnT := pm.nodup hall
  let f : Nat→V := fun i => T.getD i o
  have hbnd : ∀ x∈vs base, x<13 := by
    intro x hx
    have h := (mem_dedup _ _).mp hx
    change x ∈ [0,1,4,5,6,2,0,2,7,8,9,3,0,3,10,11,12,1] at h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    omega
  refine ⟨f,?_,?_,rfl,rfl,rfl⟩
  · intro x hx y hy he
    exact getD_inj_bounded T o hnT x y (hbnd x hx) (hbnd y hy) he
  · change [C,L,[o,d,r₁,r₂,r₃,a]] = [C,L,U]
    rw [hde]
#print axioms initial_hex_labels
end ChartGates
