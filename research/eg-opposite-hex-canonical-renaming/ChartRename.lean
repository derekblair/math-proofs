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
