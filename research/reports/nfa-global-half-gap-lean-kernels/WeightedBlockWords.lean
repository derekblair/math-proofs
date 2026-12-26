import PumpMonoid
import WordRuns

namespace WeightedBlockWords
open GlobalGapWords GlobalGapPump
variable {A M : Type*} [Monoid M]

def tag (f : A → M) (w : List A) : M := (w.map f).prod

@[simp] theorem tag_append (f : A → M) (u v : List A) :
    tag f (u++v)=tag f u*tag f v := by simp [tag]

@[simp] theorem tag_repeated (f : A → M) (b : List A) (i : ℕ) :
    tag f (repeated b i)=(tag f b)^i := by
  induction i with
  | zero => simp [tag,repeated]
  | succ i ih => rw [repeated,tag_append,ih,pow_succ]

/-- Exponents are stored minus one: each actual exponent is positive. -/
def block (b : List A) (i : ℕ) := repeated b (i+1)

def front (b v : List A) (xs : List ℕ) : List A :=
  xs.flatMap fun x => block b x ++ v

def back (b v : List A) (xs : List ℕ) : List A :=
  xs.flatMap fun x => v ++ block b x

def chain (b v : List A) : List ℕ → List A
  | [] => []
  | x::xs => block b x ++ back b v xs

def buffered (l b v r : List A) (xs : List ℕ) : List A :=
  l ++ chain b v xs ++ r

theorem tag_front (f : A → M) (b v : List A) (xs : List ℕ)
    (he : tag f b*tag f b=tag f b) :
    tag f (front b v xs)=(tag f b*tag f v)^xs.length := by
  induction xs with
  | nil => simp [front,tag]
  | cons x xs ih =>
    simp only [front,List.flatMap_cons,tag_append,block,tag_repeated,List.length_cons]
    have h := ih
    unfold front block at h
    rw [h,positive_pow _ he,pow_succ']

theorem tag_back (f : A → M) (b v : List A) (xs : List ℕ)
    (he : tag f b*tag f b=tag f b) :
    tag f (back b v xs)=(tag f v*tag f b)^xs.length := by
  induction xs with
  | nil => simp [back,tag]
  | cons x xs ih =>
    simp only [back,List.flatMap_cons,tag_append,block,tag_repeated,List.length_cons]
    have h := ih
    unfold back block at h
    rw [h,positive_pow _ he,pow_succ']

theorem buffered_tag (f : A → M) (l b v r : List A) (x : ℕ) (xs : List ℕ)
    (he : tag f b*tag f b=tag f b)
    (hve : tag f v*tag f b=tag f v)
    (hle : tag f l*tag f b=tag f l)
    (hlv : tag f l*tag f v=tag f l) :
    tag f (buffered l b v r (x::xs))=tag f l*tag f b*tag f r := by
  simp only [buffered,chain,tag_append,block,tag_repeated,tag_back _ _ _ _ he]
  rw [positive_pow _ he,← mul_assoc]
  exact total_support _ _ _ _ hve hle hlv xs.length

def totalExponent (xs : List ℕ) : ℕ := (xs.map (·+1)).sum

theorem length_back (b v : List A) (xs : List ℕ) :
    (back b v xs).length=xs.length*v.length + totalExponent xs*b.length := by
  induction xs with
  | nil => simp [back,totalExponent]
  | cons x xs ih =>
    simp only [back,List.flatMap_cons,List.length_append,block,length_repeated,List.length_cons,
      totalExponent,List.map_cons,List.sum_cons]
    unfold back block totalExponent at ih
    simp only [ih,Nat.add_mul]
    omega

theorem buffered_length (l b v r : List A) (xs : List ℕ) :
    (buffered l b v r xs).length =
      l.length + (xs.length-1)*v.length + totalExponent xs*b.length + r.length := by
  cases xs with
  | nil => simp [buffered,chain,totalExponent]
  | cons x xs =>
    simp only [buffered,chain,List.length_append,block,length_back,length_repeated,
      List.length_cons,Nat.add_sub_cancel,totalExponent,List.map_cons,List.sum_cons,Nat.add_mul]
    omega

/-- An arbitrary nonempty marking, encoded by the runs of unmarked exponents
before, between and after its selected indices. -/
structure Marking where
  before : List ℕ
  first : ℕ
  rest : List (List ℕ × ℕ)
  after : List ℕ

def Marking.profile (m : Marking) : List ℕ :=
  m.before ++ (m.first :: m.rest.flatMap (fun q => q.1 ++ [q.2]) ++ m.after)

def Marking.pieces (m : Marking) (l b v r : List A) : List (List A) :=
  (l ++ front b v m.before) :: block b m.first ::
    (m.rest.flatMap (fun q => [back b v q.1 ++ v,block b q.2]) ++ [back b v m.after ++ r])

theorem front_back_split (b v : List A) (xs ys : List ℕ) (x : ℕ) :
    chain b v (xs ++ (x::ys)) = (front b v xs ++ block b x) ++ back b v ys := by
  induction xs with
  | nil => simp [front,chain]
  | cons a xs ih =>
    cases xs with
    | nil => simp [front,chain,back,List.append_assoc]
    | cons c cs =>
      simp only [List.cons_append,chain,back,List.flatMap_cons] at ih ⊢
      simp only [front,List.flatMap_cons,List.append_assoc] at ih ⊢
      rw [← ih]

theorem rest_flatten (b v r : List A) (rs : List (List ℕ × ℕ)) (aft : List ℕ) :
    ((rs.flatMap (fun q => [back b v q.1 ++ v,block b q.2]) ++
      [back b v aft ++ r]).flatten) =
      back b v (rs.flatMap (fun q => q.1 ++ [q.2]) ++ aft) ++ r := by
  induction rs with
  | nil => simp
  | cons q rs ih =>
    simp only [List.flatMap_cons,List.cons_append,List.flatten_cons,List.append_assoc,List.nil_append]
    rw [ih]
    simp [back,List.flatMap_append,List.append_assoc]

theorem Marking.flatten_pieces (m : Marking) (l b v r : List A) :
    (m.pieces l b v r).flatten = buffered l b v r m.profile := by
  simp only [Marking.pieces,Marking.profile,List.flatten_cons,rest_flatten,buffered,List.cons_append]
  rw [front_back_split]
  simp [List.append_assoc]

def Marking.tagPattern (m : Marking) (L e V R : M) : List M :=
  L :: e :: (m.rest.flatMap (fun _ => [V,e]) ++ [R])

theorem Marking.pieces_tags (m : Marking) (f : A → M) (l b v r : List A)
    (hee : tag f b*tag f b=tag f b)
    (hvv : tag f v*tag f v=tag f v)
    (hev : tag f b*tag f v=tag f v)
    (hve : tag f v*tag f b=tag f v)
    (hlv : tag f l*tag f v=tag f l)
    (hvr : tag f v*tag f r=tag f r) :
    (m.pieces l b v r).map (tag f) =
      m.tagPattern (tag f l) (tag f b) (tag f v) (tag f r) := by
  have hf : ∀ x, tag f (block b x) = tag f b := by
    intro x
    simp only [block,tag_repeated,positive_pow _ hee]
  have hg : ∀ xs, tag f (back b v xs ++ v) = tag f v := by
    intro xs
    rw [tag_append,tag_back _ _ _ _ hee,hve,right_context _ _ hvv]
  simp only [Marking.pieces, Marking.tagPattern,List.map_cons,List.map_nil,List.map_append,tag_append,
    tag_front _ _ _ _ hee, tag_back _ _ _ _ hee, hf, hev, hve,
    left_context _ _ hlv,right_context _ _ hvr]
  suffices h : (m.rest.flatMap (fun q => [back b v q.1 ++ v,block b q.2])).map (tag f) =
      m.rest.flatMap (fun _ => [tag f v,tag f b]) by rw [h]
  induction m.rest with
  | nil => rfl
  | cons q qs ih =>
    simp only [List.flatMap_cons,List.map_append,List.map_cons,List.map_nil,hg,hf,ih]

def unmarked (xs : List ℕ) : List (ℕ × Bool) := xs.map fun x => (x,false)

def Marking.annotated (m : Marking) : List (ℕ × Bool) :=
  unmarked m.before ++ ((m.first,true) ::
    (m.rest.flatMap (fun q => unmarked q.1 ++ [(q.2,true)]) ++ unmarked m.after))

private theorem annotated_unmarked (P : List (ℕ × Bool))
    (h : ¬ ∃ k, (k,true) ∈ P) : unmarked (P.map Prod.fst) = P := by
  induction P with
  | nil => rfl
  | cons q P ih =>
    obtain ⟨k,b⟩ := q
    cases b
    · simp only [List.map_cons,unmarked]
      have h' : ¬ ∃ k, (k,true) ∈ P := by
        rintro ⟨k,hk⟩
        exact h ⟨k,List.mem_cons_of_mem _ hk⟩
      exact congrArg ((k,false) :: ·) (ih h')
    · exact False.elim (h ⟨k,List.mem_cons_self⟩)

/-- Every block profile with any nonempty subset of indices annotated
true is represented exactly, with original order and values intact. -/
theorem Marking.of_annotated (P : List (ℕ × Bool)) (h : ∃ k, (k,true) ∈ P) :
    ∃ m : Marking, m.annotated = P := by
  induction P with
  | nil => simp at h
  | cons q P ih =>
    obtain ⟨k,b⟩ := q
    cases b
    · have h' : ∃ j, (j,true) ∈ P := by simpa using h
      obtain ⟨m,hm⟩ := ih h'
      refine ⟨{m with before := k::m.before},?_⟩
      simpa only [Marking.annotated,unmarked,List.map_cons,List.cons_append] using
        congrArg ((k,false) :: ·) hm
    · by_cases hp : ∃ j, (j,true) ∈ P
      · obtain ⟨m,hm⟩ := ih hp
        refine ⟨⟨[],k,(m.before,m.first)::m.rest,m.after⟩,?_⟩
        simpa only [Marking.annotated,unmarked,List.map_nil,List.nil_append,
          List.flatMap_cons,List.append_assoc,List.singleton_append,List.cons_append] using
          congrArg ((k,true) :: ·) hm
      · exact ⟨⟨[],k,[],P.map Prod.fst⟩,by
          simp only [Marking.annotated,unmarked,List.map_nil,List.nil_append,List.flatMap_nil]
          exact congrArg ((k,true) :: ·) (annotated_unmarked P hp)⟩

theorem Marking.annotated_profile (m : Marking) :
    m.annotated.map Prod.fst = m.profile := by
  have h : ∀ xs : List ℕ, (unmarked xs).map Prod.fst=xs := by
    intro xs
    induction xs with
    | nil => rfl
    | cons _ _ ih => exact congrArg (_ :: ·) ih
  simp only [Marking.annotated,Marking.profile,List.map_append,List.map_cons,h]
  congr 3
  induction m.rest with
  | nil => rfl
  | cons q qs ih => simp only [List.flatMap_cons,List.map_append,h,List.map_cons,List.map_nil,ih]

theorem Marking.annotated_num_marked (m : Marking) :
    (m.annotated.filter Prod.snd).length = m.rest.length+1 := by
  have h : ∀ xs : List ℕ, (unmarked xs).filter Prod.snd=[] := by
    intro xs
    induction xs with
    | nil => rfl
    | cons _ _ ih => exact ih
  simp only [Marking.annotated,List.filter_append,List.filter_cons,h,List.nil_append,
    List.append_nil,ite_true,List.length_cons]
  congr 1
  induction m.rest with
  | nil => rfl
  | cons q qs ih =>
    simp only [List.flatMap_cons,List.filter_append,h,List.nil_append,List.filter_cons,
      List.filter_nil,ite_true,List.cons_append,List.nil_append,List.length_cons,ih]

#print axioms Marking.annotated_profile
#print axioms Marking.annotated_num_marked
#print axioms Marking.of_annotated
#print axioms buffered_tag
#print axioms buffered_length
#print axioms Marking.flatten_pieces
#print axioms Marking.pieces_tags
end WeightedBlockWords
