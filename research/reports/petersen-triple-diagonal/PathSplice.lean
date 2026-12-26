import Lean

namespace PathSplice

variable {V : Type u}

def walk (E : V → V → Prop) (a : V) : List V → Prop
  | [] => True
  | b :: xs => E a b ∧ walk E b xs

def expand (g : V → V → List V) (a : V) : List V → List V
  | [] => []
  | b :: xs => g a b ++ b :: expand g b xs

def inserted (g : V → V → List V) (a : V) : List V → List V
  | [] => []
  | b :: xs => g a b ++ inserted g b xs

theorem walk_glue {E : V → V → Prop} (is : List V) {a b : V} {xs : List V}
    (h : walk E a (is ++ [b])) (ht : walk E b xs) :
    walk E a (is ++ b :: xs) := by
  induction is generalizing a with
  | nil => exact ⟨h.1, ht⟩
  | cons c cs ih => exact ⟨h.1, ih h.2⟩

theorem walk_expand {E F : V → V → Prop} {g : V → V → List V} {a : V} {xs : List V}
    (h : walk E a xs) (hg : ∀ p q, E p q → walk F p (g p q ++ [q])) :
    walk F a (expand g a xs) := by
  induction xs generalizing a with
  | nil => trivial
  | cons b xs ih => exact walk_glue (g a b) (hg a b h.1) (ih h.2)

theorem expand_perm (g : V → V → List V) (a : V) (xs : List V) :
    (expand g a xs).Perm (xs ++ inserted g a xs) := by
  induction xs generalizing a with
  | nil => simp [expand, inserted]
  | cons b xs ih =>
    change (g a b ++ b :: expand g b xs).Perm (b :: (xs ++ (g a b ++ inserted g b xs)))
    apply (((ih b).cons b).append_left (g a b)).trans
    apply (List.perm_append_comm :
      (g a b ++ b :: (xs ++ inserted g b xs)).Perm
        ((b :: (xs ++ inserted g b xs)) ++ g a b)).trans
    change (b :: ((xs ++ inserted g b xs) ++ g a b)).Perm _
    rw [List.append_assoc]
    exact ((List.perm_append_comm).append_left xs).cons b

theorem expand_last (g : V → V → List V) (a : V) (xs : List V) :
    (a :: expand g a xs).getLast? = (a :: xs).getLast? := by
  induction xs generalizing a with
  | nil => rfl
  | cons b xs ih =>
    change ((a :: g a b) ++ (b :: expand g b xs)).getLast? = (a :: b :: xs).getLast?
    rw [List.getLast?_append, ih b, List.getLast?_cons_cons]
    simp [List.getLast?_cons]

theorem splice {E F : V → V → Prop} {g : V → V → List V} {a : V} {xs all : List V}
    (h : walk E a xs) (hg : ∀ p q, E p q → walk F p (g p q ++ [q]))
    (hc : ((a :: xs) ++ inserted g a xs).Perm all) (hn : all.Nodup) :
    walk F a (expand g a xs) ∧
      (a :: expand g a xs).Nodup ∧
      (a :: expand g a xs).Perm all ∧
      (a :: expand g a xs).getLast? = (a :: xs).getLast? := by
  have hp : (a :: expand g a xs).Perm all := ((expand_perm g a xs).cons a).trans hc
  exact ⟨walk_expand h hg, hp.nodup_iff.mpr hn, hp, expand_last g a xs⟩

def edges (a : V) : List V → List (V × V)
  | [] => []
  | b :: xs => (a, b) :: edges b xs

def sharedFree (as bs : List V) : Prop :=
  ∀ x ∈ as, x ∉ bs

theorem walk_expand_used {F : V → V → Prop} {g : V → V → List V} {a : V} {xs : List V}
    (hg : ∀ e ∈ edges a xs, walk F e.1 (g e.1 e.2 ++ [e.2])) :
    walk F a (expand g a xs) := by
  induction xs generalizing a with
  | nil => trivial
  | cons b xs ih =>
    exact walk_glue (g a b) (hg (a,b) (by simp [edges]))
      (ih fun e he => hg e (by simp [edges, he]))

theorem mem_inserted {g : V → V → List V} {a x : V} {xs : List V} :
    x ∈ inserted g a xs ↔ ∃ e ∈ edges a xs, x ∈ g e.1 e.2 := by
  induction xs generalizing a with
  | nil => simp [inserted, edges]
  | cons b xs ih =>
    simp only [inserted, edges, List.mem_append, ih, List.mem_cons]
    constructor
    · rintro (hx | ⟨e, he, hx⟩)
      · exact ⟨(a,b), Or.inl rfl, hx⟩
      · exact ⟨e, Or.inr he, hx⟩
    · rintro ⟨e, rfl | he, hx⟩
      · exact Or.inl hx
      · exact Or.inr ⟨e, he, hx⟩

theorem inserted_nodup {g : V → V → List V} {a : V} {xs : List V}
    (hn : ∀ e ∈ edges a xs, (g e.1 e.2).Nodup)
    (hd : (edges a xs).Pairwise (fun e f => sharedFree (g e.1 e.2) (g f.1 f.2))) :
    (inserted g a xs).Nodup := by
  induction xs generalizing a with
  | nil => simp [inserted]
  | cons b xs ih =>
    unfold edges at hd
    rw [List.pairwise_cons] at hd
    apply List.nodup_append.mpr
    refine ⟨hn (a,b) (by simp [edges]), ih (fun e he => hn e (by simp [edges, he])) hd.2, ?_⟩
    intro x hx y hy eq
    subst y
    obtain ⟨e, he, hx'⟩ := mem_inserted.mp hy
    exact hd.1 e he x hx hx'

theorem splice_cover {F : V → V → Prop} {g : V → V → List V} {a : V} {xs all : List V}
    (hg : ∀ e ∈ edges a xs, walk F e.1 (g e.1 e.2 ++ [e.2]))
    (ho : (a :: xs).Nodup)
    (hn : ∀ e ∈ edges a xs, (g e.1 e.2).Nodup)
    (hd : (edges a xs).Pairwise (fun e f => sharedFree (g e.1 e.2) (g f.1 f.2)))
    (hf : ∀ e ∈ edges a xs, sharedFree (a :: xs) (g e.1 e.2))
    (ha : all.Nodup)
    (hc : ∀ v, v ∈ all ↔ v ∈ a :: xs ∨ ∃ e ∈ edges a xs, v ∈ g e.1 e.2) :
    walk F a (expand g a xs) ∧
      (a :: expand g a xs).Nodup ∧
      (a :: expand g a xs).Perm all ∧
      (a :: expand g a xs).getLast? = (a :: xs).getLast? := by
  have hj : ((a :: xs) ++ inserted g a xs).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨ho, inserted_nodup hn hd, ?_⟩
    intro x hx y hy eq
    subst y
    obtain ⟨e, he, hx'⟩ := mem_inserted.mp hy
    exact hf e he x hx hx'
  have hp : ((a :: xs) ++ inserted g a xs).Perm all := by
    apply (List.perm_ext_iff_of_nodup hj ha).mpr
    intro v
    rw [List.mem_append, mem_inserted, hc]
  have he := ((expand_perm g a xs).cons a).trans hp
  exact ⟨walk_expand_used hg, he.nodup_iff.mpr ha, he, expand_last g a xs⟩

end PathSplice

#print axioms PathSplice.walk_expand
#print axioms PathSplice.expand_perm
#print axioms PathSplice.expand_last
#print axioms PathSplice.splice

#print axioms PathSplice.splice_cover
