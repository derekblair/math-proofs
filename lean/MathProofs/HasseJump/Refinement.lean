import MathProofs.HasseJump.Contraction

/-! # Stable refinement by principal downsets -/
namespace HasseJump.Refinement
open Relation Finset HasseTreedepth
variable {V : Type} (p : V → V → Bool)

def splitAtTest (w : List V) (a : V) :=
  w.filter (p a) ++ w.filter (fun x => !p a x)

theorem perm (l w : List V) : (l.foldl (splitAtTest p) w).Perm w := by
  induction l generalizing w with
  | nil => exact .refl _
  | cons a l ih => exact (ih _).trans (List.filter_append_perm _ _)

/-- The most recent distinguishing test decides. -/
def Before (R : V → V → Prop) : List V → V → V → Prop
  | [], x, y => R x y
  | a :: l, x, y => (p a x = true ∧ p a y = false) ∨
    (p a x = p a y ∧ Before R l x y)

theorem sorted {R : V → V → Prop} (l w : List V) (h : w.Pairwise R) :
    (l.foldl (splitAtTest p) w).Pairwise (Before p R l.reverse) := by
  induction l using List.reverseRecOn with
  | nil => exact h
  | append_singleton l a ih =>
    rw [List.foldl_append, List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.foldl_cons, List.foldl_nil, splitAtTest, List.pairwise_append]
    refine ⟨?_, ?_, ?_⟩
    · exact ((ih.filter _).imp_of_mem fun hx hy hxy =>
        Or.inr ⟨(List.mem_filter.mp hx).2.trans (List.mem_filter.mp hy).2.symm, hxy⟩)
    · exact ((ih.filter _).imp_of_mem fun hx hy hxy =>
        Or.inr ⟨by simpa using (List.mem_filter.mp hx).2.trans (List.mem_filter.mp hy).2.symm, hxy⟩)
    · exact fun _ hx _ hy => Or.inl ⟨(List.mem_filter.mp hx).2, by simpa using (List.mem_filter.mp hy).2⟩

variable {p} {R : V → V → Prop} {x y z : V} {l : List V}

theorem monotone (h : Before p R l x y) (rev : ∀ a, p a x = true → p a y = true) :
    R x y ∧ ∀ a ∈ l, p a x = p a y := by
  induction l with
  | nil => exact ⟨h, by simp⟩
  | cons a l ih =>
    rcases h with h | ⟨e,h⟩
    · simp [rev a h.1] at h
    · exact ⟨(ih h).1, List.forall_mem_cons.mpr ⟨e,(ih h).2⟩⟩

theorem convex (h : Before p R l x z) (g : Before p R l z y)
    (eq : ∀ a, p a x = p a y) : ∀ a ∈ l, p a x = p a z := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [Before, eq a] at h g
    rcases h with h | ⟨e,h⟩ <;> rcases g with g | ⟨f,g⟩
    · simp [h.2] at g
    · simp [f,h.1] at h
    · simp [e,g.1] at g
    · exact List.forall_mem_cons.mpr ⟨(eq a).trans e, ih h g⟩

variable [DecidableEq V] (p)

def grow (all w : List V) := all.filter fun x => w.any fun y => p x y

def flood (all : List V) (a : V) :=
  all.foldl (fun w _ => grow p all w) [a]

theorem flood_iff (all : List V) (tot : ∀ x, x ∈ all) (refl : ∀ x, p x x = true)
    (a b : V) : b ∈ flood p all a ↔ ReflTransGen (fun x y => p x y = true) b a := by
  let T := fun x y => p x y = true
  have step (w : List V) (x : V) : x ∈ grow p all w ↔ ∃ y ∈ w, T x y := by
    simp [grow, tot, T]
  have inc (w : List V) : w.toFinset ⊆ (grow p all w).toFinset := by
    intro x hx
    exact List.mem_toFinset.mpr ((step w x).mpr ⟨x,List.mem_toFinset.mp hx,refl x⟩)
  have loop (l w : List V) (ha : a ∈ w) (hw : ∀ x ∈ w, ReflTransGen T x a)
      (size : all.toFinset.card < w.toFinset.card + l.length) :
      b ∈ l.foldl (fun u _ => grow p all u) w ↔ ReflTransGen T b a := by
    induction l generalizing w with
    | nil =>
      have e : w.toFinset ⊆ all.toFinset := fun x _ => List.mem_toFinset.mpr (tot x)
      simp only [List.length_nil, Nat.add_zero] at size
      exact False.elim (Nat.not_lt.mpr (card_le_card e) size)
    | cons c l ih =>
      by_cases back : (grow p all w).toFinset ⊆ w.toFinset
      · have full : ∀ x, x ∈ w ↔ ReflTransGen T x a := by
          refine fun x => ⟨hw x, fun h => ?_⟩
          induction h using ReflTransGen.head_induction_on with
          | refl => exact ha
          | head e _ hi => exact List.mem_toFinset.mp (back (List.mem_toFinset.mpr
              ((step _ _).mpr ⟨_,hi,e⟩)))
        clear ih size
        generalize c :: l = k
        induction k generalizing w with
        | nil => exact full b
        | cons d k ik =>
          have next (x) : x ∈ grow p all w ↔ ReflTransGen T x a :=
            ⟨fun h => hw _ (List.mem_toFinset.mp (back (List.mem_toFinset.mpr h))),
             fun h => List.mem_toFinset.mp (inc w (List.mem_toFinset.mpr ((full x).mpr h)))⟩
          apply ik _ ((next a).mpr .refl) (fun x => (next x).mp) _ next
          intro x hx
          obtain ⟨y,hy,e⟩ := (step _ _).mp (List.mem_toFinset.mp hx)
          exact List.mem_toFinset.mpr ((next _).mpr (.head e ((next _).mp hy)))
      · have lt := card_lt_card (show w.toFinset ⊂ (grow p all w).toFinset from ⟨inc w,back⟩)
        refine ih _ ((step _ _).mpr ⟨a,ha,refl a⟩) ?_ ?_
        · intro x hx
          obtain ⟨y,hy,e⟩ := (step _ _).mp hx
          exact .head e (hw y hy)
        · simp only [List.length_cons] at size
          change _ < (grow p all w).toFinset.card + l.length
          omega
  exact loop all [a] (by simp) (by simp [ReflTransGen.refl]) (by
    have := List.toFinset_card_le all
    simp
    omega)
end HasseJump.Refinement
