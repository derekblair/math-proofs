import MathProofs.HasseJump.RankIntegral

/-! # The signed fibre of a source block

Over a fixed order of the remaining vertices it suffices to remember
one least successor, or none when the block has no outgoing edge.
-/
namespace HasseJump.Sheets
open Finset URMTreewidth SignedBags
open scoped Classical

variable {V : Type} [DecidableEq V] {C B N P D : Finset V}

def First (C N : Finset V) (f : V → ℕ) : Prop :=
  (∀ x ∈ C, ∀ y ∈ C, f x = f y) ∧ ∀ x ∈ C, ∀ y ∈ N, f x < f y

omit [DecidableEq V] in
theorem pin (sub : N ⊆ B) (g : V → ℕ) :
    ∃ P ⊆ N, (∀ x ∈ P, ∀ y ∈ P, x = y) ∧
      ∀ f, Same B f g → (First C N f ↔ First C P f) := by
  by_cases h : N.Nonempty
  · obtain ⟨y,hy,m⟩ := exists_min_image N g h
    refine ⟨{y},singleton_subset_iff.mpr hy,by simp,fun f u => ?_⟩
    constructor
    · exact fun v => ⟨v.1,fun x hx z hz => v.2 x hx z ((singleton_subset_iff.mpr hy) hz)⟩
    · exact fun v => ⟨v.1,fun x hx z hz => lt_of_lt_of_le (v.2 x hx y (mem_singleton_self _))
        ((u y (sub hy) z (sub hz)).mpr (m z hz))⟩
  · exact ⟨N,Subset.refl _,by simp [not_nonempty_iff_eq_empty.mp h],fun _ _ => Iff.rfl⟩

def mark (C : Finset V) (x : V) := if x ∈ C then 0 else 1

theorem first_iff (dis : Disjoint C P) (one : ∀ x ∈ P, ∀ y ∈ P, x = y)
    (f : V → ℕ) :
    First C P f ↔ Same (C ∪ P) f (mark C) := by
  have out : ∀ x ∈ P, x ∉ C := fun _ hx h => disjoint_left.mp dis h hx
  constructor
  · rintro ⟨eq,lt⟩ x hx y hy
    rcases mem_union.mp hx with a|a <;> rcases mem_union.mp hy with b|b
    · simp [mark,a,b,eq x a y b]
    · simp [mark,a,out y b,(lt x a y b).le]
    · simp [mark,out x a,b,not_le.mpr (lt y b x a)]
    · simp [one x a y b]
  · intro u
    constructor
    · intro x hx y hy
      apply (u.eq (mem_union_left P hx) (mem_union_left P hy)).mpr
      simp [mark,hx,hy]
    · intro x hx y hy
      apply (u.lt (mem_union_left P hx) (mem_union_right C hy)).mpr
      simp [mark,hx,out y hy]

theorem pin_charge (ne : C.Nonempty) (dis : Disjoint C P) :
    charge (compress (C ∪ P) (mark C)) *
      polarity (P.image (rank (compress (C ∪ P) (mark C)))).card = -1 := by
  have e : C.image (mark C) = {0} := by
    ext i
    rw [mem_image,mem_singleton]
    constructor
    · rintro ⟨x,hx,rfl⟩
      simp [mark,hx]
    · rintro rfl
      obtain ⟨x,hx⟩ := ne
      exact ⟨x,hx,ite_eq_left hx⟩
  have h : 0 ∉ P.image (mark C) := by
    intro m
    obtain ⟨x,hx,eq⟩ := mem_image.mp m
    have a : x ∉ C := fun u => disjoint_left.mp dis u hx
    simp [mark,a] at eq
  rw [← ((compressed (C ∪ P) (mark C)).sub subset_union_right).card,charge,levels,
    image_union,e,singleton_union,card_insert_of_notMem h,polarity_add]
  rw [mul_right_comm,polarity_sq,one_mul]
  norm_num [polarity]

theorem source_slice (cover : C ∪ B = D) (ne : C.Nonempty)
    (dis : Disjoint C B) (sub : N ⊆ B) (b : WeakOrder B) :
    (∑ w : WeakOrder D, if Same B (rank w) (rank b) ∧ First C N (rank w)
      then charge w else 0) = -charge b := by
  obtain ⟨P,pn,one,ok⟩ := pin (C := C) sub (rank b)
  have pb := pn.trans sub
  have cp := dis.mono_right pb
  let a := compress (C ∪ P) (mark C)
  have ab : (C ∪ P) ∩ B = P := by
    rw [union_inter_distrib_right,disjoint_iff_inter_eq_empty.mp dis,empty_union,
      inter_eq_left.mpr pb]
  have union : C ∪ P ∪ B = D := by rw [union_assoc,union_eq_right.mpr pb,cover]
  have agree : Same ((C ∪ P) ∩ B) (rank a) (rank b) := by
    rw [ab]
    intro x hx y hy
    simp [one x hx y hy]
  have test (f : V → ℕ) : First C P f ↔ Same (C ∪ P) f (rank a) :=
    (first_iff cp one f).trans ⟨fun t => t.trans (compressed _ _),
      fun t => t.trans (compressed _ _).symm⟩
  have eq := pair_charge union a b agree
  rw [ab,mul_right_comm,show charge a * polarity (P.image (rank a)).card = -1 from
    pin_charge ne cp,neg_one_mul] at eq
  refine Eq.trans (sum_congr rfl fun w _ => ?_) eq
  by_cases u : Same B (rank w) (rank b)
  · simp [u,ok _ u,test]
  · simp [u]

/-- Eliminate one whole equality block, retaining all inequalities in
the remainder. No choice of an order of the blocks enters the sum. -/
theorem peel (cover : C ∪ B = D) (ne : C.Nonempty)
    (dis : Disjoint C B) (sub : N ⊆ B) (F G : (V → ℕ) → Prop)
    (factor : ∀ f g, Same B f g → (F f ↔ G g ∧ First C N f)) :
    integral D (fun f => if F f then 1 else 0) =
      -integral B (fun g => if G g then 1 else 0) := by
  rw [slice D B,integral,← sum_neg_distrib]
  apply sum_congr rfl
  intro b _
  by_cases h : G (rank b)
  · simp only [ite_eq_left h,mul_one]
    rw [← source_slice cover ne dis sub b]
    apply sum_congr rfl
    intro w _
    by_cases u : Same B (rank w) (rank b)
    · by_cases k : First C N (rank w) <;> simp [u,factor _ _ u,h,k]
    · simp [u]
  · simp only [ite_eq_right h,mul_zero,neg_zero]
    apply sum_eq_zero
    intro w _
    by_cases u : Same B (rank w) (rank b)
    · simp [u,factor _ _ u,h]
    · simp [u]

end HasseJump.Sheets
