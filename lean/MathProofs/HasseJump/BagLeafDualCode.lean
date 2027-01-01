import MathProofs.HasseJump.BagLeafCatalogue

/-! # Counting all shapes on an adhesion

A preorder traversal writes one symbol for padding and a mask with
a child flag for every other group. A tree can be read even with an
arbitrary suffix. The finite lists used for the bound are independent
of the catalogue algorithm.
-/

namespace HasseJump.Frontier.Detour.Leaf.Port
open Finset

variable {n : ℕ} {A : Area n} {q p : Shape n}

abbrev Letter (n : ℕ) := Option (Bool × Area n)

def tape : Shape n → List (Letter n)
  | .pad => [none]
  | .tip C => [some (false,C)]
  | .fork C l r => some (true,C) :: (tape l ++ tape r)

theorem tape_append {x y : List (Letter n)} :
    tape q ++ x = tape p ++ y → q = p ∧ x = y := by
  induction q generalizing p x y with
  | pad => cases p <;> simp [tape]
  | tip C => cases p <;> simp [tape]
  | fork C l r il ir =>
    cases p with
    | pad | tip => simp [tape]
    | fork D a b =>
      simp only [tape,List.cons_append,List.append_assoc,List.cons.injEq]
      rintro ⟨eq,h⟩
      have same : C = D := (Prod.mk.inj (Option.some.inj eq)).2
      obtain ⟨rfl,h'⟩ := il h
      obtain ⟨rfl,rfl⟩ := ir h'
      exact ⟨by rw [same],rfl⟩

theorem tape_length (q : Shape n) : (tape q).length ≤ 2*q.groups+1 := by
  induction q with
  | pad | tip => simp [tape,Shape.groups]
  | fork C l r il ir =>
    rw [tape,List.length_cons,List.length_append,Shape.groups]
    omega

def alphabet (A : Area n) : Finset (Letter n) :=
  insert none (((univ : Finset Bool) ×ˢ A.powerset).image some)

theorem alphabet_card (A : Area n) : (alphabet A).card ≤ 2 * 2^A.card + 1 := by
  refine (card_insert_le _ _).trans (Nat.succ_le_succ (card_image_le.trans ?_))
  rw [card_product,card_univ,Fintype.card_bool,card_powerset]

theorem letter_mem {C : Area n} (flag : Bool) (sub : C ⊆ A) :
    some (flag,C) ∈ alphabet A :=
  mem_insert_of_mem (mem_image.mpr ⟨_,mem_product.mpr ⟨mem_univ flag,mem_powerset.mpr sub⟩,rfl⟩)

theorem tape_mem (sub : q.names ⊆ A) : ∀ x ∈ tape q, x ∈ alphabet A := by
  induction q with
  | pad => exact List.forall_mem_cons.mpr ⟨mem_insert_self _ _,by simp⟩
  | tip C => exact List.forall_mem_cons.mpr ⟨letter_mem false sub,by simp⟩
  | fork C l r il ir =>
    rw [tape,List.forall_mem_cons,List.forall_mem_append]
    exact ⟨letter_mem true (fun _ m => sub (mem_union_left _ m)),
      il (fun _ m => sub (mem_union_right _ (mem_union_left _ m))),
      ir (fun _ m => sub (mem_union_right _ (mem_union_right _ m)))⟩

def scripts (A : Area n) : ℕ → Finset (List (Letter n))
  | 0 => {[]}
  | d+1 => insert [] ((alphabet A).biUnion fun x => (scripts A d).image (List.cons x))

theorem script_mem {d : ℕ} {xs : List (Letter n)} (len : xs.length ≤ d)
    (good : ∀ x ∈ xs, x ∈ alphabet A) : xs ∈ scripts A d := by
  induction d generalizing xs with
  | zero =>
    rw [List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero len)]
    exact mem_singleton_self _
  | succ d ih =>
    cases xs with
    | nil => exact mem_insert_self _ _
    | cons x xs =>
      obtain ⟨head,rest⟩ := List.forall_mem_cons.mp good
      exact mem_insert_of_mem (mem_biUnion.mpr ⟨x,head,
        mem_image.mpr ⟨xs,ih (Nat.le_of_succ_le_succ len) rest,rfl⟩⟩)

theorem scripts_card (A : Area n) (d : ℕ) :
    (scripts A d).card ≤ (2 * 2^A.card + 2)^d := by
  induction d with
  | zero => simp [scripts]
  | succ d ih =>
    rw [scripts,pow_succ',show 2 * 2^A.card + 2 = (2 * 2^A.card + 1) + 1 from rfl,
      add_mul,one_mul]
    refine (card_insert_le _ _).trans (Nat.add_le_add ?_ (Nat.one_le_pow _ _ (by omega)))
    exact (card_biUnion_le_card_mul (alphabet A) (fun x => (scripts A d).image (List.cons x))
      _ (fun _ _ => card_image_le.trans ih)).trans
      (Nat.mul_le_mul_right _ (alphabet_card A))

theorem shapes_card (A : Area n) :
    (Shape.shapes A).card ≤ (2 * 2^A.card + 2)^(2*Shape.budget A+1) := by
  refine (card_le_card_of_injOn tape ?_ ?_).trans (scripts_card A _)
  · intro p m
    obtain ⟨_,eq,ok⟩ := Shape.mem_shapes.mp m
    have cap := Shape.groups_budget ok eq.le
    exact script_mem ((tape_length p).trans (by omega)) (tape_mem eq.le)
  intro p _ q _ eq
  exact (tape_append (x := []) (y := []) (by rw [eq])).1

end HasseJump.Frontier.Detour.Leaf.Port
