import MathProofs.Erdos151.RamseyCertificate

/-! Positive controls for the three proposed cap-six floors. -/
open Finset
namespace Erdos151
namespace FloorExamples

variable {n : ℕ}

def capCheck (E : Fin n → Fin n → Bool) : ℕ → List (Fin n) → Bool
  | 0, pool => pool.isEmpty
  | k + 1, pool => pool.all fun x =>
      capCheck E k (pool.filter fun y => decide (x < y) && !E x y)

theorem cap_sound (E : Fin n → Fin n → Bool) {k : ℕ} {pool : List (Fin n)}
    (ok : capCheck E k pool = true) {I : Finset (Fin n)} (sub : ∀ x ∈ I, x ∈ pool)
    (ind : ∀ x ∈ I, ∀ y ∈ I, E x y = false) : I.card ≤ k := by
  induction k generalizing pool I with
  | zero =>
    cases pool with
    | nil =>
      have empty := eq_empty_iff_forall_notMem.mpr (fun x m => List.not_mem_nil (sub x m))
      simp [empty]
    | cons x xs => simp [capCheck] at ok
  | succ k ih =>
    by_cases nonempty : I.Nonempty
    · let x := I.min' nonempty
      have m : x ∈ I := I.min'_mem nonempty
      have step := List.all_eq_true.mp ok x (sub x m)
      have smaller := ih step (I := I.erase x) (by
        intro y u
        obtain ⟨ne,t⟩ := mem_erase.mp u
        have lt : x < y := lt_of_le_of_ne (I.min'_le y t) ne.symm
        exact List.mem_filter.mpr ⟨sub y t,by
          simp [lt,ind x m y t]⟩)
        (fun y u z v => ind y (mem_erase.mp u).2 z (mem_erase.mp v).2)
      rw [card_erase_of_mem m] at smaller
      omega
    · simp [not_nonempty_iff_eq_empty.mp nonempty]

def check (E : Fin n → Fin n → Bool) (edges : ℕ) : Prop :=
  (∀ x, E x x = false) ∧ (∀ x y, E x y = E y x) ∧
  (∀ x y z, E x y = true → E x z = true → E y z = false) ∧
  (∑ x, (univ.filter fun y => E x y = true).card) = 2 * edges ∧
  capCheck E 6 (List.finRange n) = true

instance (E : Fin n → Fin n → Bool) (edges : ℕ) : Decidable (check E edges) := by
  unfold check
  infer_instance

theorem witness {E : Fin n → Fin n → Bool} {e : ℕ} (ok : check E e) :
    ∃ G : SimpleGraph (Fin n), Thin G univ 6 ∧ mass G univ = 2 * e := by
  obtain ⟨loop,symm,tri,total,cap⟩ := ok
  let G : SimpleGraph (Fin n) := {
    Adj := fun x y => E x y = true
    symm := ⟨fun {x y} h => (symm x y) ▸ h⟩
    loopless := ⟨fun x => by simp [loop x]⟩ }
  refine ⟨G,⟨?_,?_⟩,?_⟩
  · intro x y z _ _ _ xy xz yz
    exact Bool.noConfusion ((tri x y z xy xz).symm.trans yz)
  · intro I _ ind
    exact cap_sound E cap (fun x _ => List.mem_finRange x)
      (fun _ u _ v => Bool.eq_false_iff.mpr (ind u v))
  · convert total using 1
    apply sum_congr rfl
    intro x _
    congr 1
    ext y
    simp [mem_neighbors,G]

set_option maxRecDepth 4096
set_option maxHeartbeats 3000000

theorem attained19 : ∃ G : SimpleGraph (Fin 19), Thin G univ 6 ∧ mass G univ = 2 * 37 :=
  witness (E := bitGraph 19
    [0x24202, 0xa101, 0x28a10, 0x1120, 0x14084, 0x2048,
      0x8a0, 0x1050, 0x2040a, 0x10405, 0x6300, 0x15044,
      0x2888, 0x21422, 0xc11, 0x40006, 0x40a10, 0x42105,
      0x38000]) (by decide +kernel)

theorem attained20 : ∃ G : SimpleGraph (Fin 20), Thin G univ 6 ∧ mass G univ = 2 * 44 :=
  witness (E := bitGraph 20
    [0x108a0, 0x50450, 0x4208, 0x8104, 0x2a202, 0x45101,
      0x23802, 0x43401, 0x2428, 0x1814, 0x24182, 0x48241,
      0x82e0, 0x41d0, 0xa424, 0x5818, 0x80003, 0x80450,
      0x808a2, 0x70000]) (by decide +kernel)

theorem attained21 : ∃ G : SimpleGraph (Fin 21), Thin G univ 6 ∧ mass G univ = 2 * 51 :=
  witness (E := bitGraph 21
    [0x908a0, 0xd0450, 0x14208, 0x88104, 0x2a202, 0x45101,
      0x23802, 0x43401, 0x2428, 0x81814, 0x24182, 0x48241,
      0x82e0, 0x41d0, 0x8a424, 0x5818, 0x100007, 0x100450,
      0x1008a2, 0x10420b, 0xf0000]) (by decide +kernel)

end FloorExamples
end Erdos151
