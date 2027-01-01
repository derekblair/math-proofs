import MathProofs.Erdos151.RamseyAdditions

/-! Some residuals force only five mutually distinct marks at the
start. Name just these marks and begin the last row empty. -/
open Finset
namespace Erdos151

variable {q d : ℕ} {E : Fin q → Fin q → Bool} {L : Fin q → Finset (Fin d)}

def seeded (T : Finset (Fin d)) (B : Fin d → Fin q × Fin q) (i : Fin d) : List (Fin q) :=
  if i ∈ T then [(B i).1,(B i).2] else []

def subsetCheck (E : Fin q → Fin q → Bool) (T : Finset (Fin d)) (C : ExtensionCert q d) : Bool :=
  let B := C.seed
  decide ((∀ i ∈ T, demandAt false E (B i).1 (B i).2 = true) ∧
    ∀ i ∈ T, ∀ j ∈ T, i ≠ j → conflicts E [(B i).1,(B i).2] [(B j).1,(B j).2] = true) &&
  refute false E C.steps (seeded T B)

theorem LabelRules.partial_names (r : LabelRules E L false) (B : Fin d → Fin q × Fin q)
    (T : Finset (Fin d)) (a : ∀ i ∈ T, demandAt false E (B i).1 (B i).2 = true)
    (b : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → conflicts E [(B i).1,(B i).2] [(B j).1,(B j).2] = true) :
    ∃ p : Fin d ≃ Fin d, ∀ i ∈ T, ∀ x ∈ [(B i).1,(B i).2], p i ∈ L x := by
  induction T using Finset.induction_on with
  | empty => exact ⟨Equiv.refl _,by simp⟩
  | @insert i T out ih =>
    have s := subset_insert i T
    have m := mem_insert_self i T
    obtain ⟨p,f⟩ := ih (fun j t => a j (s t)) (fun j t k u => b j (s t) k (s u))
    obtain ⟨z,u,v⟩ := r.pair _ _ (a i m)
    have both (x) (t : x ∈ [(B i).1,(B i).2]) : z ∈ L x := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at t
      rcases t with rfl|rfl
      · exact u
      · exact v
    refine ⟨p.trans (Equiv.swap (p i) z),?_⟩
    intro j t x h
    rw [Equiv.trans_apply]
    rcases mem_insert.mp t with rfl|w
    · rw [Equiv.swap_apply_left]
      exact both x h
    · have ne : j ≠ i := by rintro rfl; exact out w
      have diff := r.different (f j w) both (b j (s w) i m ne)
      rw [Equiv.swap_apply_of_ne_of_ne (p.injective.ne ne) diff]
      exact f j w x h

theorem subset_sound {T : Finset (Fin d)} {C : ExtensionCert q d}
    (ok : subsetCheck E T C = true) (r : LabelRules E L false) : False := by
  obtain ⟨basis,done⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨a,b⟩ := of_decide_eq_true basis
  obtain ⟨p,h⟩ := r.partial_names C.seed T a b
  apply refute_sound r (p := p) _ done
  intro i x m
  unfold seeded at m
  split at m
  · exact h i ‹_› x m
  · contradiction

def fiveRows34 : List (List (Fin 34 × Fin 34) × ExtensionCert 34 6) :=
  [([(1,4),(11,16)],
    ⟨fun i => ([(2,18),(5,18),(2,21),(5,21),(7,23)] : List (Fin 34 × Fin 34))[i.val]?.getD (0,0),
     [.pair 13 19,
      .pair 15 25,
      .eight 4 3 [2,4,8,14,16,18,24,29],
      .eight 4 0 [1,3,5,19,20,21,25,32]]⟩),
   ([(1,4),(2,18)],
    ⟨fun i => ([(11,16),(13,16),(11,19),(7,23),(15,25)] : List (Fin 34 × Fin 34))[i.val]?.getD (0,0),
     [.pair 13 19,
      .pair 5 21,
      .eight 4 1 [2,3,4,11,12,20,23,32],
      .eight 1 0 [0,5,7,8,15,19,25,30],
      .eight 3 0 [1,5,10,13,15,19,21,31],
      .eight 3 1 [2,3,4,8,11,19,20,32],
      .eight 3 0 [1,5,10,13,15,19,24,31],
      .eight 1 0 [0,5,12,19,25,30,31,32],
      .eight 1 0 [0,5,7,12,19,20,21,25],
      .eight 3 1 [4,5,8,15,19,24,29,30],
      .eight 4 1 [3,6,7,11,12,17,23,28],
      .eight 4 1 [2,3,4,11,12,23,28,32]]⟩),
   ([(1,4),(13,19)],
    ⟨fun i => ([(11,16),(5,18),(2,21),(7,23),(15,25)] : List (Fin 34 × Fin 34))[i.val]?.getD (0,0),
     [.pair 2 18,
      .pair 5 21,
      .eight 3 0 [1,5,10,15,19,21,31,32],
      .eight 3 2 [4,5,8,11,18,24,29,30],
      .eight 4 1 [2,3,6,9,11,16,23,27],
      .eight 1 0 [1,10,14,15,19,21,31,32],
      .eight 1 0 [1,2,6,9,14,19,21,25],
      .eight 2 0 [5,7,13,15,17,18,22,26]]⟩),
   ([(1,4),(5,21)],
    ⟨fun i => ([(13,16),(2,18),(11,19),(13,19),(7,23)] : List (Fin 34 × Fin 34))[i.val]?.getD (0,0),
     [.pair 11 16,
      .pair 15 25,
      .eight 3 0 [2,3,4,11,12,20,23,32],
      .eight 1 0 [1,3,5,7,8,19,20,25],
      .eight 1 0 [3,5,7,11,12,19,20,25],
      .eight 4 1 [1,10,14,15,19,21,31,32],
      .eight 4 0 [0,2,4,8,11,19,30,32],
      .eight 2 1 [0,10,13,14,15,21,22,31],
      .eight 4 2 [1,3,16,17,26,27,28,29],
      .eight 5 1 [1,10,13,14,15,19,21,31]]⟩),
   ([(1,4),(11,16),(13,19)],
    ⟨fun i => ([(2,18),(5,18),(2,21),(5,21),(7,23)] : List (Fin 34 × Fin 34))[i.val]?.getD (0,0),
     [.pair 15 25,
      .eight 4 3 [2,4,8,14,16,18,24,29],
      .eight 4 0 [1,3,5,19,20,21,25,32]]⟩),
   ([(1,4),(11,16),(15,25)],
    ⟨fun i => ([(2,18),(5,18),(2,21),(5,21),(7,23)] : List (Fin 34 × Fin 34))[i.val]?.getD (0,0),
     [.pair 13 19,
      .eight 4 3 [2,4,8,14,16,18,24,29],
      .eight 4 0 [1,3,5,19,20,21,25,32]]⟩),
   ([(1,4),(13,16),(11,19)],
    ⟨fun i => ([(2,18),(5,18),(2,21),(5,21),(7,23)] : List (Fin 34 × Fin 34))[i.val]?.getD (0,0),
     [.pair 15 25,
      .eight 4 3 [2,4,8,14,16,18,24,29],
      .eight 4 0 [1,3,5,19,20,21,25,32]]⟩),
   ([(1,4),(13,16),(7,23)],
    ⟨fun i => ([(2,18),(5,18),(11,19),(2,21),(5,21)] : List (Fin 34 × Fin 34))[i.val]?.getD (0,0),
     [.pair 15 25,
      .eight 4 1 [2,3,6,9,11,16,23,27],
      .eight 1 0 [1,14,15,19,20,21,25,32],
      .eight 2 0 [1,5,7,13,15,17,21,26],
      .eight 2 1 [1,2,6,9,14,16,21,27],
      .eight 2 0 [1,5,10,13,15,17,21,26],
      .eight 1 0 [1,3,7,9,19,20,21,25],
      .eight 2 1 [1,10,14,15,16,21,31,32],
      .eight 1 0 [1,3,20,21,25,26,27,32],
      .eight 5 1 [1,2,3,6,10,16,24,33],
      .eight 5 1 [2,3,4,10,16,20,23,33],
      .eight 5 1 [2,3,6,10,16,21,23,33],
      .eight 5 4 [2,4,8,11,16,18,24,29]]⟩),
   ([(1,4),(2,18),(5,21)],
    ⟨fun i => ([(11,16),(13,16),(11,19),(7,23),(15,25)] : List (Fin 34 × Fin 34))[i.val]?.getD (0,0),
     [.pair 13 19,
      .eight 4 1 [2,3,4,11,12,20,23,32],
      .eight 1 0 [0,5,7,8,15,19,25,30],
      .eight 3 0 [1,10,13,14,15,19,21,31],
      .eight 3 1 [2,3,4,8,11,19,20,32],
      .eight 3 1 [0,2,4,8,11,19,30,32],
      .eight 3 2 [1,10,13,14,15,16,24,31],
      .eight 2 0 [1,13,14,15,21,25,27,31],
      .eight 3 0 [1,5,10,13,15,19,24,31]]⟩),
   ([(1,4),(2,18),(15,25)],
    ⟨fun i => ([(11,16),(13,16),(11,19),(5,21),(7,23)] : List (Fin 34 × Fin 34))[i.val]?.getD (0,0),
     [.pair 13 19,
      .eight 1 0 [0,5,7,12,19,20,21,25],
      .eight 4 0 [1,5,10,13,15,19,24,31],
      .eight 4 1 [2,3,4,8,11,19,20,32],
      .eight 4 0 [1,5,10,13,15,19,21,31],
      .eight 1 0 [0,5,12,19,25,30,31,32],
      .eight 2 0 [0,10,13,14,15,21,22,31],
      .eight 4 1 [4,5,8,15,19,24,29,30],
      .eight 3 1 [2,4,8,11,19,24,29,30],
      .eight 3 1 [3,7,8,9,11,17,24,29],
      .eight 3 2 [4,10,14,16,18,22,23,31],
      .eight 2 0 [1,6,13,14,21,25,27,31],
      .eight 5 3 [4,8,11,16,17,18,22,26],
      .eight 3 2 [1,3,6,9,16,17,27,29],
      .eight 3 1 [0,2,4,11,12,20,23,32]]⟩),
   ([(1,4),(13,19),(15,25)],
    ⟨fun i => ([(11,16),(5,18),(2,21),(5,21),(7,23)] : List (Fin 34 × Fin 34))[i.val]?.getD (0,0),
     [.pair 2 18,
      .eight 4 3 [2,4,8,14,16,18,24,29],
      .eight 4 1 [1,2,3,19,20,21,25,32]]⟩),
   ([(1,4),(5,21),(15,25)],
    ⟨fun i => ([(11,16),(13,16),(11,19),(13,19),(7,23)] : List (Fin 34 × Fin 34))[i.val]?.getD (0,0),
     [.pair 2 18,
      .eight 1 0 [0,5,12,19,25,30,31,32],
      .eight 2 0 [0,10,13,14,15,21,22,31],
      .eight 4 0 [1,5,10,13,15,19,24,31],
      .eight 4 1 [2,3,4,8,11,19,20,32],
      .eight 4 0 [1,10,14,15,19,21,31,32],
      .eight 4 1 [0,2,4,8,11,19,30,32],
      .eight 4 2 [1,3,16,17,26,27,28,29]]⟩)]

def five34 : List ((Fin 34 → Fin 34 → Bool) × ExtensionCert 34 6) :=
  fiveRows34.map fun c => (moreEdges34 c.1,c.2)

/-- A Boolean check of a list follows from checks of a prefix and the rest. -/
theorem all_of_take_drop {α : Type*} {f : α → Bool} {l : List α} (n : ℕ)
    (first : (l.take n).all f = true) (rest : (l.drop n).all f = true) : l.all f = true := by
  rw [← List.take_append_drop n l,List.all_append,first,rest,Bool.and_self]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem check_five34_first :
    (five34.take 1).all (fun c => subsetCheck c.1 (univ.erase 5) c.2) = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem check_five34_second :
    ((five34.drop 1).take 1).all (fun c => subsetCheck c.1 (univ.erase 5) c.2) = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem check_five34_third :
    (((five34.drop 1).drop 1).take 5).all (fun c => subsetCheck c.1 (univ.erase 5) c.2) = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem check_five34_fourth :
    ((((five34.drop 1).drop 1).drop 5).take 2).all (fun c => subsetCheck c.1 (univ.erase 5) c.2) = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem check_five34_fifth :
    ((((five34.drop 1).drop 1).drop 5).drop 2).all (fun c => subsetCheck c.1 (univ.erase 5) c.2) = true := by
  decide +kernel

theorem check_five34 : five34.all (fun c => subsetCheck c.1 (univ.erase 5) c.2) = true :=
  all_of_take_drop 1 check_five34_first
    (all_of_take_drop 1 check_five34_second
    (all_of_take_drop 5 check_five34_third
    (all_of_take_drop 2 check_five34_fourth check_five34_fifth)))

theorem reject_five34 {X : Fin 34 → Finset (Fin 34)} {L : Fin 34 → Finset (Fin 6)}
    (inside : Listed five34 X) : layerTest 9 6 30 118 134 X L false = false := by
  cases ok : layerTest 9 6 30 118 134 X L false with
  | false => rfl
  | true =>
    obtain ⟨c,m,p,copy⟩ := inside
    exact (subset_sound (List.all_eq_true.mp check_five34 c m) (rules_of_layer ok copy)).elim

end Erdos151
