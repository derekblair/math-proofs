import MathProofs.HasseJump.Frontier
import MathProofs.HasseJump.Refinement

/-! # Searching over parent pointers instead of arbitrary relations -/
namespace HasseJump.Frontier
open HasseTreedepth Refinement Relation
variable {V : Type} [DecidableEq V]

def parents (choices : List (Option V)) : List V → List (V → Option V)
  | [] => [fun _ => none]
  | x :: xs => (parents choices xs).flatMap fun p =>
      choices.map fun v y => if y = x then v else p y

theorem parents_length (c : List (Option V)) (xs : List V) :
    (parents c xs).length = c.length ^ xs.length := by
  induction xs with
  | nil => simp [parents]
  | cons x xs ih =>
    rw [parents,List.length_cons,pow_succ,← ih]
    generalize parents c xs = ps
    induction ps with
    | nil => simp
    | cons p ps h => simp [h,Nat.add_mul,Nat.add_comm]

theorem parents_cover (c : List (Option V)) (hc : ∀ v, v ∈ c)
    (xs : List V) (p : V → Option V) :
    ∃ q ∈ parents c xs, ∀ x ∈ xs, q x = p x := by
  induction xs with
  | nil => exact ⟨_,List.mem_singleton_self _,by simp⟩
  | cons x xs ih =>
    obtain ⟨q,hq,h⟩ := ih
    refine ⟨_,List.mem_flatMap.mpr ⟨q,hq,List.mem_map.mpr ⟨p x,hc _,rfl⟩⟩,?_⟩
    intro y hy
    split
    · next e => rw [e]
    · next ne => exact h _ ((List.mem_cons.mp hy).resolve_left ne)

def closure (xs : List V) (p : V → Option V) (x y : V) : Bool :=
  decide (x ∈ flood (fun a b => decide (a = b ∨ p a = some b)) xs y)

theorem closure_iff (xs : List V) (tot : ∀ x, x ∈ xs) (p : V → Option V) (x y : V) :
    closure xs p x y ↔ Anc p x y := by
  simp only [closure,decide_eq_true_eq,flood_iff (fun a b => decide (a = b ∨ p a = some b)) xs tot (by simp)]
  constructor
  · intro h
    induction h with
    | refl => exact .refl
    | tail _ e ih =>
      rcases e with rfl | he
      · exact ih
      · exact ih.tail he
  · intro h
    induction h with
    | refl => exact .refl
    | tail _ e ih => exact ih.tail (.inr e)

def candidates (xs : List V) :=
  (parents (none :: xs.map some) xs).map (closure xs)

theorem candidates_length (xs : List V) :
    (candidates xs).length = (xs.length + 1) ^ xs.length := by
  simp [candidates,parents_length]

variable [Fintype V] (G : V → V → Prop) [DecidableRel G] (t : ℕ)

def parentSearch (xs : List V) :=
  (candidates xs).find? fun a => decide (Valid G a t)

theorem parentSearch_some {xs : List V} {r : V → V → Bool}
    (h : parentSearch G t xs = some r) : Valid G r t :=
  of_decide_eq_true (List.find?_some (p := fun a => decide (Valid G a t)) h)

theorem parentSearch_none (xs : List V) (tot : ∀ x, x ∈ xs) :
    parentSearch G t xs = none ↔ ¬TreewidthLE G t := by
  rw [parentSearch,List.find?_eq_none]
  constructor
  · rintro reject ⟨D⟩
    obtain ⟨r,h⟩ := complete G t D
    obtain ⟨re,tr,anti,lin,_⟩ := id h
    obtain ⟨F,hF⟩ := forest_of_order (G := fun _ _ => False) (d := Fintype.card V)
      (fun x y => r x y) re (fun {_ _ _} => tr _ _ _) (fun {_ _} => anti _ _)
      (fun {_ _ _} => lin _ _ _) (fun _ _ e => e.elim) (fun _ s _ => Finset.card_le_univ s)
    obtain ⟨p,hp,eq⟩ := parents_cover (none :: xs.map some)
      (by intro v; cases v <;> simp [tot]) xs F.parent
    have e : p = F.parent := funext fun x => eq x (tot x)
    subst p
    have a : closure xs F.parent = r := by
      funext x y
      exact Bool.eq_iff_iff.mpr ((closure_iff xs tot _ _ _).trans (hF x y))
    exact reject r (List.mem_map.mpr ⟨_,hp,a⟩) (decide_eq_true h)
  · intro no a _ h
    obtain ⟨D,_⟩ := sound G a t (of_decide_eq_true h)
    exact no ⟨D⟩

end HasseJump.Frontier
