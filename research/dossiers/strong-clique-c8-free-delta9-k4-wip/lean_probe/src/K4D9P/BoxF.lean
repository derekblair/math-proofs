module

public import K4D9P.Box

/-!
K4D9P.BoxF — cheaper kernel check for `classOK` (native, Neon review pending). Core Lean only on top of K4D9P.Box.
`classOKF` is `classOK` with the residual membership `R.contains m` (List BEq instance) replaced by
`R.any (eqLN · m)` (`eqLN` compares lists of naturals with `Nat.beq`) and tested FIRST, so the kernel skips `closesU`
(6 cyclic orders, all failing) on residual vectors. `classOK_of_rows`: the check may be split by the first
coordinate a of the box vectors (`rowOK F need R a` for every a ≤ capU F 0), so one certificate can span modules. `classOK_of_classOKF` : classOKF → classOK,
so each class certificate keeps its statement `classOK F need R = true` and only its proof changes.
-/

@[expose] public section
namespace K4D9P
open K4D9C

/-- list equality on `List Nat` via `Nat.beq` (kernel-cheap) -/
def eqLN : List Nat → List Nat → Bool
  | [], [] => true
  | a :: as, b :: bs => Nat.beq a b && eqLN as bs
  | _, _ => false

theorem eq_of_eqLN : ∀ (a b : List Nat), eqLN a b = true → a = b
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [eqLN] at h
  | _ :: _, [], h => by simp [eqLN] at h
  | x :: xs, y :: ys, h => by
    simp only [eqLN, Bool.and_eq_true] at h
    rw [Nat.eq_of_beq_eq_true h.1, eq_of_eqLN xs ys h.2]

def classOKF (F : List (Nat × Nat)) (need : Nat) (R : List (List Nat)) : Bool :=
  (boxVecs (capU F 0) (capU F 1) (capU F 2) (capU F 3) need).all fun m => (R.any fun r => eqLN r m) || closesU F m

theorem classOK_of_classOKF (F : List (Nat × Nat)) (need : Nat) (R : List (List Nat)) (h : classOKF F need R = true) :
    classOK F need R = true := by
  unfold classOKF at h
  unfold classOK
  rw [List.all_eq_true] at h ⊢
  intro m hm
  have h1 := h m hm
  rw [Bool.or_eq_true] at h1 ⊢
  rcases h1 with h1 | h1
  · right
    obtain ⟨r, hr, hrm⟩ := List.any_eq_true.1 h1
    rw [eq_of_eqLN r m hrm] at hr
    exact List.contains_iff_mem.2 hr
  · exact Or.inl h1

/-- row `a` (first coordinate fixed) of `boxVecs`; `boxVecs c0 c1 c2 c3 need` is the flatMap of its rows over a ≤ c0 -/
def boxRow (c1 c2 c3 need a : Nat) : List (List Nat) :=
  (List.range (c1 + 1)).flatMap fun b => (List.range (c2 + 1)).filterMap fun d =>
    if a + b + d ≤ need ∧ need - (a + b + d) ≤ c3 then some [a, b, d, need - (a + b + d)] else none

/-- the `classOKF` check restricted to row `a` -/
def rowOK (F : List (Nat × Nat)) (need : Nat) (R : List (List Nat)) (a : Nat) : Bool :=
  (boxRow (capU F 1) (capU F 2) (capU F 3) need a).all fun m => (R.any fun r => eqLN r m) || closesU F m

theorem classOK_of_rows (F : List (Nat × Nat)) (need : Nat) (R : List (List Nat)) (c : Nat) (hc : capU F 0 + 1 = c)
    (h : ∀ a, a < c → rowOK F need R a = true) : classOK F need R = true := by
  apply classOK_of_classOKF
  unfold classOKF
  rw [List.all_eq_true]
  intro m hm
  unfold boxVecs at hm
  obtain ⟨a, ha, hm⟩ := List.mem_flatMap.1 hm
  have hr := h a (hc ▸ List.mem_range.1 ha)
  unfold rowOK at hr
  exact List.all_eq_true.1 hr m hm

end K4D9P
end
