import MathProofs.HasseTreedepth.Circuits
import MathProofs.HasseTreedepth.Programs

/-!
# A normal form for the circuits of weft one

Downey and Fellows reduce the weighted satisfiability of the circuits of weft one and depth at most
`h` to a conjunction of disjunctions of large gates, in a number of steps that is a function of
`h` (*Theoret. Comput. Sci.* 141 (1995), Lemma 2.1). This file computes such a normal form by one
recursion on the depth budget, and proves that it is correct.

* `Lit`: a variable or its negation. `Big`: a large gate as a product of sums or a sum of products
  of literals. `Leaf`: a literal or a large gate. `Prof`: the profile of a node, a conjunction of
  disjunctions of leaves (`cnf`) and a disjunction of conjunctions (`dnf`) of the same value, with
  a flag `pure` that says that no genuine large gate occurs.
* `profGate`: the profile of a gate from the profiles of its inputs. A `not` gate negates. An
  `and` or `or` gate with one input is the identity, with two inputs it combines the two profiles
  by distribution, and with three or more inputs it is a large gate: a product of the clauses of
  its inputs, or a sum of their terms. The last is possible only if the inputs are pure, since
  otherwise two large gates lie on one path.
* `prof d C v`: the profile of the node `v` of `C`, computed with the depth budget `d`. The second
  component is false if `v` is not an input and the gate is not well formed, or if a node below
  `v` fails the same test or lies beyond the budget, or if the weft below `v` is more than one.
* `prof_ok`: if the flag is true, then `v` is a node, its depth is at most `d`, its weft at most
  one, the profile has the value of the node, its two halves agree, all its variables are inputs,
  and its sizes are bounded by functions of `d` (`Prof.Good`).
* `prof_total`: conversely, every node of a well-formed circuit with depth at most `d` and weft at
  most one has a profile.
* `prof_output`: for the output node, the flag is true exactly when the circuit is well-formed, of
  weft at most one and of depth at most `d`, and then the `cnf` of the profile has the value of
  the output. Its number of clauses is at most `2 ^ (2 ^ d)` and its width at most `2 ^ d`.
* Running time and size: `pts_prof` and `sizePoly_prof`, in every cost model, with constants that
  may depend on `d`.
-/

namespace HasseTreedepth

/-! ### List lemmas -/

theorem List.all_neg' {α : Type} (f : α → Bool) (l : List α) :
    l.all (fun a => !f a) = !l.any f := by
  induction l with
  | nil => rfl
  | cons a l ih => by_cases h : f a <;> simp [h, ih]

theorem List.any_neg' {α : Type} (f : α → Bool) (l : List α) :
    l.any (fun a => !f a) = !l.all f := by
  induction l with
  | nil => rfl
  | cons a l ih => by_cases h : f a <;> simp [h, ih]

theorem List.all_or {α : Type} (A : Bool) (g : α → Bool) (l : List α) :
    l.all (fun b => A || g b) = (A || l.all g) := by
  cases A <;> simp

theorem List.any_and {α : Type} (A : Bool) (g : α → Bool) (l : List α) :
    l.any (fun b => A && g b) = (A && l.any g) := by
  cases A <;> simp

/-- Mapping, then a predicate: in the form without composition. -/
theorem List.all_map' {α β : Type} (f : α → β) (g : β → Bool) (l : List α) :
    (l.map f).all (fun b => g b) = l.all (fun a => g (f a)) := by
  simp only [List.all_map]
  rfl

theorem List.any_map' {α β : Type} (f : α → β) (g : β → Bool) (l : List α) :
    (l.map f).any (fun b => g b) = l.any (fun a => g (f a)) := by
  simp only [List.any_map]
  rfl

theorem List.map_map' {α β γ : Type} (f : β → γ) (g : α → β) (l : List α) :
    (l.map g).map (fun b => f b) = l.map (fun a => f (g a)) := by
  simp only [List.map_map]
  rfl

theorem List.map_ext {α β : Type} {f g : α → β} (l : List α) (h : ∀ a, f a = g a) :
    l.map f = l.map g :=
  List.map_congr_left fun a _ => h a

theorem List.all_congr_mem {α : Type} {l : List α} {p q : α → Bool} (h : ∀ a ∈ l, p a = q a) :
    l.all p = l.all q := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have ha : p a = q a := h a (List.mem_cons_self ..)
    have ht := ih fun b hb => h b (List.mem_cons_of_mem _ hb)
    rw [List.all_cons, List.all_cons, ht]
    cases hp : p a
    · rw [hp] at ha
      rw [← ha]
    · rw [hp] at ha
      rw [← ha]

theorem List.any_congr_mem {α : Type} {l : List α} {p q : α → Bool} (h : ∀ a ∈ l, p a = q a) :
    l.any p = l.any q := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have ha : p a = q a := h a (List.mem_cons_self ..)
    have ht := ih fun b hb => h b (List.mem_cons_of_mem _ hb)
    rw [List.any_cons, List.any_cons, ht]
    cases hp : p a
    · rw [hp] at ha
      rw [← ha]
    · rw [hp] at ha
      rw [← ha]

theorem List.getD_of_lt {α : Type} {l : List α} {i : ℕ} (h : i < l.length) (d : α) : l.getD i d = l[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]

theorem List.getLastD_eq_getD {α : Type} : ∀ (l : List α) (a : α) (d : α),
    (a :: l).getLastD d = (a :: l).getD ((a :: l).length - 1) d := by
  intro l
  induction l with
  | nil => intro a d; rfl
  | cons b l ih =>
    intro a d
    rw [List.getLastD_cons, ih b a]
    have e1 : ((a :: b :: l).length - 1) = (b :: l).length - 1 + 1 := by simp
    rw [e1, List.getD_cons_succ]
    have hlt : (b :: l).length - 1 < (b :: l).length := by simp
    rw [List.getD_of_lt hlt, List.getD_of_lt hlt]

theorem List.getD_append_self {α : Type} : ∀ (l : List α) (a d : α), (l ++ [a]).getD l.length d = a := by
  intro l
  induction l with
  | nil => intro a d; rfl
  | cons b l ih =>
    intro a d
    rw [List.cons_append, List.length_cons, List.getD_cons_succ]
    exact ih a d

theorem List.getD_append_left' {α : Type} {l l' : List α} (d : α) {j : ℕ} (hj : j < l.length) :
    (l ++ l').getD j d = l.getD j d := by
  rw [List.getD_of_lt (by rw [List.length_append]; omega) d, List.getElem_append_left hj,
    ← List.getD_of_lt hj d]

theorem List.getLastD_append_singleton {α : Type} : ∀ (l : List α) (a d : α), (l ++ [a]).getLastD d = a := by
  intro l
  induction l with
  | nil => intro a d; rfl
  | cons b l ih =>
    intro a d
    rw [List.cons_append, List.getLastD_cons]
    exact ih a b

theorem List.getD_replicate {n i : ℕ} (h : i < n) : (List.replicate n 0).getD i 0 = (0 : ℕ) := by
  rw [List.getD_of_lt (by rw [List.length_replicate]; omega) 0, List.getElem_replicate]

theorem List.getD_map_of_lt {α β : Type} (f : α → β) (l : List α) (da : α) (db : β) {k : ℕ}
    (hk : k < l.length) : (l.map f).getD k db = f (l.getD k da) := by
  rw [List.getD_of_lt (by rw [List.length_map]; exact hk) db, List.getD_of_lt hk da, List.getElem_map]

theorem List.all_iff_getD {α : Type} (f : α → Bool) (l : List α) (d : α) :
    l.all f = true ↔ ∀ k, k < l.length → f (l.getD k d) = true := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.all_cons, Bool.and_eq_true]
    constructor
    · rintro ⟨ha, hl⟩ k hk
      cases k with
      | zero => exact ha
      | succ k => exact (ih |>.1 hl) k (by simpa using hk)
    · intro h
      exact ⟨h 0 (by simp), ih |>.2 fun k hk => h (k + 1) (by simp; omega)⟩

theorem List.any_of_getD {α : Type} {f : α → Bool} {l : List α} {d : α} {k : ℕ}
    (hk : k < l.length) (h : f (l.getD k d) = true) : l.any f = true := by
  induction l generalizing k with
  | nil => exact absurd hk (by simp)
  | cons a l ih =>
    cases k with
    | zero =>
      show (f a || l.any f) = true
      rw [show f a = true from h]
      simp
    | succ k =>
      show (f a || l.any f) = true
      rw [ih (by simpa using hk) h]
      simp

theorem List.exists_getD_of_any {α : Type} {f : α → Bool} {l : List α} {d : α} (h : l.any f = true) :
    ∃ k, k < l.length ∧ f (l.getD k d) = true := by
  induction l with
  | nil => exact absurd h (by simp)
  | cons a l ih =>
    rw [List.any_cons, Bool.or_eq_true] at h
    rcases h with h | h
    · exact ⟨0, by simp, h⟩
    · obtain ⟨k, hk, hf⟩ := ih h
      exact ⟨k + 1, by simp; omega, by rw [List.getD_cons_succ]; exact hf⟩

theorem List.le_foldr_max {α : Type} {f : α → ℕ} {l : List α} {w : ℕ} (h : ∀ a ∈ l, f a ≤ w) :
    (l.map f).foldr max 0 ≤ w := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons, max_le_iff]
    exact ⟨h a (List.mem_cons_self ..), ih fun b hb => h b (List.mem_cons_of_mem _ hb)⟩

theorem List.foldr_max_ge {α : Type} {f : α → ℕ} {l : List α} {a : α} (h : a ∈ l) :
    f a ≤ (l.map f).foldr max 0 := by
  induction l with
  | nil => exact absurd h (by simp)
  | cons b l ih =>
    simp only [List.map_cons, List.foldr_cons]
    rcases List.mem_cons.1 h with rfl | h
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih h) (Nat.le_max_right _ _)

theorem List.mem_of_getD {α : Type} : ∀ (l : List α) (d : α) {k : ℕ}, k < l.length → l.getD k d ∈ l := by
  intro l
  induction l with
  | nil => intro d k hk; exact absurd hk (by simp)
  | cons a l ih =>
    intro d k hk
    cases k with
    | zero => show (a :: l).getD 0 d ∈ a :: l; simp
    | succ k => rw [List.getD_cons_succ]; exact List.mem_cons_of_mem _ (ih d (by simpa using hk))

theorem List.exists_getD_of_mem {α : Type} {l : List α} {a : α} (d : α) (h : a ∈ l) :
    ∃ k, k < l.length ∧ l.getD k d = a := by
  induction l with
  | nil => exact absurd h (by simp)
  | cons b l ih =>
    rcases List.mem_cons.1 h with rfl | h
    · exact ⟨0, by simp, rfl⟩
    · obtain ⟨k, hk, hd⟩ := ih h
      exact ⟨k + 1, by simp; omega, by rw [List.getD_cons_succ]; exact hd⟩

theorem List.length_eq_two_iff {α : Type} {l : List α} : l.length = 2 ↔ ∃ a b, l = [a, b] := by
  cases l with
  | nil => simp
  | cons a l =>
    cases l with
    | nil => simp
    | cons b l =>
      cases l with
      | nil => simp
      | cons c l => simp [List.length_cons] at *

theorem foldl_snoc_length {α γ : Type} (f : List α → γ → α) (l₀ : List α) (gs : List γ) :
    (gs.foldl (fun l g => l ++ [f l g]) l₀).length = l₀.length + gs.length := by
  induction gs generalizing l₀ with
  | nil => simp
  | cons g gs ih => rw [List.foldl_cons, ih, List.length_append, List.length_singleton]; simp; omega

theorem foldl_snoc_prefix {α γ : Type} (f : List α → γ → α) (l₀ : List α) (gs : List γ) (d : α) {j : ℕ} (hj : j < l₀.length) :
    (gs.foldl (fun l g => l ++ [f l g]) l₀).getD j d = l₀.getD j d := by
  induction gs generalizing l₀ with
  | nil => rfl
  | cons g gs ih =>
    rw [List.foldl_cons]
    have h1 : j < (l₀ ++ [f l₀ g]).length := by rw [List.length_append, List.length_singleton]; omega
    rw [ih (l₀ ++ [f l₀ g]) h1, List.getD_append_left' d hj]

theorem foldl_snoc_get {α γ : Type} (f : List α → γ → α) (l₀ : List α) (gs : List γ) (d : α) (dg : γ) {i : ℕ} (hi : i < gs.length) :
    (gs.foldl (fun l g => l ++ [f l g]) l₀).getD (l₀.length + i) d =
      f ((gs.take i).foldl (fun l g => l ++ [f l g]) l₀) (gs.getD i dg) := by
  induction gs generalizing l₀ i with
  | nil => exact absurd hi (by simp)
  | cons g gs ih =>
    rw [List.foldl_cons]
    cases i with
    | zero =>
      show (gs.foldl (fun l g => l ++ [f l g]) (l₀ ++ [f l₀ g])).getD (l₀.length + 0) d = _
      rw [Nat.add_zero, foldl_snoc_prefix f (l₀ ++ [f l₀ g]) gs d (by rw [List.length_append, List.length_singleton]; omega)]
      exact List.getD_append_self l₀ (f l₀ g) d
    | succ i =>
      have hi' : i < gs.length := by simp only [List.length_cons] at hi; omega
      have e1 : l₀.length + (i + 1) = (l₀ ++ [f l₀ g]).length + i := by
        rw [List.length_append, List.length_singleton]; omega
      show (gs.foldl (fun l g => l ++ [f l g]) (l₀ ++ [f l₀ g])).getD (l₀.length + (i + 1)) d = _
      rw [e1, ih (l₀ ++ [f l₀ g]) hi', List.take_succ_cons, List.getD_cons_succ, List.foldl_cons]

theorem foldl_snoc_last {α γ : Type} (f : List α → γ → α) (l₀ : List α) (gs : List γ) (g : γ) (d : α) :
    (List.foldl (fun l g => l ++ [f l g]) l₀ (gs ++ [g])).getLastD d =
      f (List.foldl (fun l g => l ++ [f l g]) l₀ gs) g := by
  rw [List.foldl_append, List.foldl_cons, List.foldl_nil, List.getLastD_append_singleton]

theorem foldl_snoc_take {α γ : Type} (f : List α → γ → α) (l₀ : List α) (gs : List γ) (d : α) (i : ℕ)
    {j : ℕ} (hj : j < l₀.length + i) :
    ((gs.take i).foldl (fun l g => l ++ [f l g]) l₀).getD j d = (gs.foldl (fun l g => l ++ [f l g]) l₀).getD j d := by
  induction gs generalizing l₀ i with
  | nil => rw [List.take_nil]
  | cons g gs ih =>
    cases i with
    | zero =>
      have h1 : j < (l₀ ++ [f l₀ g]).length := by rw [List.length_append, List.length_singleton]; omega
      rw [List.take_zero, List.foldl_nil, List.foldl_cons, ← List.getD_append_left' d hj]
      exact (foldl_snoc_prefix f (l₀ ++ [f l₀ g]) gs d h1).symm
    | succ i =>
      have h2 : j < (l₀ ++ [f l₀ g]).length + i := by
        have h3 : (l₀ ++ [f l₀ g]).length = l₀.length + 1 := by
          rw [List.length_append, List.length_singleton]
        rw [h3]
        omega
      rw [List.take_succ_cons, List.foldl_cons, List.foldl_cons, ih (l₀ ++ [f l₀ g]) i h2]

namespace Param

open Finset

/-! ### Literals, large gates and leaves -/

/-- A literal: the variable `v`, positive if `pos`. -/
structure Lit where
  /-- The variable. -/
  v : ℕ
  /-- Whether the literal is positive. -/
  pos : Bool
  deriving DecidableEq

def Lit.toData (l : Lit) : ℕ × Bool := (l.v, l.pos)

theorem Lit.toData_injective : Function.Injective Lit.toData := by
  rintro ⟨a, b⟩ ⟨c, d⟩ h
  simp only [Lit.toData, Prod.mk.injEq] at h
  rw [h.1, h.2]

instance : Code Lit := Code.via Lit.toData Lit.toData_injective

/-- The value of the literal under the assignment `x`. -/
def Lit.eval (x : ℕ → Bool) (l : Lit) : Bool := (x l.v == l.pos)

/-- The negated literal. -/
def Lit.neg (l : Lit) : Lit := ⟨l.v, !l.pos⟩

/-- A default literal. -/
def Lit.dflt : Lit := ⟨0, true⟩

@[simp] theorem Lit.eval_neg (x : ℕ → Bool) (l : Lit) : l.neg.eval x = !l.eval x := by
  rcases l with ⟨v, b⟩
  cases b <;> simp [Lit.eval, Lit.neg]

theorem Lit.neg_neg (l : Lit) : l.neg.neg = l := by
  rcases l with ⟨v, b⟩
  cases b <;> rfl

/-- A **large gate** in normal form: a product of sums if `pos`, and a sum of products otherwise,
of literals. -/
structure Big where
  /-- Whether the gate is a product of sums. -/
  pos : Bool
  /-- The sums, or the products. -/
  lits : List (List Lit)
  deriving DecidableEq

def Big.toData (b : Big) : Bool × List (List Lit) := (b.pos, b.lits)

theorem Big.toData_injective : Function.Injective Big.toData := by
  rintro ⟨a, b⟩ ⟨c, d⟩ h
  simp only [Big.toData, Prod.mk.injEq] at h
  rw [h.1, h.2]

instance : Code Big := Code.via Big.toData Big.toData_injective

/-- The value of the large gate under `x`. -/
def Big.eval (x : ℕ → Bool) (b : Big) : Bool :=
  bif b.pos then b.lits.all fun s => s.any (Lit.eval x) else b.lits.any fun p => p.all (Lit.eval x)

theorem Big.eval_pos (x : ℕ → Bool) (ss : List (List Lit)) :
    (⟨true, ss⟩ : Big).eval x = (ss.all fun s => s.any (Lit.eval x)) := rfl

theorem Big.eval_sop (x : ℕ → Bool) (ps : List (List Lit)) :
    (⟨false, ps⟩ : Big).eval x = (ps.any fun p => p.all (Lit.eval x)) := rfl

/-- The negation of a large gate, again in normal form. -/
def Big.dual (b : Big) : Big := ⟨!b.pos, b.lits.map fun l => l.map Lit.neg⟩

/-- The width of a large gate: the largest number of its literals in a sum or a product. -/
def Big.width (b : Big) : ℕ := (b.lits.map List.length).foldr max 0

/-- A literal as a degenerate large gate. -/
def Big.lit (l : Lit) : Big := ⟨false, [[l]]⟩

/-- A default large gate. -/
def Big.dflt : Big := ⟨true, []⟩

theorem List.map_neg_neg {l : List Lit} : (l.map Lit.neg).map Lit.neg = l := by
  induction l with
  | nil => rfl
  | cons a l ih => show a.neg.neg :: (l.map Lit.neg).map Lit.neg = a :: l; rw [ih, Lit.neg_neg a]

theorem List.map_map_neg_neg {l : List (List Lit)} :
    (l.map (List.map Lit.neg)).map (List.map Lit.neg) = l := by
  induction l with
  | nil => rfl
  | cons q l ih =>
    show (q.map Lit.neg).map Lit.neg :: (l.map (List.map Lit.neg)).map (List.map Lit.neg) = q :: l
    rw [List.map_neg_neg, ih]

theorem Big.dual_dual (b : Big) : b.dual.dual = b := by
  rcases b with ⟨p, l⟩
  simp only [Big.dual, Bool.not_not]
  exact congrArg _ List.map_map_neg_neg

theorem Big.width_dual (b : Big) : b.dual.width = b.width := by
  rcases b with ⟨p, l⟩
  show (List.map List.length (List.map (List.map Lit.neg) l)).foldr max 0 =
    (List.map List.length l).foldr max 0
  have h : List.map List.length (List.map (List.map Lit.neg) l) = List.map List.length l := by
    rw [List.map_map']
    exact List.map_ext l (fun p => List.length_map Lit.neg)
  rw [h]

theorem Big.width_lit (l : Lit) : (Big.lit l).width = 1 := rfl

theorem Big.width_dflt : Big.dflt.width = 0 := rfl

theorem Big.eval_dual (x : ℕ → Bool) (b : Big) : b.dual.eval x = !b.eval x := by
  rcases b with ⟨p, l⟩
  have h1 : ∀ p : List Lit, (p.map Lit.neg).any (Lit.eval x) = !p.all (Lit.eval x) := by
    intro p
    rw [List.any_map',
      show (fun a : Lit => (Lit.eval x) (Lit.neg a)) = fun a => !(Lit.eval x a) from
        funext fun a => Lit.eval_neg x a]
    exact List.any_neg' (Lit.eval x) p
  have h2 : ∀ s : List Lit, (s.map Lit.neg).all (Lit.eval x) = !s.any (Lit.eval x) := by
    intro s
    rw [List.all_map',
      show (fun a : Lit => (Lit.eval x) (Lit.neg a)) = fun a => !(Lit.eval x a) from
        funext fun a => Lit.eval_neg x a]
    exact List.all_neg' (Lit.eval x) s
  cases p
  · show (l.map (List.map Lit.neg)).all (fun s => s.any (Lit.eval x)) =
      !(l.any fun p => p.all (Lit.eval x))
    rw [List.all_map',
      show (fun a : List Lit => (List.map Lit.neg a).any (Lit.eval x)) =
        fun a => !(a.all (Lit.eval x)) from funext h1]
    exact List.all_neg' (fun p => p.all (Lit.eval x)) l
  · show (l.map (List.map Lit.neg)).any (fun s => s.all (Lit.eval x)) =
      !(l.all fun s => s.any (Lit.eval x))
    rw [List.any_map',
      show (fun a : List Lit => (List.map Lit.neg a).all (Lit.eval x)) =
        fun a => !(a.any (Lit.eval x)) from funext h2]
    exact List.any_neg' (fun s => s.any (Lit.eval x)) l

theorem Big.eval_lit (x : ℕ → Bool) (l : Lit) : (Big.lit l).eval x = l.eval x := by
  simp [Big.lit, Big.eval_sop, Lit.eval]

/-- A leaf of the small gates: the literal `l` if `isBig` is false, and the large gate `g`
otherwise. -/
structure Leaf where
  /-- Whether the leaf is a large gate. -/
  isBig : Bool
  /-- The literal. -/
  l : Lit
  /-- The large gate. -/
  g : Big
  deriving DecidableEq

def Leaf.toData (z : Leaf) : Bool × Lit × Big := (z.isBig, z.l, z.g)

theorem Leaf.toData_injective : Function.Injective Leaf.toData := by
  rintro ⟨a, b, c⟩ ⟨d, e, f⟩ h
  simp only [Leaf.toData, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3⟩ := h
  rw [h1, h2, h3]

instance : Code Leaf := Code.via Leaf.toData Leaf.toData_injective

/-- A literal as a leaf. -/
def Leaf.lit (l : Lit) : Leaf := ⟨false, l, Big.dflt⟩

/-- A large gate as a leaf. -/
def Leaf.gate (g : Big) : Leaf := ⟨true, Lit.dflt, g⟩

/-- A default leaf. -/
def Leaf.dflt : Leaf := Leaf.lit Lit.dflt

/-- The value of the leaf under `x`. -/
def Leaf.eval (x : ℕ → Bool) (z : Leaf) : Bool := bif z.isBig then z.g.eval x else z.l.eval x

/-- The negated leaf. -/
def Leaf.neg (z : Leaf) : Leaf := ⟨z.isBig, z.l.neg, z.g.dual⟩

/-- The leaf as a large gate. -/
def Leaf.toBig (z : Leaf) : Big := bif z.isBig then z.g else Big.lit z.l

theorem Leaf.eval_lit (x : ℕ → Bool) (l : Lit) : (Leaf.lit l).eval x = l.eval x := rfl

theorem Leaf.eval_gate (x : ℕ → Bool) (g : Big) : (Leaf.gate g).eval x = g.eval x := rfl

theorem Leaf.eval_neg (x : ℕ → Bool) (z : Leaf) : z.neg.eval x = !(z.eval x) := by
  rcases z with ⟨b, l, g⟩
  cases b <;> simp [Leaf.neg, Leaf.eval, Lit.eval_neg, Big.eval_dual]

theorem Leaf.isBig_neg (z : Leaf) : z.neg.isBig = z.isBig := rfl

theorem Leaf.l_neg (z : Leaf) : z.neg.l = z.l.neg := rfl

theorem Leaf.g_neg (z : Leaf) : z.neg.g = z.g.dual := rfl

theorem Leaf.neg_neg (z : Leaf) : z.neg.neg = z := by
  show Leaf.mk z.isBig z.l.neg.neg z.g.dual.dual = z
  rw [Lit.neg_neg, Big.dual_dual]

theorem Leaf.isBig_lit (l : Lit) : (Leaf.lit l).isBig = false := rfl

theorem Leaf.isBig_gate (g : Big) : (Leaf.gate g).isBig = true := rfl

theorem Leaf.toBig_lit (l : Lit) : (Leaf.lit l).toBig = Big.lit l := rfl

theorem Leaf.toBig_gate (g : Big) : (Leaf.gate g).toBig = g := rfl

theorem Leaf.eval_toBig (x : ℕ → Bool) (z : Leaf) : z.toBig.eval x = z.eval x := by
  rcases z with ⟨b, l, g⟩
  cases b <;> simp [Leaf.toBig, Leaf.eval, Big.eval_lit]

theorem Leaf.width_lit (l : Lit) : (Leaf.lit l).g.width = 0 := rfl

theorem Leaf.agrees_of_below {n : ℕ} {z : Leaf} (hv : z.isBig = true ∨ z.l.v < n)
    (hg : ∀ s ∈ z.g.lits, ∀ l ∈ s, l.v < n) {x y : ℕ → Bool} (hxy : ∀ v, v < n → x v = y v) :
    z.eval x = z.eval y := by
  have hl : ∀ l : Lit, l.v < n → l.eval x = l.eval y := fun l hl => by
    show (x l.v == l.pos) = _
    rw [hxy l.v hl]
    rfl
  have hgxy : z.g.eval x = z.g.eval y := by
    unfold Big.eval
    by_cases hp : z.g.pos = true
    · rw [hp]
      exact List.all_congr_mem fun s hs => List.any_congr_mem fun l hll => hl l (hg s hs l hll)
    · have hp' : z.g.pos = false := by
        simp at hp
        exact hp
      rw [hp']
      exact List.any_congr_mem fun s hs => List.all_congr_mem fun l hll => hl l (hg s hs l hll)
  show (bif z.isBig then z.g.eval x else z.l.eval x) = (bif z.isBig then z.g.eval y else z.l.eval y)
  by_cases hb : z.isBig = true
  · rw [hb, hgxy]
    rfl
  · have hb' : z.isBig = false := by
      simp at hb
      exact hb
    rw [hb', hl z.l (hv.resolve_left hb)]
    rfl

/-! ### Conjunctions of disjunctions -/

/-- The value of a conjunction of disjunctions of leaves. -/
def cnfEval (x : ℕ → Bool) (c : List (List Leaf)) : Bool := c.all fun cl => cl.any (Leaf.eval x)

/-- The value of a disjunction of conjunctions of leaves. -/
def dnfEval (x : ℕ → Bool) (d : List (List Leaf)) : Bool := d.any fun t => t.all (Leaf.eval x)

theorem cnfEval_append (x : ℕ → Bool) (c d : List (List Leaf)) :
    cnfEval x (c ++ d) = (cnfEval x c && cnfEval x d) := by
  simp [cnfEval, List.all_append]

theorem dnfEval_append (x : ℕ → Bool) (d e : List (List Leaf)) :
    dnfEval x (d ++ e) = (dnfEval x d || dnfEval x e) := by
  simp [dnfEval, List.any_append]

/-- The clauses `a ++ b` for `a ∈ c` and `b ∈ d`. -/
def joinLists (c d : List (List Leaf)) : List (List Leaf) := (c ×ˢ d).map fun z => z.1 ++ z.2

/-- `joinLists c d` is the conjunction of `a ∨ b` over `a ∈ c` and `b ∈ d`: the distribution of
the disjunction of the two conjunctions. -/
theorem cnfEval_join (x : ℕ → Bool) (c d : List (List Leaf)) :
    cnfEval x (joinLists c d) = (cnfEval x c || cnfEval x d) := by
  unfold joinLists
  induction c with
  | nil => rfl
  | cons cl c ih =>
    rw [List.product_cons, List.map_append, List.map_map' _ _ _, cnfEval_append, ih]
    have h1 : cnfEval x (d.map fun b => cl ++ b) = ((cl.any (Leaf.eval x)) || cnfEval x d) := by
      show (d.map fun b => cl ++ b).all (fun c => c.any (Leaf.eval x)) = _
      rw [List.all_map']
      simp only [List.any_append]
      exact List.all_or _ _ _
    rw [h1]
    have h2 : cnfEval x (cl :: c) = (cl.any (Leaf.eval x) && cnfEval x c) := rfl
    rw [h2]
    cases cl.any (Leaf.eval x) <;> cases cnfEval x c <;> cases cnfEval x d <;> rfl

/-- `joinLists d e` is the disjunction of `a ∧ b` over `a ∈ d` and `b ∈ e`: the distribution of
the conjunction of the two disjunctions. -/
theorem dnfEval_join (x : ℕ → Bool) (d e : List (List Leaf)) :
    dnfEval x (joinLists d e) = (dnfEval x d && dnfEval x e) := by
  unfold joinLists
  induction d with
  | nil => rfl
  | cons t d ih =>
    rw [List.product_cons, List.map_append, List.map_map' _ _ _, dnfEval_append, ih]
    have h1 : dnfEval x (e.map fun b => t ++ b) = ((t.all (Leaf.eval x)) && dnfEval x e) := by
      show (e.map fun b => t ++ b).any (fun c => c.all (Leaf.eval x)) = _
      rw [List.any_map']
      simp only [List.all_append]
      exact List.any_and _ _ _
    rw [h1]
    have h2 : dnfEval x (t :: d) = (t.all (Leaf.eval x) || dnfEval x d) := rfl
    rw [h2]
    cases t.all (Leaf.eval x) <;> cases dnfEval x d <;> cases dnfEval x e <;> rfl

theorem cnfEval_neg (x : ℕ → Bool) (d : List (List Leaf)) :
    cnfEval x (d.map fun t => t.map Leaf.neg) = !dnfEval x d := by
  have h : ∀ t : List Leaf, (t.map Leaf.neg).any (Leaf.eval x) = !t.all (Leaf.eval x) := by
    intro t
    rw [List.any_map',
      show (fun a : Leaf => (Leaf.eval x) (Leaf.neg a)) = fun a => !(Leaf.eval x a) from
        funext fun a => Leaf.eval_neg x a]
    exact List.any_neg' (Leaf.eval x) t
  show (d.map fun t => t.map Leaf.neg).all (fun cl => cl.any (Leaf.eval x)) =
    !(d.any fun t => t.all (Leaf.eval x))
  rw [List.all_map',
    show (fun t : List Leaf => (t.map Leaf.neg).any (Leaf.eval x)) =
      fun t => !(t.all (Leaf.eval x)) from funext h]
  exact List.all_neg' (fun t => t.all (Leaf.eval x)) d

theorem dnfEval_neg (x : ℕ → Bool) (c : List (List Leaf)) :
    dnfEval x (c.map fun cl => cl.map Leaf.neg) = !cnfEval x c := by
  have h : ∀ cl : List Leaf, (cl.map Leaf.neg).all (Leaf.eval x) = !cl.any (Leaf.eval x) := by
    intro cl
    rw [List.all_map',
      show (fun a : Leaf => (Leaf.eval x) (Leaf.neg a)) = fun a => !(Leaf.eval x a) from
        funext fun a => Leaf.eval_neg x a]
    exact List.all_neg' (Leaf.eval x) cl
  show (c.map fun cl => cl.map Leaf.neg).any (fun t => t.all (Leaf.eval x)) =
    !(c.all fun cl => cl.any (Leaf.eval x))
  rw [List.any_map',
    show (fun cl : List Leaf => (cl.map Leaf.neg).all (Leaf.eval x)) =
      fun cl => !(cl.any (Leaf.eval x)) from funext h]
  exact List.any_neg' (fun cl => cl.any (Leaf.eval x)) c

theorem List.length_joinLists (c d : List (List Leaf)) :
    (joinLists c d).length = c.length * d.length := by
  simp [joinLists, List.length_map, List.length_product]

theorem List.mem_joinLists {c d : List (List Leaf)} {z : List Leaf} :
    z ∈ joinLists c d ↔ ∃ a ∈ c, ∃ b ∈ d, z = a ++ b := by
  constructor
  · intro h
    simp only [joinLists, List.mem_map] at h
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := h
    rw [List.mem_product] at hab
    exact ⟨a, hab.1, b, hab.2, rfl⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact List.mem_map.2 ⟨(a, b), List.mem_product.2 ⟨ha, hb⟩, rfl⟩

/-! ### The leaves of lists of clauses -/

/-- Every leaf of every clause of `c` has the property `P`. -/
def Leaves (P : Leaf → Prop) (c : List (List Leaf)) : Prop := ∀ t ∈ c, ∀ z ∈ t, P z

theorem Leaves.append {P : Leaf → Prop} {c d : List (List Leaf)} (hc : Leaves P c) (hd : Leaves P d) :
    Leaves P (c ++ d) := by
  intro t ht
  rcases List.mem_append.1 ht with ht | ht
  · exact hc t ht
  · exact hd t ht

theorem Leaves.joinLists {P : Leaf → Prop} {c d : List (List Leaf)} (hc : Leaves P c) (hd : Leaves P d) :
    Leaves P (joinLists c d) := by
  intro t ht
  obtain ⟨a, ha, b, hb, rfl⟩ := List.mem_joinLists.1 ht
  intro z hz
  rcases List.mem_append.1 hz with hz | hz
  · exact hc a ha z hz
  · exact hd b hb z hz

theorem Leaves.map_neg {P Q : Leaf → Prop} (h : ∀ z, P z → Q z.neg) {c : List (List Leaf)}
    (hc : Leaves P c) : Leaves Q (c.map fun t => t.map Leaf.neg) := by
  intro t ht
  obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ht
  intro z hz
  obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hz
  exact h w (hc u hu w hw)

/-! ### Profiles -/

/-- **The profile of a node**: a conjunction of disjunctions of leaves and a disjunction of
conjunctions of leaves, with the same value. The flag `pure` says that no genuine large gate
occurs, so that the profile may feed a large gate. -/
structure Prof where
  /-- The clauses. -/
  cnf : List (List Leaf)
  /-- The terms. -/
  dnf : List (List Leaf)
  /-- No genuine large gate occurs. -/
  pure : Bool
  deriving DecidableEq

def Prof.toData (p : Prof) : (List (List Leaf) × List (List Leaf)) × Bool := ((p.cnf, p.dnf), p.pure)

theorem Prof.toData_injective : Function.Injective Prof.toData := by
  rintro ⟨a, b, c⟩ ⟨d, e, f⟩ h
  simp only [Prof.toData, Prod.mk.injEq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  rw [h1, h2, h3]

instance : Code Prof := Code.via Prof.toData Prof.toData_injective

/-- A default profile. -/
def Prof.dflt : Prof := ⟨[], [], true⟩

/-- The value of the profile: that of its clauses. -/
def Prof.eval (x : ℕ → Bool) (p : Prof) : Bool := Param.cnfEval x p.cnf

/-- The value of its terms. -/
def Prof.dnfEval (x : ℕ → Bool) (p : Prof) : Bool := Param.dnfEval x p.dnf

/-- The two halves of the profile have the same value under every assignment. -/
def Prof.Balanced (p : Prof) : Prop := ∀ x : ℕ → Bool, p.dnfEval x = p.eval x

/-- Every leaf of the profile has the property `P`. -/
def Prof.Leaves (P : Leaf → Prop) (p : Prof) : Prop := Param.Leaves P p.cnf ∧ Param.Leaves P p.dnf

/-- Every leaf is a literal. -/
def Prof.Lits (p : Prof) : Prop := p.Leaves fun z => z.isBig = false

/-- The sizes are bounded by `2 ^ w` clauses and terms, of at most `w` leaves whose large gates
have width at most `w`. -/
def Prof.Good (w : ℕ) (p : Prof) : Prop :=
  p.cnf.length ≤ 2 ^ w ∧ p.dnf.length ≤ 2 ^ w ∧ (∀ cl ∈ p.cnf ++ p.dnf, cl.length ≤ w) ∧
    p.Leaves fun z => z.g.width ≤ w

/-- All the variables of the profile are below `n`. -/
def Prof.Below (n : ℕ) (p : Prof) : Prop :=
  p.Leaves fun z => (z.isBig = true ∨ z.l.v < n) ∧ ∀ s ∈ z.g.lits, ∀ l ∈ s, l.v < n

/-- The value depends only on the variables below `n`. -/
def Prof.Agrees (n : ℕ) (p : Prof) : Prop :=
  ∀ x y : ℕ → Bool, (∀ v, v < n → x v = y v) → p.eval x = p.eval y

/-- A literal. -/
def Prof.litP (l : Lit) : Prof := ⟨[[Leaf.lit l]], [[Leaf.lit l]], true⟩

/-- A genuine large gate. -/
def Prof.bigP (b : Big) : Prof := ⟨[[Leaf.gate b]], [[Leaf.gate b]], false⟩

/-- The conjunction of two profiles. -/
def Prof.andP (p q : Prof) : Prof := ⟨p.cnf ++ q.cnf, joinLists p.dnf q.dnf, p.pure && q.pure⟩

/-- The disjunction of two profiles. -/
def Prof.orP (p q : Prof) : Prof := ⟨joinLists p.cnf q.cnf, p.dnf ++ q.dnf, p.pure && q.pure⟩

/-- The negation of a profile. -/
def Prof.negP (p : Prof) : Prof :=
  ⟨p.dnf.map fun t => t.map Leaf.neg, p.cnf.map fun cl => cl.map Leaf.neg, p.pure⟩

/-- A large `and` gate: the product of the clauses of its inputs. -/
def Prof.bigAnd (ps : List Prof) : Big :=
  ⟨true, ps.flatMap fun q => q.cnf.map fun cl => cl.map Leaf.l⟩

/-- A large `or` gate: the sum of the terms of its inputs. -/
def Prof.bigOr (ps : List Prof) : Big :=
  ⟨false, ps.flatMap fun q => q.dnf.map fun t => t.map Leaf.l⟩

/-! #### The values of the operations -/

theorem Prof.eval_litP (x : ℕ → Bool) (l : Lit) : (Prof.litP l).eval x = l.eval x := by
  simp [Prof.eval, Prof.litP, Param.cnfEval, Leaf.lit, Leaf.eval]

theorem Prof.dnfEval_litP (x : ℕ → Bool) (l : Lit) : (Prof.litP l).dnfEval x = l.eval x := by
  simp [Prof.dnfEval, Prof.litP, Param.dnfEval, Leaf.lit, Leaf.eval]

theorem Prof.eval_bigP (x : ℕ → Bool) (b : Big) : (Prof.bigP b).eval x = b.eval x := by
  simp [Prof.eval, Prof.bigP, Param.cnfEval, Leaf.gate, Leaf.eval]

theorem Prof.dnfEval_bigP (x : ℕ → Bool) (b : Big) : (Prof.bigP b).dnfEval x = b.eval x := by
  simp [Prof.dnfEval, Prof.bigP, Param.dnfEval, Leaf.gate, Leaf.eval]

theorem Prof.eval_andP (x : ℕ → Bool) (p q : Prof) :
    (Prof.andP p q).eval x = (p.eval x && q.eval x) := cnfEval_append x p.cnf q.cnf

theorem Prof.dnfEval_andP (x : ℕ → Bool) (p q : Prof) :
    (Prof.andP p q).dnfEval x = (p.dnfEval x && q.dnfEval x) := dnfEval_join x p.dnf q.dnf

theorem Prof.eval_orP (x : ℕ → Bool) (p q : Prof) :
    (Prof.orP p q).eval x = (p.eval x || q.eval x) := cnfEval_join x p.cnf q.cnf

theorem Prof.dnfEval_orP (x : ℕ → Bool) (p q : Prof) :
    (Prof.orP p q).dnfEval x = (p.dnfEval x || q.dnfEval x) := dnfEval_append x p.dnf q.dnf

theorem Prof.eval_negP (x : ℕ → Bool) (p : Prof) : (Prof.negP p).eval x = !p.dnfEval x :=
  cnfEval_neg x p.dnf

theorem Prof.dnfEval_negP (x : ℕ → Bool) (p : Prof) : (Prof.negP p).dnfEval x = !p.eval x :=
  dnfEval_neg x p.cnf

/-- A clause of a profile of literals, as a sum of its literals, has the value of the clause. -/
theorem Prof.cnf_lit_sum (x : ℕ → Bool) {p : Prof} (hp : Param.Leaves (fun z => z.isBig = false) p.cnf)
    (cl : List Leaf) (hcl : cl ∈ p.cnf) :
    (cl.map Leaf.l).any (Lit.eval x) = cl.any (Leaf.eval x) := by
  rw [List.any_map']
  refine List.any_congr_mem fun z hz => ?_
  have h : z.isBig = false := hp cl hcl z hz
  show (Lit.eval x) z.l = (bif z.isBig then _ else _)
  rw [h]
  rfl

/-- A term of a profile of literals, as a product of its literals, has the value of the term. -/
theorem Prof.dnf_lit_prod (x : ℕ → Bool) {p : Prof} (hp : Param.Leaves (fun z => z.isBig = false) p.dnf)
    (t : List Leaf) (ht : t ∈ p.dnf) :
    (t.map Leaf.l).all (Lit.eval x) = t.all (Leaf.eval x) := by
  rw [List.all_map']
  refine List.all_congr_mem fun z hz => ?_
  have h : z.isBig = false := hp t ht z hz
  show (Lit.eval x) z.l = (bif z.isBig then _ else _)
  rw [h]
  rfl

/-- The value of a large `and` gate over inputs whose leaves are literals. -/
theorem Prof.eval_bigAnd (x : ℕ → Bool) {ps : List Prof} (h : ∀ q ∈ ps, q.Lits) :
    (Prof.bigAnd ps).eval x = ps.all (Prof.eval x) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    have hp : p.Lits := h p (List.mem_cons_self ..)
    have hps : ∀ q ∈ ps, q.Lits := fun q hq => h q (List.mem_cons_of_mem _ hq)
    show ((p.cnf.map fun cl => cl.map Leaf.l) ++
        ps.flatMap fun q => q.cnf.map fun cl => cl.map Leaf.l).all (fun s => s.any (Lit.eval x)) = _
    have e2 : (ps.flatMap fun q => q.cnf.map fun cl => cl.map Leaf.l).all (fun s => s.any (Lit.eval x)) =
        Big.eval x (Prof.bigAnd ps) := rfl
    rw [List.all_append, e2, ih hps]
    have e1 : (p.cnf.map fun cl => cl.map Leaf.l).all (fun s => s.any (Lit.eval x)) = p.eval x := by
      show _ = Param.cnfEval x p.cnf
      rw [List.all_map']
      exact List.all_congr_mem fun cl hcl => Prof.cnf_lit_sum x hp.1 cl hcl
    rw [e1]
    rfl

/-- The value of a large `or` gate over inputs whose leaves are literals. -/
theorem Prof.dnfEval_bigOr (x : ℕ → Bool) {ps : List Prof} (h : ∀ q ∈ ps, q.Lits) :
    (Prof.bigOr ps).eval x = ps.any (Prof.dnfEval x) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    have hp : p.Lits := h p (List.mem_cons_self ..)
    have hps : ∀ q ∈ ps, q.Lits := fun q hq => h q (List.mem_cons_of_mem _ hq)
    show ((p.dnf.map fun t => t.map Leaf.l) ++
        ps.flatMap fun q => q.dnf.map fun t => t.map Leaf.l).any (fun s => s.all (Lit.eval x)) = _
    have e2 : (ps.flatMap fun q => q.dnf.map fun t => t.map Leaf.l).any (fun s => s.all (Lit.eval x)) =
        Big.eval x (Prof.bigOr ps) := rfl
    rw [List.any_append, e2, ih hps]
    have e1 : (p.dnf.map fun t => t.map Leaf.l).any (fun s => s.all (Lit.eval x)) = p.dnfEval x := by
      show _ = Param.dnfEval x p.dnf
      rw [List.any_map']
      exact List.any_congr_mem fun t ht => Prof.dnf_lit_prod x hp.2 t ht
    rw [e1]
    rfl

/-! #### The invariants of the operations -/

theorem Prof.balanced_litP (l : Lit) : (Prof.litP l).Balanced := fun x => by
  rw [Prof.dnfEval_litP, Prof.eval_litP]

theorem Prof.balanced_bigP (b : Big) : (Prof.bigP b).Balanced := fun x => by
  rw [Prof.dnfEval_bigP, Prof.eval_bigP]

theorem Prof.balanced_andP {p q : Prof} (hp : p.Balanced) (hq : q.Balanced) :
    (Prof.andP p q).Balanced := fun x => by
  rw [Prof.dnfEval_andP, Prof.eval_andP, hp x, hq x]

theorem Prof.balanced_orP {p q : Prof} (hp : p.Balanced) (hq : q.Balanced) :
    (Prof.orP p q).Balanced := fun x => by
  rw [Prof.dnfEval_orP, Prof.eval_orP, hp x, hq x]

theorem Prof.balanced_negP {p : Prof} (hp : p.Balanced) : (Prof.negP p).Balanced := fun x => by
  rw [Prof.dnfEval_negP, Prof.eval_negP, hp x]

theorem Prof.lits_litP (l : Lit) : (Prof.litP l).Lits := by
  refine ⟨?_, ?_⟩ <;> intro t ht <;> have := List.mem_singleton.1 ht <;> subst this <;>
    intro z hz <;> have := List.mem_singleton.1 hz <;> subst this <;> rfl

theorem Prof.lits_andP {p q : Prof} (hp : p.Lits) (hq : q.Lits) : (Prof.andP p q).Lits :=
  ⟨hp.1.append hq.1, hp.2.joinLists hq.2⟩

theorem Prof.lits_orP {p q : Prof} (hp : p.Lits) (hq : q.Lits) : (Prof.orP p q).Lits :=
  ⟨hp.1.joinLists hq.1, hp.2.append hq.2⟩

theorem Prof.lits_negP {p : Prof} (hp : p.Lits) : (Prof.negP p).Lits :=
  ⟨hp.2.map_neg fun _ hz => hz, hp.1.map_neg fun _ hz => hz⟩

theorem Prof.leaves_negP {P : Leaf → Prop} {p : Prof} (h : ∀ z, P z → P z.neg) (hp : p.Leaves P) :
    (Prof.negP p).Leaves P :=
  ⟨hp.2.map_neg h, hp.1.map_neg h⟩

theorem Prof.leaves_andP {P : Leaf → Prop} {p q : Prof} (hp : p.Leaves P) (hq : q.Leaves P) :
    (Prof.andP p q).Leaves P :=
  ⟨hp.1.append hq.1, hp.2.joinLists hq.2⟩

theorem Prof.leaves_orP {P : Leaf → Prop} {p q : Prof} (hp : p.Leaves P) (hq : q.Leaves P) :
    (Prof.orP p q).Leaves P :=
  ⟨hp.1.joinLists hq.1, hp.2.append hq.2⟩

theorem Prof.agrees_of_below {n : ℕ} {p : Prof} (h : p.Below n) : p.Agrees n := by
  obtain ⟨h1, h2⟩ := h
  intro x y hxy
  show Param.cnfEval x p.cnf = Param.cnfEval y p.cnf
  exact List.all_congr_mem fun cl hcl => List.any_congr_mem fun z hz =>
    Leaf.agrees_of_below (h1 cl hcl z hz).1 (h1 cl hcl z hz).2 hxy

theorem Prof.agrees_andP {n : ℕ} {p q : Prof} (hp : p.Agrees n) (hq : q.Agrees n) :
    (Prof.andP p q).Agrees n := by
  intro x y hxy
  rw [Prof.eval_andP, Prof.eval_andP, hp x y hxy, hq x y hxy]

theorem Prof.agrees_orP {n : ℕ} {p q : Prof} (hp : p.Agrees n) (hq : q.Agrees n) :
    (Prof.orP p q).Agrees n := by
  intro x y hxy
  rw [Prof.eval_orP, Prof.eval_orP, hp x y hxy, hq x y hxy]

theorem Prof.agrees_negP {n : ℕ} {p : Prof} (hp : p.Agrees n) (hb : p.Balanced) :
    (Prof.negP p).Agrees n := by
  intro x y hxy
  rw [Prof.eval_negP, Prof.eval_negP, hb x, hb y, hp x y hxy]

theorem Prof.below_litP {n : ℕ} {l : Lit} (hl : l.v < n) : (Prof.litP l).Below n := by
  refine ⟨?_, ?_⟩ <;> intro t ht <;> have := List.mem_singleton.1 ht <;> subst this <;>
    intro z hz <;> have := List.mem_singleton.1 hz <;> subst this <;>
    exact ⟨Or.inr hl, by intro s hs; exact absurd hs (by simp [Leaf.lit, Big.dflt])⟩

theorem Prof.below_andP {n : ℕ} {p q : Prof} (hp : p.Below n) (hq : q.Below n) :
    (Prof.andP p q).Below n := Prof.leaves_andP hp hq

theorem Prof.below_orP {n : ℕ} {p q : Prof} (hp : p.Below n) (hq : q.Below n) :
    (Prof.orP p q).Below n := Prof.leaves_orP hp hq

theorem Prof.below_negP {n : ℕ} {p : Prof} (hp : p.Below n) : (Prof.negP p).Below n := by
  refine Prof.leaves_negP (fun z hz => ⟨hz.1, ?_⟩) hp
  intro s hs
  obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hs
  intro l hl
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hl
  exact hz.2 u hu a ha

/-! #### The sizes -/

theorem Prof.Good.mono {w w' : ℕ} {p : Prof} (h : p.Good w) (hw : w ≤ w') : p.Good w' := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h1.trans (Nat.pow_le_pow_right (by omega) hw), h2.trans (Nat.pow_le_pow_right (by omega) hw),
    fun cl hcl => (h3 cl hcl).trans hw,
    ⟨fun t ht z hz => ((h4.1 t ht z hz).trans hw), fun t ht z hz => ((h4.2 t ht z hz).trans hw)⟩⟩

theorem Prof.good_litP {w : ℕ} (hw : 1 ≤ w) (l : Lit) : (Prof.litP l).Good w := by
  refine ⟨le_trans (by simp [Prof.litP]) (Nat.one_le_pow _ _ (by omega)),
    le_trans (by simp [Prof.litP]) (Nat.one_le_pow _ _ (by omega)), ?_, ⟨?_, ?_⟩⟩
  · intro cl hcl
    rcases List.mem_append.1 hcl with h | h
    · have := List.mem_singleton.1 h
      subst this
      simpa using hw
    · have := List.mem_singleton.1 h
      subst this
      simpa using hw
  · intro t ht z hz
    have := List.mem_singleton.1 ht
    subst this
    have := List.mem_singleton.1 hz
    subst this
    exact (le_of_eq Big.width_dflt).trans (Nat.zero_le _)
  · intro t ht z hz
    have := List.mem_singleton.1 ht
    subst this
    have := List.mem_singleton.1 hz
    subst this
    exact (le_of_eq Big.width_dflt).trans (Nat.zero_le _)

theorem Prof.good_negP {w : ℕ} {p : Prof} (h : p.Good w) : (Prof.negP p).Good w := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨by simp [Prof.negP, List.length_map]; exact h2, by simp [Prof.negP, List.length_map]; exact h1, ?_,
    Prof.leaves_negP (fun z hz => by
      show z.g.dual.width ≤ w
      rw [Big.width_dual]
      exact hz) h4⟩
  intro cl hcl
  rcases List.mem_append.1 hcl with hcl | hcl
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hcl
    have := h3 t (List.mem_append_right _ ht)
    rwa [List.length_map]
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hcl
    have := h3 t (List.mem_append_left _ ht)
    rwa [List.length_map]

theorem Prof.good_andP {w w' : ℕ} {p q : Prof} (hw : 1 ≤ w) (hw' : 2 * w ≤ w')
    (hp : p.Good w) (hq : q.Good w) : (Prof.andP p q).Good w' := by
  obtain ⟨a1, a2, a3, a4⟩ := hp
  obtain ⟨b1, b2, b3, b4⟩ := hq
  have hmul : 2 ^ w * 2 ^ w ≤ 2 ^ w' := by
    rw [← Nat.pow_add]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have hadd : 2 ^ w + 2 ^ w ≤ 2 ^ w' := by
    have h1 : 2 ^ (w + 1) ≤ 2 ^ w' := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 := Nat.pow_succ 2 w
    omega
  simp only [Prof.andP]
  refine ⟨by rw [List.length_append]; omega, ?_, ?_, ?_⟩
  · rw [List.length_joinLists]
    exact (Nat.mul_le_mul a2 b2).trans hmul
  · intro cl hcl
    rcases List.mem_append.1 hcl with hcl | hcl
    · rcases List.mem_append.1 hcl with hc | hc
      · exact (a3 cl (List.mem_append_left _ hc)).trans (by omega)
      · exact (b3 cl (List.mem_append_left _ hc)).trans (by omega)
    · obtain ⟨a, ha, b, hb, rfl⟩ := List.mem_joinLists.1 hcl
      have ha' := a3 a (List.mem_append_right _ ha)
      have hb' := b3 b (List.mem_append_right _ hb)
      rw [List.length_append]
      omega
  · exact Prof.leaves_andP (⟨fun t ht z hz => (a4.1 t ht z hz).trans (by omega), fun t ht z hz => (a4.2 t ht z hz).trans (by omega)⟩)
      (⟨fun t ht z hz => (b4.1 t ht z hz).trans (by omega), fun t ht z hz => (b4.2 t ht z hz).trans (by omega)⟩)

theorem Prof.good_orP {w w' : ℕ} {p q : Prof} (hw : 1 ≤ w) (hw' : 2 * w ≤ w')
    (hp : p.Good w) (hq : q.Good w) : (Prof.orP p q).Good w' := by
  obtain ⟨a1, a2, a3, a4⟩ := hp
  obtain ⟨b1, b2, b3, b4⟩ := hq
  have hmul : 2 ^ w * 2 ^ w ≤ 2 ^ w' := by
    rw [← Nat.pow_add]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have hadd : 2 ^ w + 2 ^ w ≤ 2 ^ w' := by
    have h1 : 2 ^ (w + 1) ≤ 2 ^ w' := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 := Nat.pow_succ 2 w
    omega
  simp only [Prof.orP]
  refine ⟨?_, by rw [List.length_append]; omega, ?_, ?_⟩
  · rw [List.length_joinLists]
    exact (Nat.mul_le_mul a1 b1).trans hmul
  · intro cl hcl
    rcases List.mem_append.1 hcl with hcl | hcl
    · obtain ⟨a, ha, b, hb, rfl⟩ := List.mem_joinLists.1 hcl
      have ha' := a3 a (List.mem_append_left _ ha)
      have hb' := b3 b (List.mem_append_left _ hb)
      rw [List.length_append]
      omega
    · rcases List.mem_append.1 hcl with hc | hc
      · exact (a3 cl (List.mem_append_right _ hc)).trans (by omega)
      · exact (b3 cl (List.mem_append_right _ hc)).trans (by omega)
  · exact Prof.leaves_orP (⟨fun t ht z hz => (a4.1 t ht z hz).trans (by omega), fun t ht z hz => (a4.2 t ht z hz).trans (by omega)⟩)
      (⟨fun t ht z hz => (b4.1 t ht z hz).trans (by omega), fun t ht z hz => (b4.2 t ht z hz).trans (by omega)⟩)

theorem Prof.width_bigAnd {w : ℕ} {ps : List Prof} (h : ∀ q ∈ ps, q.Good w) :
    (Prof.bigAnd ps).width ≤ w := by
  refine List.le_foldr_max ?_
  intro s hs
  obtain ⟨q, hq, hs'⟩ := List.mem_flatMap.1 hs
  obtain ⟨cl, hcl, rfl⟩ := List.mem_map.1 hs'
  have := ((h q hq).2.2.1) cl (List.mem_append_left _ hcl)
  rwa [List.length_map]

theorem Prof.width_bigOr {w : ℕ} {ps : List Prof} (h : ∀ q ∈ ps, q.Good w) :
    (Prof.bigOr ps).width ≤ w := by
  refine List.le_foldr_max ?_
  intro s hs
  obtain ⟨q, hq, hs'⟩ := List.mem_flatMap.1 hs
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hs'
  have := ((h q hq).2.2.1) t (List.mem_append_right _ ht)
  rwa [List.length_map]

theorem Prof.good_bigAnd {w w' : ℕ} {ps : List Prof} (hw : w ≤ w') (hw' : 1 ≤ w')
    (hps : ∀ q ∈ ps, q.Good w) : (Prof.bigP (Prof.bigAnd ps)).Good w' := by
  have h1 : 1 ≤ 2 ^ w' := Nat.one_le_pow _ _ (by omega)
  refine ⟨by simp [Prof.bigP]; omega, by simp [Prof.bigP]; omega, ?_, ?_⟩
  · intro cl hcl
    rcases List.mem_append.1 hcl with h | h
    · have := List.mem_singleton.1 h
      subst this
      simpa using hw'
    · have := List.mem_singleton.1 h
      subst this
      simpa using hw'
  · refine ⟨?_, ?_⟩ <;> intro t ht <;> have := List.mem_singleton.1 ht <;> subst this <;>
      intro z hz <;> have := List.mem_singleton.1 hz <;> subst this <;>
      exact (Prof.width_bigAnd hps).trans hw

theorem Prof.good_bigOr {w w' : ℕ} {ps : List Prof} (hw : w ≤ w') (hw' : 1 ≤ w')
    (hps : ∀ q ∈ ps, q.Good w) : (Prof.bigP (Prof.bigOr ps)).Good w' := by
  have h1 : 1 ≤ 2 ^ w' := Nat.one_le_pow _ _ (by omega)
  refine ⟨by simp [Prof.bigP]; omega, by simp [Prof.bigP]; omega, ?_, ?_⟩
  · intro cl hcl
    rcases List.mem_append.1 hcl with h | h
    · have := List.mem_singleton.1 h
      subst this
      simpa using hw'
    · have := List.mem_singleton.1 h
      subst this
      simpa using hw'
  · refine ⟨?_, ?_⟩ <;> intro t ht <;> have := List.mem_singleton.1 ht <;> subst this <;>
      intro z hz <;> have := List.mem_singleton.1 hz <;> subst this <;>
      exact (Prof.width_bigOr hps).trans hw

/-! ### The profile of a gate -/

/-- A default gate. -/
def Gate.dflt : Gate := ⟨.and, []⟩

theorem GateKind.toNat_and : GateKind.toNat .and = 0 := rfl
theorem GateKind.toNat_or : GateKind.toNat .or = 1 := rfl
theorem GateKind.toNat_not : GateKind.toNat .not = 2 := rfl

/-- The flag of a gate that is the node `n + i` and is well formed: it reads only earlier nodes, at
least one, and a `not` gate reads exactly one. -/
def gateOK (n i : ℕ) (g : Gate) : Bool :=
  g.ins.all (fun j => decide (j < n + i)) && decide (0 < g.ins.length) &&
    (decide (g.kind.toNat = 2) → decide (g.ins.length = 1))

theorem gateOK_iff (n i : ℕ) (g : Gate) :
    gateOK n i g = true ↔ ((∀ j ∈ g.ins, j < n + i) ∧ 0 < g.ins.length ∧
      (g.kind = .not → g.ins.length = 1)) := by
  rcases g with ⟨k, ins⟩
  cases k <;> simp [gateOK, GateKind.toNat_and, GateKind.toNat_or, GateKind.toNat_not]
  tauto

/-- The profile of the gate `g` reading nodes with the profiles `ps`, and a flag. A `not` gate
negates. An `and` or `or` gate with one input is the identity, with two inputs it combines the two
profiles by distribution, and with three or more inputs it is a large gate: the product of the
clauses of its inputs, or the sum of their terms. The last is possible only if the inputs are pure,
since otherwise two large gates lie on one path. -/
def profGate (g : Gate) (ps : List Prof) : Prof × Bool :=
  if g.kind.toNat = 2 then
    if ps.length = 1 then (Prof.negP (ps.getD 0 Prof.dflt), true) else (Prof.dflt, false)
  else if ps.length = 1 then (ps.getD 0 Prof.dflt, true)
  else if ps.length = 2 then
    if g.kind.toNat = 0 then
      (Prof.andP (ps.getD 0 Prof.dflt) (ps.getD 1 Prof.dflt), true)
    else (Prof.orP (ps.getD 0 Prof.dflt) (ps.getD 1 Prof.dflt), true)
  else if 2 < ps.length then
    if ps.all Prof.pure then
      (Prof.bigP (if g.kind.toNat = 0 then Prof.bigAnd ps else Prof.bigOr ps), true)
    else (Prof.dflt, false)
  else (Prof.dflt, false)

/-- Only the kind of the gate matters. -/
theorem profGate_kind (k : GateKind) (ins : List ℕ) (ps : List Prof) :
    profGate ⟨k, ins⟩ ps = profGate ⟨k, []⟩ ps := rfl

theorem profGate_nil (k : GateKind) : profGate ⟨k, []⟩ [] = (Prof.dflt, false) := by
  cases k <;> simp [profGate, GateKind.toNat_and, GateKind.toNat_or, GateKind.toNat_not]

theorem profGate_one (k : GateKind) (p : Prof) :
    profGate ⟨k, []⟩ [p] = (if k = .not then (Prof.negP p, true) else (p, true)) := by
  cases k <;> simp [profGate, GateKind.toNat_and, GateKind.toNat_or, GateKind.toNat_not]

theorem profGate_not_many (ps : List Prof) (h : ps.length ≠ 1) :
    profGate ⟨.not, []⟩ ps = (Prof.dflt, false) := by
  simp [profGate, GateKind.toNat_not, h]

theorem profGate_big_and_pure (ps : List Prof) (h3 : 2 < ps.length)
    (hp : ps.all Prof.pure = true) :
    profGate ⟨.and, []⟩ ps = (Prof.bigP (Prof.bigAnd ps), true) := by
  have h1 : ps.length ≠ 1 := by omega
  have h2 : ps.length ≠ 2 := by omega
  simp [profGate, GateKind.toNat_and, h1, h2, h3, hp]

theorem profGate_big_or_pure (ps : List Prof) (h3 : 2 < ps.length)
    (hp : ps.all Prof.pure = true) :
    profGate ⟨.or, []⟩ ps = (Prof.bigP (Prof.bigOr ps), true) := by
  have h1 : ps.length ≠ 1 := by omega
  have h2 : ps.length ≠ 2 := by omega
  simp [profGate, GateKind.toNat_or, h1, h2, h3, hp]

theorem profGate_big_and_impure (ps : List Prof) (h3 : 2 < ps.length)
    (hp : ps.all Prof.pure = false) :
    profGate ⟨.and, []⟩ ps = (Prof.dflt, false) := by
  have h1 : ps.length ≠ 1 := by omega
  have h2 : ps.length ≠ 2 := by omega
  simp [profGate, GateKind.toNat_and, h1, h2, h3, hp]

theorem profGate_big_or_impure (ps : List Prof) (h3 : 2 < ps.length)
    (hp : ps.all Prof.pure = false) :
    profGate ⟨.or, []⟩ ps = (Prof.dflt, false) := by
  have h1 : ps.length ≠ 1 := by omega
  have h2 : ps.length ≠ 2 := by omega
  simp [profGate, GateKind.toNat_or, h1, h2, h3, hp]

theorem profGate_two_and (p q : Prof) :
    profGate ⟨.and, []⟩ [p, q] = (Prof.andP p q, true) := by
  simp [profGate, GateKind.toNat_and]

theorem profGate_two_or (p q : Prof) :
    profGate ⟨.or, []⟩ [p, q] = (Prof.orP p q, true) := by
  simp [profGate, GateKind.toNat_or]

theorem profGate_two_not (p q : Prof) : profGate ⟨.not, []⟩ [p, q] = (Prof.dflt, false) :=
  profGate_not_many [p, q] (by simp)

theorem profGate_not_eq (p : Prof) : profGate ⟨.not, []⟩ [p] = (Prof.negP p, true) := by
  simp [profGate, GateKind.toNat_not]

theorem profGate_and1_eq (p : Prof) : profGate ⟨.and, []⟩ [p] = (p, true) := by
  simp [profGate, GateKind.toNat_and]

theorem profGate_or1_eq (p : Prof) : profGate ⟨.or, []⟩ [p] = (p, true) := by
  simp [profGate, GateKind.toNat_or]

/-- A `not` gate whose profile has flag true reads exactly one node. -/
theorem profGate_inv_not (ps : List Prof) (h : (profGate ⟨.not, []⟩ ps).2 = true) :
    ∃ p, ps = [p] ∧ (profGate ⟨.not, []⟩ ps).1 = Prof.negP p := by
  match ps, h with
  | [], h => rw [profGate_nil] at h; exact absurd h (by decide)
  | [p], h => exact ⟨p, rfl, by rw [profGate_not_eq]⟩
  | p :: q :: rest, h =>
    have e := profGate_not_many (p :: q :: rest) (by simp)
    rw [e] at h
    exact absurd h (by decide)

/-- An `and` gate whose profile has flag true reads one node, two nodes, or at least three pure
nodes. -/
theorem profGate_inv_and (ps : List Prof) (h : (profGate ⟨.and, []⟩ ps).2 = true) :
    (∃ p, ps = [p] ∧ (profGate ⟨.and, []⟩ ps).1 = p) ∨
    (∃ p q, ps = [p, q] ∧ (profGate ⟨.and, []⟩ ps).1 = Prof.andP p q) ∨
    (∃ p q r rest, ps = p :: q :: r :: rest ∧ ps.all Prof.pure = true ∧
      (profGate ⟨.and, []⟩ ps).1 = Prof.bigP (Prof.bigAnd ps)) := by
  match ps, h with
  | [], h => rw [profGate_nil] at h; exact absurd h (by decide)
  | [p], h => exact Or.inl ⟨p, rfl, by rw [profGate_and1_eq]⟩
  | [p, q], h => exact Or.inr (Or.inl ⟨p, q, rfl, by rw [profGate_two_and]⟩)
  | p :: q :: r :: rest, h =>
    right
    right
    by_cases hp : (p :: q :: r :: rest).all Prof.pure = true
    · have e := profGate_big_and_pure (p :: q :: r :: rest) (by simp) hp
      rw [e]
      exact ⟨p, q, r, rest, rfl, hp, rfl⟩
    · have e := profGate_big_and_impure (p :: q :: r :: rest) (by simp) (Bool.eq_false_iff.mpr hp)
      rw [e] at h
      exact absurd h (by decide)

/-- An `or` gate whose profile has flag true reads one node, two nodes, or at least three pure
nodes. -/
theorem profGate_inv_or (ps : List Prof) (h : (profGate ⟨.or, []⟩ ps).2 = true) :
    (∃ p, ps = [p] ∧ (profGate ⟨.or, []⟩ ps).1 = p) ∨
    (∃ p q, ps = [p, q] ∧ (profGate ⟨.or, []⟩ ps).1 = Prof.orP p q) ∨
    (∃ p q r rest, ps = p :: q :: r :: rest ∧ ps.all Prof.pure = true ∧
      (profGate ⟨.or, []⟩ ps).1 = Prof.bigP (Prof.bigOr ps)) := by
  match ps, h with
  | [], h => rw [profGate_nil] at h; exact absurd h (by decide)
  | [p], h => exact Or.inl ⟨p, rfl, by rw [profGate_or1_eq]⟩
  | [p, q], h => exact Or.inr (Or.inl ⟨p, q, rfl, by rw [profGate_two_or]⟩)
  | p :: q :: r :: rest, h =>
    right
    right
    by_cases hp : (p :: q :: r :: rest).all Prof.pure = true
    · have e := profGate_big_or_pure (p :: q :: r :: rest) (by simp) hp
      rw [e]
      exact ⟨p, q, r, rest, rfl, hp, rfl⟩
    · have e := profGate_big_or_impure (p :: q :: r :: rest) (by simp) (Bool.eq_false_iff.mpr hp)
      rw [e] at h
      exact absurd h (by decide)

/-! ### The values and the levels of the nodes of a circuit -/

/-- The value of a gate reading nodes with the values `val`. -/
def Gate.evalWith (g : Gate) (val : ℕ → Bool) : Bool :=
  match g.kind with
  | .and => g.ins.all val
  | .or => g.ins.any val
  | .not => !val (g.ins.headD 0)

theorem Gate.evalWith_eq (g : Gate) (v : List Bool) :
    g.evalWith (fun j => v.getD j false) = g.eval v := by
  cases g.kind <;> rfl

theorem Gate.evalWith_and (ins : List ℕ) (val : ℕ → Bool) :
    (⟨.and, ins⟩ : Gate).evalWith val = ins.all val := rfl

theorem Gate.evalWith_or (ins : List ℕ) (val : ℕ → Bool) :
    (⟨.or, ins⟩ : Gate).evalWith val = ins.any val := rfl

theorem Gate.evalWith_not (ins : List ℕ) (val : ℕ → Bool) :
    (⟨.not, ins⟩ : Gate).evalWith val = !val (ins.headD 0) := rfl

theorem Gate.evalWith_congr {g : Gate} (hne : g.ins ≠ []) {val val' : ℕ → Bool}
    (h : ∀ j ∈ g.ins, val j = val' j) : g.evalWith val = g.evalWith val' := by
  rcases g with ⟨k, ins⟩
  cases k <;> simp only [Gate.evalWith]
  · exact List.all_congr_mem h
  · exact List.any_congr_mem h
  · cases ins with
    | nil => exact absurd rfl hne
    | cons j js => exact congrArg _ (h j (List.mem_cons_self ..))

/-- A gate that is read at index `i` beyond the list is the default gate. -/
theorem List.getD_eq_default {α : Type} (d : α) {l : List α} {i : ℕ} (h : l.length ≤ i) :
    l.getD i d = d := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none_iff.2 h]
  rfl

theorem Circuit.values_length (C : Circuit) (xs : List Bool) :
    (C.values xs).length = xs.length + C.gates.length := by
  show (C.gates.foldl (fun v g => v ++ [g.eval v]) xs).length = _
  exact foldl_snoc_length (fun v g => g.eval v) xs C.gates

theorem Circuit.values_prefix (C : Circuit) (xs : List Bool) {j : ℕ} (hj : j < xs.length) :
    (C.values xs).getD j false = xs.getD j false := by
  show (C.gates.foldl (fun v g => v ++ [g.eval v]) xs).getD j false = _
  exact foldl_snoc_prefix (fun v g => g.eval v) xs C.gates false hj

/-- The values of the nodes before gate `i` are those of the whole circuit. -/
theorem Circuit.values_take (C : Circuit) (xs : List Bool) (i : ℕ) {j : ℕ} (hj : j < xs.length + i) :
    ((C.gates.take i).foldl (fun v g => v ++ [g.eval v]) xs).getD j false = (C.values xs).getD j false := by
  exact foldl_snoc_take (fun v g => g.eval v) xs C.gates false i hj

theorem Circuit.values_gate (C : Circuit) (xs : List Bool) {i : ℕ} (hi : i < C.gates.length) :
    (C.values xs).getD (xs.length + i) false =
      (C.gates.getD i Gate.dflt).eval ((C.gates.take i).foldl (fun v g => v ++ [g.eval v]) xs) := by
  show (C.gates.foldl (fun v g => v ++ [g.eval v]) xs).getD (xs.length + i) false = _
  exact foldl_snoc_get (fun v g => g.eval v) xs C.gates false Gate.dflt hi

/-- The value of a well-formed gate of the circuit, in terms of the values of the nodes. -/
theorem Circuit.values_getGate (C : Circuit) (xs : List Bool) {i : ℕ} (hi : i < C.gates.length)
    (hok : gateOK xs.length i (C.gates.getD i Gate.dflt) = true) :
    (C.values xs).getD (xs.length + i) false =
      (C.gates.getD i Gate.dflt).evalWith fun j => (C.values xs).getD j false := by
  rw [Circuit.values_gate C xs hi, ← Gate.evalWith_eq]
  have hg := (gateOK_iff xs.length i _).1 hok
  have hne : (C.gates.getD i Gate.dflt).ins ≠ [] := by
    intro h
    rw [h] at hg
    exact absurd hg.2.1 (by simp)
  refine Gate.evalWith_congr hne ?_
  intro j hj
  exact Circuit.values_take C xs i (hg.1 j hj)

theorem Circuit.levels_length (C : Circuit) (w : Gate → ℕ) :
    (C.levels w).length = C.n + C.gates.length := by
  show (C.gates.foldl (fun l g => l ++ [w g + (g.ins.map fun j => l.getD j 0).foldr max 0])
    (List.replicate C.n 0)).length = _
  rw [foldl_snoc_length, List.length_replicate]

theorem Circuit.levels_prefix (C : Circuit) (w : Gate → ℕ) {j : ℕ} (hj : j < C.n) :
    (C.levels w).getD j 0 = 0 := by
  show (C.gates.foldl (fun l g => l ++ [w g + (g.ins.map fun j => l.getD j 0).foldr max 0])
    (List.replicate C.n 0)).getD j 0 = 0
  rw [foldl_snoc_prefix _ _ _ 0 (by rw [List.length_replicate]; exact hj), List.getD_replicate hj]

theorem Circuit.levels_take (C : Circuit) (w : Gate → ℕ) (i : ℕ) {j : ℕ} (hj : j < C.n + i) :
    ((C.gates.take i).foldl (fun l g => l ++ [w g + (g.ins.map fun j => l.getD j 0).foldr max 0])
      (List.replicate C.n 0)).getD j 0 = (C.levels w).getD j 0 := by
  exact foldl_snoc_take _ _ _ 0 i (by rw [List.length_replicate]; exact hj)

/-- The level of a well-formed gate of the circuit: its weight and the largest level of the nodes
it reads. -/
theorem Circuit.levels_gate (C : Circuit) (w : Gate → ℕ) {i : ℕ} (hi : i < C.gates.length)
    (hok : gateOK C.n i (C.gates.getD i Gate.dflt) = true) :
    (C.levels w).getD (C.n + i) 0 =
      w (C.gates.getD i Gate.dflt) +
        ((C.gates.getD i Gate.dflt).ins.map (fun j => (C.levels w).getD j 0)).foldr max 0 := by
  have hg := (gateOK_iff C.n i _).1 hok
  have e0 : C.n + i = (List.replicate C.n 0).length + i := by rw [List.length_replicate]
  rw [e0]
  show (C.gates.foldl (fun l g => l ++ [w g + (g.ins.map fun j => l.getD j 0).foldr max 0])
    (List.replicate C.n 0)).getD ((List.replicate C.n 0).length + i) 0 = _
  rw [foldl_snoc_get (fun l g => w g + (g.ins.map fun j => l.getD j 0).foldr max 0) _ _ 0 Gate.dflt hi]
  congr 1
  exact congrArg _ (List.map_congr_left fun j hj => Circuit.levels_take C w i (hg.1 j hj))

/-- The output: the last node. -/
theorem Circuit.levels_last (C : Circuit) (w : Gate → ℕ) (h : 0 < C.gates.length) :
    (C.levels w).getLastD 0 = (C.levels w).getD (C.n + C.gates.length - 1) 0 := by
  obtain ⟨gs, g, e⟩ := (List.eq_nil_or_concat C.gates).resolve_left (by
    intro e
    rw [e] at h
    exact absurd h (by simp))
  unfold Circuit.levels
  rw [e, List.concat_eq_append, foldl_snoc_last]
  have e1 : C.n + (gs ++ [g]).length - 1 = (List.replicate C.n 0).length + gs.length := by
    rw [List.length_replicate, List.length_append, List.length_singleton]
    omega
  rw [e1, foldl_snoc_get (fun l g => w g + (g.ins.map fun j => l.getD j 0).foldr max 0) _ _ 0 Gate.dflt
    (by simp)]
  have e2 : ((List.take gs.length (gs ++ [g])).foldl (fun l g => l ++ [w g +
      (g.ins.map fun j => l.getD j 0).foldr max 0]) (List.replicate C.n 0)) =
      (gs.foldl (fun l g => l ++ [w g + (g.ins.map fun j => l.getD j 0).foldr max 0])
        (List.replicate C.n 0)) := by
    rw [show List.take gs.length (gs ++ [g]) = gs from by simp]
  rw [e2, List.getD_append_self]

theorem Circuit.wellFormed_iff (C : Circuit) :
    C.WellFormed ↔ 0 < C.gates.length ∧
      ∀ i (_hi : i < C.gates.length), gateOK C.n i (C.gates.getD i Gate.dflt) = true := by
  constructor
  · intro hw
    obtain ⟨h, hall⟩ := hw
    refine ⟨h, fun i hi => ?_⟩
    obtain ⟨h1, h2, h3⟩ := hall i hi
    rw [gateOK_iff, List.getD_of_lt hi Gate.dflt]
    exact ⟨h1, h2, h3⟩
  · rintro ⟨h0, hall⟩
    refine ⟨h0, fun i hi => ?_⟩
    have hk := hall i hi
    rw [List.getD_of_lt hi Gate.dflt, gateOK_iff] at hk
    exact hk

/-! ### The profile of a node -/

/-- The profile of the node `v` of `C` with the depth budget `d`, and a flag. The flag is true
for an input. For a gate it is true if the gate is well formed, if all its inputs have flag true
with the smaller budget, and if the profile of the gate has flag true. -/
def prof : ℕ → Circuit → ℕ → Prof × Bool
  | 0, C, v => if v < C.n then (Prof.litP ⟨v, true⟩, true) else (Prof.dflt, false)
  | d + 1, C, v =>
    if v < C.n then (Prof.litP ⟨v, true⟩, true)
    else
      let g := C.gates.getD (v - C.n) Gate.dflt
      let r := profGate g (g.ins.map fun j => (prof d C j).1)
      if gateOK C.n (v - C.n) g then
        (r.1, (g.ins.map fun j => (prof d C j).2).all id && r.2)
      else (Prof.dflt, false)

theorem prof_zero_input (C : Circuit) {v : ℕ} (h : v < C.n) :
    prof 0 C v = (Prof.litP ⟨v, true⟩, true) := by
  simp [prof, h]

theorem prof_succ_input (d : ℕ) (C : Circuit) {v : ℕ} (h : v < C.n) :
    prof (d + 1) C v = (Prof.litP ⟨v, true⟩, true) := by
  simp [prof, h]

theorem prof_succ_gate (d : ℕ) (C : Circuit) {v : ℕ} (h : ¬ v < C.n) :
    prof (d + 1) C v =
      (if gateOK C.n (v - C.n) (C.gates.getD (v - C.n) Gate.dflt) then
        ((profGate (C.gates.getD (v - C.n) Gate.dflt)
            ((C.gates.getD (v - C.n) Gate.dflt).ins.map fun j => (prof d C j).1)).1,
          ((C.gates.getD (v - C.n) Gate.dflt).ins.map fun j => (prof d C j).2).all id &&
            (profGate (C.gates.getD (v - C.n) Gate.dflt)
              ((C.gates.getD (v - C.n) Gate.dflt).ins.map fun j => (prof d C j).1)).2)
      else (Prof.dflt, false)) := by
  simp [prof, h]

/-! ### The invariants of the profile of a node -/

/-- The invariants of the profile of a node with depth budget `d` in a circuit with `n` inputs. -/
def Prof.NodeOK (d n : ℕ) (p : Prof) : Prop :=
  p.Balanced ∧ p.Good (2 ^ d) ∧ (p.pure = true → p.Lits) ∧ p.Below n

theorem Prof.nodeOK_mono {d d' n : ℕ} {p : Prof} (h : p.NodeOK d n) (hd : d ≤ d') : p.NodeOK d' n := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  exact ⟨h1, h2.mono (Nat.pow_le_pow_right (by omega) hd), h3, h4⟩

/-- The literals of a large `and` gate built from inputs whose leaves are literals are the
literals of those inputs. -/
theorem Prof.below_bigAnd {n : ℕ} {ps : List Prof} (hql : ∀ q ∈ ps, q.Lits ∧ q.Below n) :
    (Prof.bigP (Prof.bigAnd ps)).Below n := by
  have key : ∀ s ∈ (Prof.bigAnd ps).lits, ∀ l ∈ s, l.v < n := by
    intro s hs l hl
    obtain ⟨q, hq, hs'⟩ := List.mem_flatMap.1 hs
    obtain ⟨cl, hcl, rfl⟩ := List.mem_map.1 hs'
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hl
    rcases ((hql q hq).2.1 cl hcl z hz).1 with h1 | h1
    · rw [(hql q hq).1.1 cl hcl z hz] at h1
      exact absurd h1 (by simp)
    · exact h1
  unfold Prof.Below Prof.Leaves
  refine ⟨?_, ?_⟩ <;> intro t ht z hz <;> have := List.mem_singleton.1 ht <;> subst this <;>
    have := List.mem_singleton.1 hz <;> subst this <;>
    exact ⟨Or.inl rfl, fun s hs l hl => key s hs l hl⟩

theorem Prof.below_bigOr {n : ℕ} {ps : List Prof} (hql : ∀ q ∈ ps, q.Lits ∧ q.Below n) :
    (Prof.bigP (Prof.bigOr ps)).Below n := by
  have key : ∀ s ∈ (Prof.bigOr ps).lits, ∀ l ∈ s, l.v < n := by
    intro s hs l hl
    obtain ⟨q, hq, hs'⟩ := List.mem_flatMap.1 hs
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hs'
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hl
    rcases ((hql q hq).2.2 t ht z hz).1 with h1 | h1
    · rw [(hql q hq).1.2 t ht z hz] at h1
      exact absurd h1 (by simp)
    · exact h1
  unfold Prof.Below Prof.Leaves
  refine ⟨?_, ?_⟩ <;> intro t ht z hz <;> have := List.mem_singleton.1 ht <;> subst this <;>
    have := List.mem_singleton.1 hz <;> subst this <;>
    exact ⟨Or.inl rfl, fun s hs l hl => key s hs l hl⟩

theorem Prof.nodeOK_negP {d n : ℕ} {p : Prof} (h : p.NodeOK d n) : (Prof.negP p).NodeOK d n := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  exact ⟨Prof.balanced_negP h1, Prof.good_negP h2, fun hp => Prof.lits_negP (h3 hp), Prof.below_negP h4⟩

theorem Prof.nodeOK_andP {d n : ℕ} {p q : Prof} (hp : p.NodeOK d n) (hq : q.NodeOK d n) :
    (Prof.andP p q).NodeOK (d + 1) n := by
  obtain ⟨a1, a2, a3, a4⟩ := hp
  obtain ⟨b1, b2, b3, b4⟩ := hq
  have h1 : 1 ≤ 2 ^ d := Nat.one_le_pow _ _ (by omega)
  have h2 : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [Nat.pow_succ]; omega
  refine ⟨Prof.balanced_andP a1 b1, Prof.good_andP h1 (by omega) a2 b2, fun hp => ?_,
    Prof.below_andP a4 b4⟩
  have hp' := hp
  simp only [Prof.andP, Bool.and_eq_true] at hp'
  exact Prof.lits_andP (a3 hp'.1) (b3 hp'.2)

theorem Prof.nodeOK_orP {d n : ℕ} {p q : Prof} (hp : p.NodeOK d n) (hq : q.NodeOK d n) :
    (Prof.orP p q).NodeOK (d + 1) n := by
  obtain ⟨a1, a2, a3, a4⟩ := hp
  obtain ⟨b1, b2, b3, b4⟩ := hq
  have h1 : 1 ≤ 2 ^ d := Nat.one_le_pow _ _ (by omega)
  have h2 : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [Nat.pow_succ]; omega
  refine ⟨Prof.balanced_orP a1 b1, Prof.good_orP h1 (by omega) a2 b2, fun hp => ?_,
    Prof.below_orP a4 b4⟩
  have hp' := hp
  simp only [Prof.orP, Bool.and_eq_true] at hp'
  exact Prof.lits_orP (a3 hp'.1) (b3 hp'.2)

theorem Prof.nodeOK_bigAnd {d n : ℕ} {ps : List Prof} (hpure : ps.all Prof.pure = true)
    (h : ∀ q ∈ ps, q.NodeOK d n) : (Prof.bigP (Prof.bigAnd ps)).NodeOK (d + 1) n := by
  exact ⟨Prof.balanced_bigP _, Prof.good_bigAnd (Nat.pow_le_pow_right (by omega) (Nat.le_succ d))
    (Nat.one_le_pow _ _ (by omega))
    (fun q hq => (h q hq).2.1), fun hp => absurd hp (by simp [Prof.bigP]),
    Prof.below_bigAnd fun q hq => ⟨(h q hq).2.2.1 ((List.all_eq_true.1 hpure) q hq), (h q hq).2.2.2⟩⟩

theorem Prof.nodeOK_bigOr {d n : ℕ} {ps : List Prof} (hpure : ps.all Prof.pure = true)
    (h : ∀ q ∈ ps, q.NodeOK d n) : (Prof.bigP (Prof.bigOr ps)).NodeOK (d + 1) n := by
  exact ⟨Prof.balanced_bigP _, Prof.good_bigOr (Nat.pow_le_pow_right (by omega) (Nat.le_succ d))
    (Nat.one_le_pow _ _ (by omega))
    (fun q hq => (h q hq).2.1), fun hp => absurd hp (by simp [Prof.bigP]),
    Prof.below_bigOr fun q hq => ⟨(h q hq).2.2.1 ((List.all_eq_true.1 hpure) q hq), (h q hq).2.2.2⟩⟩

/-- The profile of a gate with flag true has the invariants of the next budget, if its inputs
have them. -/
theorem profGate_nodeOK {d n : ℕ} {k : GateKind} {ps : List Prof} (h : (profGate ⟨k, []⟩ ps).2 = true)
    (hps : ∀ q ∈ ps, q.NodeOK d n) : (profGate ⟨k, []⟩ ps).1.NodeOK (d + 1) n := by
  cases k with
  | and =>
    rcases profGate_inv_and ps h with ⟨p, rfl, hp⟩ | ⟨p, q, rfl, hp⟩ | ⟨p, q, r, rest, rfl, hpure, hp⟩
    · rw [hp]
      exact Prof.nodeOK_mono (hps p (List.mem_singleton.2 rfl)) (Nat.le_succ d)
    · rw [hp]
      exact Prof.nodeOK_andP (hps p (by simp)) (hps q (by simp))
    · rw [hp]
      exact Prof.nodeOK_bigAnd hpure fun q hq => hps q hq
  | or =>
    rcases profGate_inv_or ps h with ⟨p, rfl, hp⟩ | ⟨p, q, rfl, hp⟩ | ⟨p, q, r, rest, rfl, hpure, hp⟩
    · rw [hp]
      exact Prof.nodeOK_mono (hps p (List.mem_singleton.2 rfl)) (Nat.le_succ d)
    · rw [hp]
      exact Prof.nodeOK_orP (hps p (by simp)) (hps q (by simp))
    · rw [hp]
      exact Prof.nodeOK_bigOr hpure fun q hq => hps q hq
  | not =>
    obtain ⟨p, rfl, hp⟩ := profGate_inv_not ps h
    rw [hp]
    exact Prof.nodeOK_mono (Prof.nodeOK_negP (hps p (List.mem_singleton.2 rfl))) (Nat.le_succ d)

/-! ### The profile of a node is correct -/

/-- The facts about an input. -/
theorem prof_input_facts {d : ℕ} {C : Circuit} {v : ℕ} {xs : List Bool} (hxs : xs.length = C.n)
    (hv : v < C.n) :
    v < C.n + C.gates.length ∧
    (C.levels (fun _ => 1)).getD v 0 ≤ d ∧
    (C.levels (fun g => if g.large then 1 else 0)).getD v 0 ≤ 1 ∧
    ((Prof.litP ⟨v, true⟩).pure = true →
      (C.levels (fun g => if g.large then 1 else 0)).getD v 0 = 0) ∧
    ((Prof.litP ⟨v, true⟩).pure = false →
      1 ≤ (C.levels (fun g => if g.large then 1 else 0)).getD v 0) ∧
    (C.values xs).getD v false =
      (Prof.litP ⟨v, true⟩).eval (fun j => (C.values xs).getD j false) ∧
    (Prof.litP ⟨v, true⟩).NodeOK d C.n := by
  have hl1 : (C.levels (fun _ => 1)).getD v 0 = 0 := Circuit.levels_prefix C _ hv
  have hlw : (C.levels (fun g => if g.large then 1 else 0)).getD v 0 = 0 := Circuit.levels_prefix C _ hv
  refine ⟨by omega, by rw [hl1]; omega, by rw [hlw]; omega, fun _ => hlw,
    fun hp => absurd hp (by simp [Prof.litP]), ?_, ?_⟩
  · rw [Prof.eval_litP, Lit.eval]
    have hval : (C.values xs).getD v false = xs.getD v false :=
      Circuit.values_prefix C xs (by rw [hxs]; exact hv)
    show (C.values xs).getD v false = ((C.values xs).getD v false == true)
    rw [hval]
    by_cases hb : xs.getD v false = true
    · rw [hb]
      rfl
    · have hb' : xs.getD v false = false := by
        cases hx : xs.getD v false with
        | true => exact absurd hx hb
        | false => rfl
      rw [hb']
      rfl
  · exact ⟨Prof.balanced_litP _, Prof.good_litP (Nat.one_le_pow _ _ (by omega)) _, fun _ => Prof.lits_litP _,
      Prof.below_litP hv⟩

/-- **The profile of a node with flag true is correct.** The node exists, its depth is at most the
budget, its weft at most one, the profile has the value of the node, and it has the invariants
`Prof.NodeOK`. The profile is pure exactly when the weft below the node is zero. -/
theorem prof_ok : ∀ (d : ℕ) (C : Circuit) (v : ℕ) (p : Prof) (xs : List Bool) (_hxs : xs.length = C.n),
    prof d C v = (p, true) →
    v < C.n + C.gates.length ∧
    (C.levels (fun _ => 1)).getD v 0 ≤ d ∧
    (C.levels (fun g => if g.large then 1 else 0)).getD v 0 ≤ 1 ∧
    (p.pure = true → (C.levels (fun g => if g.large then 1 else 0)).getD v 0 = 0) ∧
    (p.pure = false → 1 ≤ (C.levels (fun g => if g.large then 1 else 0)).getD v 0) ∧
    (C.values xs).getD v false = p.eval (fun j => (C.values xs).getD j false) ∧
    p.NodeOK d C.n := by
  intro d
  induction d with
  | zero =>
    intro C v p xs hxs h
    rw [prof] at h
    split at h
    · next hv =>
      cases congrArg Prod.fst h
      exact prof_input_facts hxs hv
    · exact absurd h (by simp)
  | succ d ih =>
    intro C v p xs hxs h
    by_cases hv : v < C.n
    · rw [prof_succ_input d C hv] at h
      cases congrArg Prod.fst h
      exact prof_input_facts hxs hv
    · rw [prof_succ_gate d C hv] at h
      split at h
      · next hok =>
        have hvN : C.n ≤ v := le_of_not_gt hv
        obtain ⟨i, rfl⟩ : ∃ i, v = C.n + i := ⟨v - C.n, by omega⟩
        rw [Nat.add_sub_cancel_left] at h hok
        obtain ⟨g, hg⟩ : ∃ g, C.gates.getD i Gate.dflt = g := ⟨_, rfl⟩
        rw [hg] at h hok
        have hgok := (gateOK_iff C.n i g).1 hok
        have hilen : i < C.gates.length := by
          by_contra hc
          have : g = Gate.dflt := by rw [← hg]; exact List.getD_eq_default Gate.dflt (by omega)
          rw [this] at hgok
          exact absurd hgok.2.1 (by simp [Gate.dflt])
        -- the two flags
        have hf := congrArg Prod.snd h
        simp only [Bool.and_eq_true] at hf
        have hflag : (profGate g (g.ins.map fun j => (prof d C j).1)).2 = true := hf.2
        have hall : (g.ins.map fun j => (prof d C j).2).all id = true := hf.1
        have hprof : p = (profGate g (g.ins.map fun j => (prof d C j).1)).1 := (congrArg Prod.fst h).symm
        -- the facts about the inputs
        have hIn : ∀ k, k < g.ins.length →
            (C.levels (fun _ => 1)).getD (g.ins.getD k 0) 0 ≤ d ∧
            (C.levels (fun g => if g.large then 1 else 0)).getD (g.ins.getD k 0) 0 ≤ 1 ∧
            g.ins.getD k 0 < C.n + i ∧
            (((prof d C (g.ins.getD k 0)).1).pure = true →
              (C.levels (fun g => if g.large then 1 else 0)).getD (g.ins.getD k 0) 0 = 0) ∧
            (((prof d C (g.ins.getD k 0)).1).pure = false →
              1 ≤ (C.levels (fun g => if g.large then 1 else 0)).getD (g.ins.getD k 0) 0) ∧
            (C.values xs).getD (g.ins.getD k 0) false =
              (prof d C (g.ins.getD k 0)).1.eval (fun j => (C.values xs).getD j false) ∧
            ((prof d C (g.ins.getD k 0)).1).NodeOK d C.n := by
          intro k hk
          have hflagk := (List.all_iff_getD id _ false |>.1 hall) k (by rw [List.length_map]; exact hk)
          rw [List.getD_map_of_lt _ _ 0 false hk] at hflagk
          have hp : prof d C (g.ins.getD k 0) = ((prof d C (g.ins.getD k 0)).1, true) := by
            rw [Prod.mk.injEq]
            exact ⟨rfl, hflagk⟩
          obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := ih C _ _ xs hxs hp
          exact ⟨h2, h3, hgok.1 _ (List.mem_of_getD g.ins 0 hk), h4, h5, h6, h7⟩
        -- the profile of the k-th input
        have hnode : ∀ k, k < g.ins.length →
            ((g.ins.map fun j => (prof d C j).1).getD k Prof.dflt) = (prof d C (g.ins.getD k 0)).1 := by
          intro k hk
          exact List.getD_map_of_lt _ _ 0 Prof.dflt hk
        have hnodeOK : ∀ q ∈ g.ins.map fun j => (prof d C j).1, q.NodeOK d C.n := by
          intro q hq
          obtain ⟨k, hk, hd⟩ := List.exists_getD_of_mem Prof.dflt hq
          rw [← hd, hnode k (by rw [List.length_map] at hk; exact hk)]
          exact (hIn k (by rw [List.length_map] at hk; exact hk)).2.2.2.2.2.2
        -- the levels at the gate
        have hok' : gateOK C.n i (C.gates.getD i Gate.dflt) = true := by rw [hg]; exact hok
        have hlev1 := Circuit.levels_gate C (fun _ => 1) hilen hok'
        have hlevw := Circuit.levels_gate C (fun g => if g.large then 1 else 0) hilen hok'
        rw [hg] at hlev1 hlevw
        have hmax1 : ((g.ins.map fun j => (C.levels (fun _ => 1)).getD j 0)).foldr max 0 ≤ d := by
          refine List.le_foldr_max fun a ha => ?_
          obtain ⟨k, hk, hd⟩ := List.exists_getD_of_mem 0 ha
          rw [← hd]
          exact (hIn k hk).1
        have hmaxw : ((g.ins.map fun j => (C.levels (fun g => if g.large then 1 else 0)).getD j 0)).foldr max 0 ≤ 1 := by
          refine List.le_foldr_max fun a ha => ?_
          obtain ⟨k, hk, hd⟩ := List.exists_getD_of_mem 0 ha
          rw [← hd]
          exact (hIn k hk).2.1
        have hmaxw0 : (g.ins.map fun j => (prof d C j).1).all Prof.pure = true →
            ((g.ins.map fun j => (C.levels (fun g => if g.large then 1 else 0)).getD j 0)).foldr max 0 = 0 := by
          intro hpure
          have hle : ((g.ins.map fun j => (C.levels (fun g => if g.large then 1 else 0)).getD j 0)).foldr max 0 ≤ 0 := by
            refine List.le_foldr_max fun a ha => ?_
            obtain ⟨k, hk, hd⟩ := List.exists_getD_of_mem 0 ha
            rw [← hd]
            have hpk := (List.all_iff_getD Prof.pure _ Prof.dflt |>.1 hpure) k (by rw [List.length_map]; exact hk)
            rw [hnode k hk] at hpk
            rw [(hIn k hk).2.2.2.1 hpk]
          exact Nat.eq_zero_of_le_zero hle
        have hmaxw1 : (g.ins.map fun j => (prof d C j).1).all Prof.pure = false →
            1 ≤ ((g.ins.map fun j => (C.levels (fun g => if g.large then 1 else 0)).getD j 0)).foldr max 0 := by
          intro himp
          by_contra hcon
          have hall' : (g.ins.map fun j => (prof d C j).1).all Prof.pure = true := by
            rw [List.all_iff_getD]
            intro k hk
            have hk' : k < g.ins.length := by rw [List.length_map] at hk; exact hk
            cases hfk : ((g.ins.map fun j => (prof d C j).1).getD k Prof.dflt).pure with
            | true => rfl
            | false =>
              exfalso
              apply hcon
              have hmem : g.ins.getD k 0 ∈ g.ins := List.mem_of_getD g.ins 0 hk'
              have hge := List.foldr_max_ge
                (f := fun j => (C.levels (fun g => if g.large then 1 else 0)).getD j 0) hmem
              rw [hnode k hk'] at hfk
              exact Nat.le_trans ((hIn k hk').2.2.2.2.1 hfk) hge
          rw [hall'] at himp
          exact absurd himp (by simp)
        -- the gate is large iff it reads at least three nodes
        have hlarge : 2 < g.ins.length → g.kind ≠ .not → g.large = true := by
          intro hl hk
          simp only [Gate.large, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne]
          exact ⟨hk, hl⟩
        have hsmall : g.ins.length = 1 ∨ g.ins.length = 2 → g.large = false := by
          intro hl
          simp only [Gate.large]
          rcases hl with hl | hl
          · obtain ⟨a, ha⟩ := List.length_eq_one_iff.1 hl
            rw [ha]; simp
          · obtain ⟨a, b, hab⟩ := List.length_eq_two_iff.1 hl
            rw [hab]; simp
        -- the shape of the gate and its profile
        have hlen : ∀ l : List Prof, (g.ins.map fun j => (prof d C j).1) = l → g.ins.length = l.length := by
          intro l hl
          rw [← hl, List.length_map]
        have hget : ∀ (p₀ : Prof), (g.ins.map fun j => (prof d C j).1) = [p₀] →
            (prof d C (g.ins.getD 0 0)).1 = p₀ := by
          intro p₀ hl
          have := hnode 0 (by rw [hlen [p₀] hl]; simp)
          rw [hl] at this
          exact this.symm
        have hget2 : ∀ (p₀ q₀ : Prof), (g.ins.map fun j => (prof d C j).1) = [p₀, q₀] →
            (prof d C (g.ins.getD 0 0)).1 = p₀ ∧ (prof d C (g.ins.getD 1 0)).1 = q₀ := by
          intro p₀ q₀ hl
          have h0 := hnode 0 (by rw [hlen [p₀, q₀] hl]; simp)
          have h1 := hnode 1 (by rw [hlen [p₀, q₀] hl]; simp)
          rw [hl] at h0 h1
          exact ⟨h0.symm, h1.symm⟩
        have hshape : (∃ p₀, (g.ins.map fun j => (prof d C j).1) = [p₀] ∧ g.ins.length = 1 ∧
              p.pure = p₀.pure ∧ (prof d C (g.ins.getD 0 0)).1 = p₀ ∧ g.large = false ∧
              ((g.kind = .not ∧ (profGate g (g.ins.map fun j => (prof d C j).1)).1 = Prof.negP p₀) ∨ (g.kind ≠ .not ∧ (profGate g (g.ins.map fun j => (prof d C j).1)).1 = p₀))) ∨
            (∃ p₀ q₀, (g.ins.map fun j => (prof d C j).1) = [p₀, q₀] ∧ g.ins.length = 2 ∧
              p.pure = (p₀.pure && q₀.pure) ∧ (prof d C (g.ins.getD 0 0)).1 = p₀ ∧
              (prof d C (g.ins.getD 1 0)).1 = q₀ ∧ g.large = false ∧
              ((g.kind = .and ∧ (profGate g (g.ins.map fun j => (prof d C j).1)).1 = Prof.andP p₀ q₀) ∨ (g.kind = .or ∧ (profGate g (g.ins.map fun j => (prof d C j).1)).1 = Prof.orP p₀ q₀))) ∨
            (2 < g.ins.length ∧ g.kind ≠ .not ∧ p.pure = false ∧ g.large = true ∧
              (g.ins.map fun j => (prof d C j).1).all Prof.pure = true ∧
              ((g.kind = .and ∧ (profGate g (g.ins.map fun j => (prof d C j).1)).1 = Prof.bigP (Prof.bigAnd (g.ins.map fun j => (prof d C j).1))) ∨
                (g.kind = .or ∧ (profGate g (g.ins.map fun j => (prof d C j).1)).1 = Prof.bigP (Prof.bigOr (g.ins.map fun j => (prof d C j).1))))) := by
          rcases g with ⟨k, ins⟩
          cases k with
          | not =>
            obtain ⟨p₀, hl, hp₀⟩ := profGate_inv_not _ hflag
            have hp₀' : (profGate ⟨.not, ins⟩ (ins.map fun j => (prof d C j).1)).1 = Prof.negP p₀ := hp₀
            have hpp : p = Prof.negP p₀ := by rw [hprof]; exact hp₀'
            exact Or.inl ⟨p₀, hl, by rw [hlen [p₀] hl]; simp, by rw [hpp]; rfl, hget p₀ hl,
              hsmall (Or.inl (by rw [hlen [p₀] hl]; simp)), Or.inl ⟨rfl, hp₀'⟩⟩
          | and =>
            rcases profGate_inv_and _ hflag with ⟨p₀, hl, hp₀⟩ | ⟨p₀, q₀, hl, hp₀⟩ |
              ⟨p₀, q₀, r₀, rest, hl, hpure, hp₀⟩
            · have hp₀' : (profGate ⟨.and, ins⟩ (ins.map fun j => (prof d C j).1)).1 = p₀ := hp₀
              have hpp : p = p₀ := by rw [hprof]; exact hp₀'
              exact Or.inl ⟨p₀, hl, by rw [hlen [p₀] hl]; simp, by rw [hpp], hget p₀ hl,
                hsmall (Or.inl (by rw [hlen [p₀] hl]; simp)), Or.inr ⟨by simp, hp₀'⟩⟩
            · have hp₀' : (profGate ⟨.and, ins⟩ (ins.map fun j => (prof d C j).1)).1 =
                  Prof.andP p₀ q₀ := hp₀
              have hpp : p = Prof.andP p₀ q₀ := by rw [hprof]; exact hp₀'
              obtain ⟨e0, e1⟩ := hget2 p₀ q₀ hl
              exact Or.inr (Or.inl ⟨p₀, q₀, hl, by rw [hlen [p₀, q₀] hl]; simp, by rw [hpp]; rfl,
                e0, e1, hsmall (Or.inr (by rw [hlen [p₀, q₀] hl]; simp)), Or.inl ⟨rfl, hp₀'⟩⟩)
            · have hp₀' : (profGate ⟨.and, ins⟩ (ins.map fun j => (prof d C j).1)).1 =
                  Prof.bigP (Prof.bigAnd (ins.map fun j => (prof d C j).1)) := hp₀
              have hpp : p = Prof.bigP (Prof.bigAnd (ins.map fun j => (prof d C j).1)) := by
                rw [hprof]; exact hp₀'
              right
              right
              exact ⟨by rw [hlen _ hl]; simp, by simp, by rw [hpp]; simp [Prof.bigP],
                hlarge (by rw [hlen _ hl]; simp) (by simp), hpure, Or.inl ⟨rfl, hp₀'⟩⟩
          | or =>
            rcases profGate_inv_or _ hflag with ⟨p₀, hl, hp₀⟩ | ⟨p₀, q₀, hl, hp₀⟩ |
              ⟨p₀, q₀, r₀, rest, hl, hpure, hp₀⟩
            · have hp₀' : (profGate ⟨.or, ins⟩ (ins.map fun j => (prof d C j).1)).1 = p₀ := hp₀
              have hpp : p = p₀ := by rw [hprof]; exact hp₀'
              exact Or.inl ⟨p₀, hl, by rw [hlen [p₀] hl]; simp, by rw [hpp], hget p₀ hl,
                hsmall (Or.inl (by rw [hlen [p₀] hl]; simp)), Or.inr ⟨by simp, hp₀'⟩⟩
            · have hp₀' : (profGate ⟨.or, ins⟩ (ins.map fun j => (prof d C j).1)).1 =
                  Prof.orP p₀ q₀ := hp₀
              have hpp : p = Prof.orP p₀ q₀ := by rw [hprof]; exact hp₀'
              obtain ⟨e0, e1⟩ := hget2 p₀ q₀ hl
              exact Or.inr (Or.inl ⟨p₀, q₀, hl, by rw [hlen [p₀, q₀] hl]; simp, by rw [hpp]; rfl,
                e0, e1, hsmall (Or.inr (by rw [hlen [p₀, q₀] hl]; simp)), Or.inr ⟨rfl, hp₀'⟩⟩)
            · have hp₀' : (profGate ⟨.or, ins⟩ (ins.map fun j => (prof d C j).1)).1 =
                  Prof.bigP (Prof.bigOr (ins.map fun j => (prof d C j).1)) := hp₀
              have hpp : p = Prof.bigP (Prof.bigOr (ins.map fun j => (prof d C j).1)) := by
                rw [hprof]; exact hp₀'
              right
              right
              exact ⟨by rw [hlen _ hl]; simp, by simp, by rw [hpp]; simp [Prof.bigP],
                hlarge (by rw [hlen _ hl]; simp) (by simp), hpure, Or.inr ⟨rfl, hp₀'⟩⟩
        -- the weft at the gate in the three shapes
        have hweft1 : ∀ a, g.ins = [a] →
            ((g.ins.map fun j => (C.levels (fun g => if g.large then 1 else 0)).getD j 0)).foldr max 0 =
              (C.levels (fun g => if g.large then 1 else 0)).getD a 0 := by
          intro a ha
          rw [ha]
          simp
        have hweft2 : ∀ a b, g.ins = [a, b] →
            ((g.ins.map fun j => (C.levels (fun g => if g.large then 1 else 0)).getD j 0)).foldr max 0 =
              max ((C.levels (fun g => if g.large then 1 else 0)).getD a 0)
                ((C.levels (fun g => if g.large then 1 else 0)).getD b 0) := by
          intro a b hab
          rw [hab]
          simp
        have hins1 : g.ins.length = 1 → g.ins = [g.ins.getD 0 0] := by
          intro hl
          obtain ⟨a, ha⟩ := List.length_eq_one_iff.1 hl
          rw [ha]
          simp
        have hins2' : g.ins.length = 2 → g.ins = [g.ins.getD 0 0, g.ins.getD 1 0] := by
          intro hl
          obtain ⟨a, b, hab⟩ := List.length_eq_two_iff.1 hl
          rw [hab]
          simp
        -- the value of an input
        have hval : ∀ k, k < g.ins.length →
            (C.values xs).getD (g.ins.getD k 0) false =
              (prof d C (g.ins.getD k 0)).1.eval (fun j => (C.values xs).getD j false) :=
          fun k hk => (hIn k hk).2.2.2.2.2.1
        have hval' : ∀ k, k < g.ins.length →
            ((g.ins.map fun j => (prof d C j).1).getD k Prof.dflt).eval (fun j => (C.values xs).getD j false) =
              (C.values xs).getD (g.ins.getD k 0) false := by
          intro k hk
          rw [hnode k hk]
          exact (hval k hk).symm
        refine ⟨by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [hlev1]
          show (1 : ℕ) + _ ≤ d + 1
          omega
        · rw [hlevw]
          rcases hshape with ⟨p₀, hl, hlen1, _, _, hlg, _⟩ | ⟨p₀, q₀, hl, hlen2, _, _, _, hlg, _⟩ |
            ⟨_, _, _, hlg, hpure, _⟩
          · have hif : (if g.large = true then 1 else 0) = 0 := by simp [hlg]
            rw [hif, Nat.zero_add, hweft1 _ (hins1 hlen1)]
            exact (hIn 0 (by rw [hlen1]; simp)).2.1
          · have hif : (if g.large = true then 1 else 0) = 0 := by simp [hlg]
            rw [hif, Nat.zero_add, hweft2 _ _ (hins2' hlen2)]
            exact Nat.max_le.2 ⟨(hIn 0 (by rw [hlen2]; simp)).2.1, (hIn 1 (by rw [hlen2]; simp)).2.1⟩
          · have hif : (if g.large = true then 1 else 0) = 1 := by simp [hlg]
            rw [hif, hmaxw0 hpure]
        · intro hpure
          rw [hlevw]
          rcases hshape with ⟨p₀, hl, hlen1, hpp, hp₀, hlg, hkind⟩ | ⟨p₀, q₀, hl, hlen2, hpp, hp₀, hq₀, hlg, hkind⟩ |
            ⟨_, _, hpfalse, _, _, _⟩
          · have hp1 : (prof d C (g.ins.getD 0 0)).1.pure = true := by rw [hp₀, ← hpp]; exact hpure
            have hif : (if g.large = true then 1 else 0) = 0 := by simp [hlg]
            rw [hif, Nat.zero_add, hweft1 _ (hins1 hlen1)]
            exact (hIn 0 (by rw [hlen1]; simp)).2.2.2.1 hp1
          · have hp : (prof d C (g.ins.getD 0 0)).1.pure = true ∧ (prof d C (g.ins.getD 1 0)).1.pure = true := by
              have hp' : (p₀.pure && q₀.pure) = true := by rw [← hpp]; exact hpure
              rw [hp₀, hq₀]
              simpa only [Bool.and_eq_true] using hp'
            have hif : (if g.large = true then 1 else 0) = 0 := by simp [hlg]
            rw [hif, Nat.zero_add, hweft2 _ _ (hins2' hlen2),
              (hIn 0 (by rw [hlen2]; simp)).2.2.2.1 hp.1, (hIn 1 (by rw [hlen2]; simp)).2.2.2.1 hp.2]
            rfl
          · exact absurd hpure (by rw [hpfalse]; simp)
        · intro hp
          rw [hlevw]
          rcases hshape with ⟨p₀, hl, hlen1, hpp, hp₀, hlg, hkind⟩ | ⟨p₀, q₀, hl, hlen2, hpp, hp₀, hq₀, hlg, hkind⟩ |
            ⟨_, _, _, hlg, _, _⟩
          · have hp1 : (prof d C (g.ins.getD 0 0)).1.pure = false := by rw [hp₀, ← hpp]; exact hp
            have hif : (if g.large = true then 1 else 0) = 0 := by simp [hlg]
            rw [hif, Nat.zero_add, hweft1 _ (hins1 hlen1)]
            exact (hIn 0 (by rw [hlen1]; simp)).2.2.2.2.1 hp1
          · have hp1 : (prof d C (g.ins.getD 0 0)).1.pure = false ∨
                (prof d C (g.ins.getD 1 0)).1.pure = false := by
              have hpf : (p₀.pure && q₀.pure) = false := by rw [← hpp]; exact hp
              rw [hp₀, hq₀]
              cases ha : p₀.pure with
              | true =>
                rw [ha] at hpf
                simp at hpf
                exact Or.inr hpf
              | false => exact Or.inl rfl
            have hif : (if g.large = true then 1 else 0) = 0 := by simp [hlg]
            rw [hif, Nat.zero_add, hweft2 _ _ (hins2' hlen2)]
            rcases hp1 with hp1 | hp1
            · exact Nat.le_trans ((hIn 0 (by rw [hlen2]; simp)).2.2.2.2.1 hp1) (Nat.le_max_left _ _)
            · exact Nat.le_trans ((hIn 1 (by rw [hlen2]; simp)).2.2.2.2.1 hp1) (Nat.le_max_right _ _)
          · have hif : (if g.large = true then 1 else 0) = 1 := by simp [hlg]
            rw [hif]
            omega
        · rcases g with ⟨k, ins⟩
          rw [← hxs, Circuit.values_getGate C xs hilen (by rw [hxs]; exact hok'), hg, hprof]
          -- the value of the k-th input and the balance of its profile
          have hE : ∀ k, k < ins.length →
              (C.values xs).getD (ins.getD k 0) false =
                (prof d C (ins.getD k 0)).1.eval (fun j => (C.values xs).getD j false) :=
            fun k hk => (hIn k hk).2.2.2.2.2.1
          have hB : ∀ k, k < ins.length → ((prof d C (ins.getD k 0)).1).Balanced :=
            fun k hk => (hIn k hk).2.2.2.2.2.2.1
          have hval2 : ∀ j ∈ ins,
              (C.values xs).getD j false = (prof d C j).1.eval (fun j => (C.values xs).getD j false) := by
            intro j hj
            obtain ⟨k, hk, hd⟩ := List.exists_getD_of_mem 0 hj
            rw [← hd]
            exact hE k hk
          cases k with
          | not =>
            rcases hshape with ⟨p₀, hl, hlen1, hpp, hp₀, hlg, hK⟩ |
              ⟨_, _, _, _, _, _, _, _, hK⟩ | ⟨_, hkn, _, _, _, _⟩
            · rcases hK with ⟨_, hpk⟩ | ⟨hk, _⟩
              · have hl1 : ins.length = 1 := hlen1
                have hk0 : (0 : ℕ) < ins.length := by rw [hl1]; simp
                have hE0 := hE 0 hk0
                rw [Gate.evalWith_not, hpk, Prof.eval_negP, ← hp₀, hB 0 hk0 _, ← hE0,
                  List.headD_eq_getD]
              · exact absurd rfl hk
            · rcases hK with ⟨hk, _⟩ | ⟨hk, _⟩ <;> exact absurd hk (by simp)
            · exact absurd rfl hkn
          | and =>
            rcases hshape with ⟨p₀, hl, hlen1, hpp, hp₀, hlg, hK⟩ |
              ⟨p₀, q₀, hl, hlen2, hpp, hp₀, hq₀, hlg, hK⟩ | ⟨hl, hk, _, hlg, hpure, hK⟩
            · rcases hK with ⟨hk, _⟩ | ⟨_, hpk⟩
              · exact absurd hk (by simp)
              · have hl1 : ins.length = 1 := hlen1
                have hk0 : (0 : ℕ) < ins.length := by rw [hl1]; simp
                have hE0 := hE 0 hk0
                have hi : ins = [ins.getD 0 0] := hins1 hlen1
                rw [Gate.evalWith_and, hpk, ← hp₀, ← hE0, hi]
                simp
            · rcases hK with ⟨_, hpk⟩ | ⟨hk, _⟩
              · have hl2 : ins.length = 2 := hlen2
                have hk0 : (0 : ℕ) < ins.length := by rw [hl2]; simp
                have hk1 : (1 : ℕ) < ins.length := by rw [hl2]; simp
                have hE0 := hE 0 hk0
                have hE1 := hE 1 hk1
                have hi : ins = [ins.getD 0 0, ins.getD 1 0] := hins2' hlen2
                rw [Gate.evalWith_and, hpk, ← hp₀, ← hq₀, Prof.eval_andP, ← hE0, ← hE1, hi]
                simp
              · exact absurd hk (by simp)
            · rcases hK with ⟨_, hpk⟩ | ⟨hk, _⟩
              · have hL : ∀ q ∈ ins.map fun j => (prof d C j).1, q.Lits := by
                  intro q hq
                  exact (hnodeOK q hq).2.2.1 ((List.all_eq_true.1 hpure) q hq)
                rw [Gate.evalWith_and, hpk, Prof.eval_bigP, Prof.eval_bigAnd _ hL, List.all_map]
                exact List.all_congr_mem fun j hj => hval2 j hj
              · exact absurd hk (by simp)
          | or =>
            rcases hshape with ⟨p₀, hl, hlen1, hpp, hp₀, hlg, hK⟩ |
              ⟨p₀, q₀, hl, hlen2, hpp, hp₀, hq₀, hlg, hK⟩ | ⟨hl, hk, _, hlg, hpure, hK⟩
            · rcases hK with ⟨hk, _⟩ | ⟨_, hpk⟩
              · exact absurd hk (by simp)
              · have hl1 : ins.length = 1 := hlen1
                have hk0 : (0 : ℕ) < ins.length := by rw [hl1]; simp
                have hE0 := hE 0 hk0
                have hi : ins = [ins.getD 0 0] := hins1 hlen1
                rw [Gate.evalWith_or, hpk, ← hp₀, ← hE0, hi]
                simp
            · rcases hK with ⟨hk, _⟩ | ⟨_, hpk⟩
              · exact absurd hk (by simp)
              · have hl2 : ins.length = 2 := hlen2
                have hk0 : (0 : ℕ) < ins.length := by rw [hl2]; simp
                have hk1 : (1 : ℕ) < ins.length := by rw [hl2]; simp
                have hE0 := hE 0 hk0
                have hE1 := hE 1 hk1
                have hi : ins = [ins.getD 0 0, ins.getD 1 0] := hins2' hlen2
                rw [Gate.evalWith_or, hpk, ← hp₀, ← hq₀, Prof.eval_orP, ← hE0, ← hE1, hi]
                simp
            · rcases hK with ⟨hk, _⟩ | ⟨_, hpk⟩
              · exact absurd hk (by simp)
              · have hL : ∀ q ∈ ins.map fun j => (prof d C j).1, q.Lits := by
                  intro q hq
                  exact (hnodeOK q hq).2.2.1 ((List.all_eq_true.1 hpure) q hq)
                rw [Gate.evalWith_or, hpk, Prof.eval_bigP, Prof.dnfEval_bigOr _ hL, List.any_map]
                have hd : ∀ j ∈ ins,
                    (C.values xs).getD j false =
                      (prof d C j).1.dnfEval (fun j => (C.values xs).getD j false) := by
                  intro j hj
                  have hmem : (prof d C j).1 ∈ ins.map fun j => (prof d C j).1 :=
                    List.mem_map.2 ⟨j, hj, rfl⟩
                  rw [(hnodeOK _ hmem).1 _]
                  exact hval2 j hj
                exact List.any_congr_mem hd
        · rw [hprof]
          exact profGate_nodeOK hflag hnodeOK
      · exact absurd h (by simp)

/-- **Every node of a well-formed circuit has a profile with flag true** if its depth is at most
the budget and its weft at most one. -/
theorem prof_total : ∀ (d : ℕ) (C : Circuit) (v : ℕ),
    v < C.n + C.gates.length → (C.levels (fun _ => 1)).getD v 0 ≤ d →
    (C.levels (fun g => if g.large then 1 else 0)).getD v 0 ≤ 1 →
    (∀ i (_hi : i < C.gates.length), gateOK C.n i (C.gates.getD i Gate.dflt) = true) →
    ∃ p, prof d C v = (p, true) := by
  intro d
  induction d with
  | zero =>
    intro C v vlt h1 _ hall
    by_cases hv : v < C.n
    · exact ⟨_, prof_zero_input C hv⟩
    · exfalso
      obtain ⟨i, rfl⟩ : ∃ i, v = C.n + i := ⟨v - C.n, by omega⟩
      have hilen : i < C.gates.length := by omega
      have hlev := Circuit.levels_gate C (fun _ => 1) hilen (hall i hilen)
      have hpos : (0 : ℕ) < (C.levels (fun _ => 1)).getD (C.n + i) 0 := by
        rw [hlev]
        show 0 < 1 + _
        omega
      omega
  | succ d ih =>
    intro C v vlt h1 hw hall
    by_cases hv : v < C.n
    · exact ⟨_, prof_succ_input d C hv⟩
    · obtain ⟨i, rfl⟩ : ∃ i, v = C.n + i := ⟨v - C.n, by omega⟩
      have hilen : i < C.gates.length := by omega
      obtain ⟨g, hg⟩ : ∃ g, C.gates.getD i Gate.dflt = g := ⟨_, rfl⟩
      have hok : gateOK C.n i g = true := by rw [← hg]; exact hall i hilen
      have hgok := (gateOK_iff C.n i g).1 hok
      have hlev := Circuit.levels_gate C (fun _ => 1) hilen (by rw [hg]; exact hok)
      have hlevw := Circuit.levels_gate C (fun g => if g.large then 1 else 0) hilen (by rw [hg]; exact hok)
      rw [hg] at hlev hlevw
      -- the largest depth below the gate
      have hmax1 : ((g.ins.map fun j => (C.levels (fun _ => 1)).getD j 0)).foldr max 0 ≤ d := by
        rw [hlev] at h1
        omega
      -- every input is a node of depth at most `d` and weft at most one; if the gate is large,
      -- the weft below every input is zero
      have hwl : g.large = true →
          ((g.ins.map fun j => (C.levels (fun g => if g.large then 1 else 0)).getD j 0)).foldr max 0 = 0 := by
        intro hlg
        rw [hlevw, hlg] at hw
        simp only [ite_true] at hw
        omega
      have hin : ∀ k, k < g.ins.length →
          g.ins.getD k 0 < C.n + C.gates.length ∧
          (C.levels (fun _ => 1)).getD (g.ins.getD k 0) 0 ≤ d ∧
          (C.levels (fun g => if g.large then 1 else 0)).getD (g.ins.getD k 0) 0 ≤ 1 ∧
          (g.large = true → (C.levels (fun g => if g.large then 1 else 0)).getD (g.ins.getD k 0) 0 = 0) := by
        intro k hk
        have hmem : g.ins.getD k 0 ∈ g.ins := List.mem_of_getD g.ins 0 hk
        have hwk := List.foldr_max_ge
          (f := fun j => (C.levels (fun g => if g.large then 1 else 0)).getD j 0) hmem
        have hdk := List.foldr_max_ge (f := fun j => (C.levels (fun _ => 1)).getD j 0) hmem
        refine ⟨Nat.lt_trans (hgok.1 _ hmem) (Nat.add_lt_add_left hilen C.n),
          Nat.le_trans hdk hmax1, ?_, fun hlg => ?_⟩
        · rw [hlevw] at hw
          have hle : (if g.large = true then 1 else 0) ≤ 1 := by cases g.large <;> simp
          omega
        · have := hwl hlg
          omega
      -- the inputs have profiles with flag true; they are pure if the weft below them is zero
      have hxs : (List.replicate C.n false).length = C.n := List.length_replicate
      have hin' : ∀ k, k < g.ins.length → ∃ p, prof d C (g.ins.getD k 0) = (p, true) ∧
          ((C.levels (fun g => if g.large then 1 else 0)).getD (g.ins.getD k 0) 0 = 0 → p.pure = true) := by
        intro k hk
        obtain ⟨h0, h1', h2', h3'⟩ := hin k hk
        obtain ⟨p₀, hp₀⟩ := ih C (g.ins.getD k 0) h0 h1' h2' hall
        refine ⟨p₀, hp₀, fun hzero => ?_⟩
        obtain ⟨_, _, _, _, h4, _, _⟩ := prof_ok d C (g.ins.getD k 0) p₀ (List.replicate C.n false) hxs hp₀
        cases hp : p₀.pure with
        | true => rfl
        | false =>
          have := h4 hp
          rw [hzero] at this
          simp at this
      have hflags : (g.ins.map fun j => (prof d C j).2).all id = true := by
        rw [List.all_iff_getD]
        intro k hk
        have hk' : k < g.ins.length := by rw [List.length_map] at hk; exact hk
        obtain ⟨p₀, hp₀, _⟩ := hin' k hk'
        rw [List.getD_map_of_lt _ _ 0 false hk', hp₀]
        rfl
      -- the flag of the gate
      have hgate : (profGate g (g.ins.map fun j => (prof d C j).1)).2 = true := by
        rcases g with ⟨k, ins⟩
        rw [profGate_kind]
        -- if the gate is large, the weft below every input is zero, so every input profile is pure
        have hpure : 2 < ins.length → k ≠ GateKind.not →
            (ins.map fun j => (prof d C j).1).all Prof.pure = true := by
          intro hl hkn
          rw [List.all_iff_getD]
          intro j hj
          have hj' : j < ins.length := by rw [List.length_map] at hj; exact hj
          obtain ⟨p₀, hp₀, hpp⟩ := hin' j hj'
          have hz : (C.levels (fun g => if g.large then 1 else 0)).getD (ins.getD j 0) 0 = 0 :=
            (hin j hj').2.2.2 (by
              simp only [Gate.large, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq]
              exact ⟨hkn, hl⟩)
          rw [List.getD_map_of_lt _ _ 0 Prof.dflt hj', hp₀]
          exact hpp hz
        cases k with
        | not =>
          cases ins with
          | nil => exact absurd (hgok.2.2 rfl) (by simp)
          | cons a rest =>
            cases rest with
            | nil => simp only [List.map_cons, List.map_nil, profGate_not_eq]
            | cons b rest2 => exact absurd (hgok.2.2 rfl) (by simp)
        | and =>
          cases ins with
          | nil => exact absurd hgok.2.1 (by simp)
          | cons a rest =>
            cases rest with
            | nil => simp only [List.map_cons, List.map_nil, profGate_and1_eq]
            | cons b rest2 =>
              cases rest2 with
              | nil => simp only [List.map_cons, List.map_nil, profGate_two_and]
              | cons c rest3 =>
                have hl3 : 2 < (a :: b :: c :: rest3).length := by simp
                rw [profGate_big_and_pure _ (by rw [List.length_map]; exact hl3)
                  (hpure hl3 (by simp))]
        | or =>
          cases ins with
          | nil => exact absurd hgok.2.1 (by simp)
          | cons a rest =>
            cases rest with
            | nil => simp only [List.map_cons, List.map_nil, profGate_or1_eq]
            | cons b rest2 =>
              cases rest2 with
              | nil => simp only [List.map_cons, List.map_nil, profGate_two_or]
              | cons c rest3 =>
                have hl3 : 2 < (a :: b :: c :: rest3).length := by simp
                rw [profGate_big_or_pure _ (by rw [List.length_map]; exact hl3)
                  (hpure hl3 (by simp))]
      refine ⟨(profGate g (g.ins.map fun j => (prof d C j).1)).1, ?_⟩
      rw [prof_succ_gate d C hv, Nat.add_sub_cancel_left, hg]
      split
      · rw [Prod.mk.injEq]
        refine ⟨rfl, ?_⟩
        rw [Bool.and_eq_true]
        exact ⟨hflags, hgate⟩
      · next hbad => exact absurd hok hbad

/-! ### The profile of the output -/

/-- The value of the last node, as an entry of the value list. -/
theorem Circuit.values_last (C : Circuit) (xs : List Bool) (h : 0 < C.gates.length) :
    (C.values xs).getLastD false = (C.values xs).getD (xs.length + C.gates.length - 1) false := by
  obtain ⟨gs, g, e⟩ := (List.eq_nil_or_concat C.gates).resolve_left (by
    intro e
    rw [e] at h
    exact absurd h (by simp))
  unfold Circuit.values
  rw [e, List.concat_eq_append, foldl_snoc_last]
  have e1 : xs.length + (gs ++ [g]).length - 1 = xs.length + gs.length := by
    rw [List.length_append, List.length_singleton]
    omega
  rw [e1, foldl_snoc_get (fun v g => g.eval v) xs (gs ++ [g]) false Gate.dflt (by simp)]
  have e2 : (List.take gs.length (gs ++ [g])).foldl (fun v g => v ++ [g.eval v]) xs =
      gs.foldl (fun v g => v ++ [g.eval v]) xs := by
    rw [show List.take gs.length (gs ++ [g]) = gs from by simp]
  rw [e2, List.getD_append_self]

/-- The output is the value of the last node. -/
theorem Circuit.output_eq_getD (C : Circuit) (x : Fin C.n → Bool) (h : 0 < C.gates.length) :
    C.output x = (C.values (List.ofFn x)).getD (C.n + C.gates.length - 1) false := by
  unfold Circuit.output
  rw [Circuit.values_last C (List.ofFn x) h, List.length_ofFn]

/-- **The profile of the output.** If the circuit is well formed, of weft at most one and depth at
most `d`, the output node has a profile with flag true; it has the value of the output under every
assignment, and its sizes are bounded by `2 ^ d`. -/
theorem prof_output (d : ℕ) (C : Circuit) (hne : 0 < C.gates.length)
    (hall : ∀ i (_hi : i < C.gates.length), gateOK C.n i (C.gates.getD i Gate.dflt) = true)
    (hw : C.weft ≤ 1) (hd : C.depth ≤ d) :
    ∃ p, prof d C (C.n + C.gates.length - 1) = (p, true) ∧ p.NodeOK d C.n ∧
      ∀ x : Fin C.n → Bool,
        p.eval (fun j => (C.values (List.ofFn x)).getD j false) = C.output x := by
  have hlt : C.n + C.gates.length - 1 < C.n + C.gates.length := by omega
  have hlev1 : (C.levels (fun _ => 1)).getD (C.n + C.gates.length - 1) 0 ≤ d := by
    have := Circuit.levels_last C (fun _ => 1) hne
    unfold Circuit.depth at hd
    omega
  have hlevw : (C.levels (fun g => if g.large then 1 else 0)).getD (C.n + C.gates.length - 1) 0 ≤ 1 := by
    have := Circuit.levels_last C (fun g => if g.large then 1 else 0) hne
    unfold Circuit.weft at hw
    omega
  obtain ⟨p, hp⟩ := prof_total d C (C.n + C.gates.length - 1) hlt hlev1 hlevw hall
  refine ⟨p, hp, ?_, ?_⟩
  · obtain ⟨_, _, _, _, _, _, hok⟩ := prof_ok d C _ p (List.replicate C.n false)
      (List.length_replicate) hp
    exact hok
  · intro x
    obtain ⟨_, _, _, _, _, hval, _⟩ := prof_ok d C _ p (List.ofFn x) (List.length_ofFn) hp
    rw [Circuit.output_eq_getD C x hne]
    exact hval.symm

end Param

end HasseTreedepth
