import MathProofs.HasseTreedepth.Parameterized

/-!
# A machine model: the tree machine

This file defines a concrete machine and proves every law of `CostModel` for it.

* **Data.** `BTree`: binary trees whose leaves are natural numbers (`Codes.lean`).
* **Programs** (`Prog`), point-free: the identity, constants, the two halves of a node, pairing
  (`node p q` runs `p` and `q` on the input and pairs the results), composition, branching on
  whether a tree is true (every tree but the leaf `0` is), the loop `loop c p` (while `c` of the
  current tree is true, replace the tree by `p` of it), and the arithmetic operations `Op` on a
  node of two leaves.
* **Time.** `Eval P x y n` says that `P` maps `x` to `y` in `n` steps (`Eval.det`: at most one
  `y` and `n`). Every combinator costs one step, and an arithmetic operation on leaves `a` and `b`
  costs `(size a + size b + 1)^2`, quadratic in their bit lengths. With one register, programs
  are a point-free form of the WHILE language on trees of Jones (*Computability and Complexity
  from a Programming Perspective*, 1997); numbers sit at the leaves and arithmetic is charged by
  bit length, as in the logarithmic-cost RAM of Cook and Reckhow (1973).
* **The model** `treeModel`: `Runs f t` holds when one program maps the code of every `a` to the
  code of `f a` within `c * (t a + 1)` steps, for a constant `c`. Loops over lists
  (`foldProg_eval`) give mapping, filtering and disjunction, a loop with a typed accumulator
  (`foldProg_eval_code`) gives folds from the left, and counting loops give `List.range`, the
  length and the entry at an index.
-/

namespace HasseTreedepth

namespace Param

namespace BTree

/-- The first half of a node; a leaf gives the leaf `0`. -/
def hd : BTree → BTree
  | .node a _ => a
  | .leaf _ => .leaf 0

/-- The second half of a node; a leaf gives the leaf `0`. -/
def tl : BTree → BTree
  | .node _ b => b
  | .leaf _ => .leaf 0

/-- Every tree but the leaf `0` counts as true. -/
def truthy : BTree → Bool
  | .leaf 0 => false
  | _ => true

/-- An arithmetic operation on a node of two leaves; anything else gives the leaf `0`. -/
def arith (o : Op) : BTree → BTree
  | .node (.leaf a) (.leaf b) => .leaf (o.eval a b)
  | _ => .leaf 0

/-- The cost of an arithmetic operation. -/
def arithCost : BTree → ℕ
  | .node (.leaf a) (.leaf b) => Op.cost a b
  | _ => 1

end BTree

/-- Programs of the tree machine. -/
inductive Prog where
  | id
  | lit (t : BTree)
  | hd
  | tl
  | node (p q : Prog)
  | comp (p q : Prog)
  | cond (c p q : Prog)
  | loop (c p : Prog)
  | op (o : Op)

/-- `Eval P x y n`: the program `P` maps `x` to `y` in `n` steps. -/
inductive Eval : Prog → BTree → BTree → ℕ → Prop
  | id (x : BTree) : Eval .id x x 1
  | lit (t x : BTree) : Eval (.lit t) x t 1
  | hd (x : BTree) : Eval .hd x x.hd 1
  | tl (x : BTree) : Eval .tl x x.tl 1
  | node {p q : Prog} {x a b : BTree} {m n : ℕ} : Eval p x a m → Eval q x b n →
      Eval (.node p q) x (.node a b) (m + n + 1)
  | comp {p q : Prog} {x y z : BTree} {m n : ℕ} : Eval p x y m → Eval q y z n →
      Eval (.comp p q) x z (m + n + 1)
  | condTrue {c p q : Prog} {x v y : BTree} {m n : ℕ} : Eval c x v m → v.truthy = true →
      Eval p x y n → Eval (.cond c p q) x y (m + n + 1)
  | condFalse {c p q : Prog} {x v y : BTree} {m n : ℕ} : Eval c x v m → v.truthy = false →
      Eval q x y n → Eval (.cond c p q) x y (m + n + 1)
  | loopStop {c p : Prog} {x v : BTree} {m : ℕ} : Eval c x v m → v.truthy = false →
      Eval (.loop c p) x x (m + 1)
  | loopStep {c p : Prog} {x v y z : BTree} {m n k : ℕ} : Eval c x v m → v.truthy = true →
      Eval p x y n → Eval (.loop c p) y z k → Eval (.loop c p) x z (m + n + k + 1)
  | op (o : Op) (x : BTree) : Eval (.op o) x (x.arith o) x.arithCost

/-- The machine is deterministic: a program has at most one result and one running time on
each input. -/
theorem Eval.det {P : Prog} {x y y' : BTree} {n n' : ℕ} (h : Eval P x y n)
    (h' : Eval P x y' n') : y = y' ∧ n = n' := by
  induction h generalizing y' n' with
  | id => cases h'; exact ⟨rfl, rfl⟩
  | lit => cases h'; exact ⟨rfl, rfl⟩
  | hd => cases h'; exact ⟨rfl, rfl⟩
  | tl => cases h'; exact ⟨rfl, rfl⟩
  | op => cases h'; exact ⟨rfl, rfl⟩
  | node _ _ ih1 ih2 =>
    cases h' with
    | node h1 h2 =>
      obtain ⟨rfl, rfl⟩ := ih1 h1
      obtain ⟨rfl, rfl⟩ := ih2 h2
      exact ⟨rfl, rfl⟩
  | comp _ _ ih1 ih2 =>
    cases h' with
    | comp h1 h2 =>
      obtain ⟨rfl, rfl⟩ := ih1 h1
      obtain ⟨rfl, rfl⟩ := ih2 h2
      exact ⟨rfl, rfl⟩
  | condTrue _ hv _ ih1 ih2 =>
    cases h' with
    | condTrue h1 _ h2 =>
      obtain ⟨rfl, rfl⟩ := ih1 h1
      obtain ⟨rfl, rfl⟩ := ih2 h2
      exact ⟨rfl, rfl⟩
    | condFalse h1 hv' _ =>
      obtain ⟨rfl, rfl⟩ := ih1 h1
      rw [hv] at hv'
      exact Bool.noConfusion hv'
  | condFalse _ hv _ ih1 ih2 =>
    cases h' with
    | condTrue h1 hv' _ =>
      obtain ⟨rfl, rfl⟩ := ih1 h1
      rw [hv] at hv'
      exact Bool.noConfusion hv'
    | condFalse h1 _ h2 =>
      obtain ⟨rfl, rfl⟩ := ih1 h1
      obtain ⟨rfl, rfl⟩ := ih2 h2
      exact ⟨rfl, rfl⟩
  | loopStop _ hv ih =>
    cases h' with
    | loopStop h1 _ =>
      obtain ⟨rfl, rfl⟩ := ih h1
      exact ⟨rfl, rfl⟩
    | loopStep h1 hv' _ _ =>
      obtain ⟨rfl, rfl⟩ := ih h1
      rw [hv] at hv'
      exact Bool.noConfusion hv'
  | loopStep _ hv _ _ ih1 ih2 ih3 =>
    cases h' with
    | loopStop h1 hv' =>
      obtain ⟨rfl, rfl⟩ := ih1 h1
      rw [hv] at hv'
      exact Bool.noConfusion hv'
    | loopStep h1 _ h2 h3 =>
      obtain ⟨rfl, rfl⟩ := ih1 h1
      obtain ⟨rfl, rfl⟩ := ih2 h2
      obtain ⟨rfl, rfl⟩ := ih3 h3
      exact ⟨rfl, rfl⟩

/-- `P` maps `x` to `y` within `B` steps. -/
def EvalLE (P : Prog) (x y : BTree) (B : ℕ) : Prop := ∃ n, Eval P x y n ∧ n ≤ B

namespace EvalLE

variable {P p q c : Prog} {x y z a b v : BTree} {m n k : ℕ}

theorem mono (h : EvalLE P x y m) (hmn : m ≤ n) : EvalLE P x y n :=
  let ⟨k, hk, hkm⟩ := h
  ⟨k, hk, hkm.trans hmn⟩

theorem id (x : BTree) : EvalLE .id x x 1 := ⟨1, .id x, le_rfl⟩

theorem lit (t x : BTree) : EvalLE (.lit t) x t 1 := ⟨1, .lit t x, le_rfl⟩

theorem hd (x : BTree) : EvalLE .hd x x.hd 1 := ⟨1, .hd x, le_rfl⟩

theorem tl (x : BTree) : EvalLE .tl x x.tl 1 := ⟨1, .tl x, le_rfl⟩

theorem op (o : Op) (x : BTree) : EvalLE (.op o) x (x.arith o) x.arithCost :=
  ⟨_, .op o x, le_rfl⟩

theorem node (h1 : EvalLE p x a m) (h2 : EvalLE q x b n) :
    EvalLE (.node p q) x (.node a b) (m + n + 1) :=
  let ⟨m', h1, hm⟩ := h1
  let ⟨n', h2, hn⟩ := h2
  ⟨_, .node h1 h2, by omega⟩

theorem comp (h1 : EvalLE p x y m) (h2 : EvalLE q y z n) : EvalLE (.comp p q) x z (m + n + 1) :=
  let ⟨m', h1, hm⟩ := h1
  let ⟨n', h2, hn⟩ := h2
  ⟨_, .comp h1 h2, by omega⟩

theorem condTrue (h1 : EvalLE c x v m) (hv : v.truthy = true) (h2 : EvalLE p x y n) :
    EvalLE (.cond c p q) x y (m + n + 1) :=
  let ⟨m', h1, hm⟩ := h1
  let ⟨n', h2, hn⟩ := h2
  ⟨_, .condTrue h1 hv h2, by omega⟩

theorem condFalse (h1 : EvalLE c x v m) (hv : v.truthy = false) (h2 : EvalLE q x y n) :
    EvalLE (.cond c p q) x y (m + n + 1) :=
  let ⟨m', h1, hm⟩ := h1
  let ⟨n', h2, hn⟩ := h2
  ⟨_, .condFalse h1 hv h2, by omega⟩

theorem loopStop (h1 : EvalLE c x v m) (hv : v.truthy = false) :
    EvalLE (.loop c p) x x (m + 1) :=
  let ⟨m', h1, hm⟩ := h1
  ⟨_, .loopStop h1 hv, by omega⟩

theorem loopStep (h1 : EvalLE c x v m) (hv : v.truthy = true) (h2 : EvalLE p x y n)
    (h3 : EvalLE (.loop c p) y z k) : EvalLE (.loop c p) x z (m + n + k + 1) :=
  let ⟨m', h1, hm⟩ := h1
  let ⟨n', h2, hn⟩ := h2
  let ⟨k', h3, hk⟩ := h3
  ⟨_, .loopStep h1 hv h2 h3, by omega⟩

end EvalLE

/-! ### Loops over lists -/

/-- The body of `foldProg step`: from `node e (node (node x rest) acc)` to
`node e (node rest (step (node e (node x acc))))`. -/
def foldBody (step : Prog) : Prog :=
  .node .hd (.node (.comp .tl (.comp .hd .tl))
    (.comp (.node .hd (.node (.comp .tl (.comp .hd .hd)) (.comp .tl .tl))) step))

/-- A loop over a list. The state is `node e (node rest acc)`: an environment `e`, the rest of
the list, and an accumulator. Each round applies `step` to `node e (node x acc)`, where `x` is the
head of `rest`. -/
def foldProg (step : Prog) : Prog := .loop (.comp .tl .hd) (foldBody step)

theorem foldBody_eval {step : Prog} {e x rest acc out : BTree} {k : ℕ}
    (h : EvalLE step (.node e (.node x acc)) out k) :
    EvalLE (foldBody step) (.node e (.node (.node x rest) acc)) (.node e (.node rest out))
      (k + 20) :=
  ((EvalLE.hd _).node (((EvalLE.tl _).comp ((EvalLE.hd _).comp (EvalLE.tl _))).node
    ((((EvalLE.hd _).node (((EvalLE.tl _).comp ((EvalLE.hd _).comp (EvalLE.hd _))).node
      ((EvalLE.tl _).comp (EvalLE.tl _)))).comp h)))).mono (by omega)

/-- **The loop over a list.** If `step` maps `node e (node (φ a) acc)` to `S a acc` within
`K a` steps for every element `a` and every `acc`, then `foldProg step` folds `S` over the list
within `Σ K a + 30 · length + 30` steps. -/
theorem foldProg_eval {α : Type} (φ : α → BTree) (step : Prog) (e : BTree) (S : α → BTree → BTree)
    (K : α → ℕ) : ∀ (l : List α) (acc : BTree),
    (∀ a ∈ l, ∀ acc, EvalLE step (.node e (.node (φ a) acc)) (S a acc) (K a)) →
    EvalLE (foldProg step) (.node e (.node (listCode (l.map φ)) acc))
      (.node e (.node (.leaf 0) (l.foldl (fun t a => S a t) acc)))
      ((l.map K).sum + 30 * l.length + 30)
  | [], acc, _ =>
    (EvalLE.loopStop ((EvalLE.tl _).comp (EvalLE.hd _)) rfl).mono (by simp)
  | a :: l, acc, h => by
    have h1 := foldBody_eval (rest := listCode (l.map φ)) (h a List.mem_cons_self acc)
    have h2 := foldProg_eval φ step e S K l (S a acc) fun b hb => h b (List.mem_cons_of_mem _ hb)
    refine (EvalLE.loopStep ((EvalLE.tl _).comp (EvalLE.hd _)) rfl h1 h2).mono ?_
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    omega

/-- **The loop over a list with a typed accumulator.** If `step` maps `node e (node (φ a) (enc acc))`
to the code of `S a acc` within `K a acc` steps for every element `a` and every accumulator `acc`,
then `foldProg step` folds `S` over the list within the sum of `K a acc` over the elements `a` and
the accumulators `acc` they receive, plus `30 · length + 30`, steps. -/
theorem foldProg_eval_code {α β : Type} [Code α] [Code β] (φ : α → BTree) (step : Prog) (e : BTree)
    (S : α → β → β) (K : α → β → ℕ)
    (h : ∀ a acc, EvalLE step (.node e (.node (φ a) (enc acc))) (enc (S a acc)) (K a acc)) :
    ∀ (l : List α) (acc : β),
    EvalLE (foldProg step) (.node e (.node (listCode (l.map φ)) (enc acc)))
      (.node e (.node (.leaf 0) (enc (l.foldl (fun acc a => S a acc) acc))))
      (((foldAccs (fun acc a => S a acc) acc l).map fun p => K p.2 p.1).sum + 30 * l.length + 30)
  | [], acc => (EvalLE.loopStop ((EvalLE.tl _).comp (EvalLE.hd _)) rfl).mono (by simp)
  | a :: l, acc => by
    have h1 := foldBody_eval (rest := listCode (l.map φ)) (h a acc)
    have h2 := foldProg_eval_code φ step e S K h l (S a acc)
    refine (EvalLE.loopStep ((EvalLE.tl _).comp (EvalLE.hd _)) rfl h1 h2).mono ?_
    simp only [foldAccs, List.map_cons, List.sum_cons, List.length_cons]
    omega

/-- A sum of affine terms. -/
theorem sum_map_affine {α : Type} (l : List α) (u : α → ℕ) (c d : ℕ) :
    (l.map fun a => c * u a + d).sum = c * (l.map u).sum + d * l.length := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; ring

/-- The step `node e (node x acc) ↦ node x acc`. -/
def consStep : Prog := .node (.comp .tl .hd) (.comp .tl .tl)

/-- Reversing a list. -/
def revProg : Prog :=
  .comp (.node (.lit (.leaf 0)) (.node .id (.lit (.leaf 0)))) (.comp (foldProg consStep) (.comp .tl .tl))

theorem foldl_cons_listCode (l zs : List BTree) :
    l.foldl (fun t a => BTree.node a t) (listCode zs) = listCode (l.reverse ++ zs) := by
  induction l generalizing zs with
  | nil => rfl
  | cons a l ih =>
    rw [List.foldl_cons, List.reverse_cons, List.append_assoc]
    exact ih (a :: zs)

theorem foldl_cons_leaf (l : List BTree) :
    l.foldl (fun t a => BTree.node a t) (.leaf 0) = listCode l.reverse := by
  have h := foldl_cons_listCode l []
  rw [List.append_nil] at h
  exact h

theorem revProg_eval (ys : List BTree) :
    EvalLE revProg (listCode ys) (listCode ys.reverse) (37 * ys.length + 40) := by
  have hf := foldProg_eval (fun t => t) consStep (.leaf 0) (fun a acc => .node a acc)
    (fun _ => 7) ys (.leaf 0) fun a _ acc =>
      ((EvalLE.tl _).comp (EvalLE.hd _)).node ((EvalLE.tl _).comp (EvalLE.tl _))
  rw [List.map_id', foldl_cons_leaf] at hf
  refine (((EvalLE.lit _ _).node ((EvalLE.id _).node (EvalLE.lit _ _))).comp
    (hf.comp ((EvalLE.tl _).comp (EvalLE.tl _)))).mono ?_
  simp only [List.map_const', List.sum_replicate, smul_eq_mul]
  omega

/-! ### The model -/

/-- `f` runs within `t` on the tree machine: one program maps the code of every `a` to the code
of `f a` within `c * (t a + 1)` steps. -/
def TRuns {α β : Type} [Code α] [Code β] (f : α → β) (t : α → ℕ) : Prop :=
  ∃ (P : Prog) (c : ℕ), ∀ a, EvalLE P (enc a) (enc (f a)) (c * (t a + 1))

theorem truthy_enc_bool (b : Bool) : (enc b).truthy = b := by cases b <;> rfl

/-- The step of mapping: `node e (node x acc) ↦ node (P (node e x)) acc`. -/
def mapStep (P : Prog) : Prog := .node (.comp (.node .hd (.comp .tl .hd)) P) (.comp .tl .tl)

/-- Mapping over a list with an environment. -/
def mapProg (P : Prog) : Prog :=
  .comp (.node .hd (.node .tl (.lit (.leaf 0))))
    (.comp (foldProg (mapStep P)) (.comp (.comp .tl .tl) revProg))

theorem foldl_map_listCode {α : Type} (g : α → BTree) (l : List α) (zs : List BTree) :
    l.foldl (fun t a => BTree.node (g a) t) (listCode zs) = listCode ((l.map g).reverse ++ zs) := by
  induction l generalizing zs with
  | nil => rfl
  | cons a l ih =>
    rw [List.foldl_cons, List.map_cons, List.reverse_cons, List.append_assoc]
    exact ih (g a :: zs)

theorem foldl_map_leaf {α : Type} (g : α → BTree) (l : List α) :
    l.foldl (fun t a => BTree.node (g a) t) (.leaf 0) = listCode (l.map g).reverse := by
  have h := foldl_map_listCode g l []
  rw [List.append_nil] at h
  exact h

theorem tRuns_map {α β γ : Type} [Code α] [Code β] [Code γ] {f : γ × α → β} {t : γ × α → ℕ}
    (h : TRuns f t) : TRuns (fun q : γ × List α => q.2.map fun a => f (q.1, a))
      fun q => (q.2.map fun a => t (q.1, a)).sum + q.2.length + 1 := by
  obtain ⟨P, c, hP⟩ := h
  refine ⟨mapProg P, c + 120, fun ⟨e, l⟩ => ?_⟩
  have hf := foldProg_eval enc (mapStep P) (enc e) (fun a acc => .node (enc (f (e, a))) acc)
    (fun a => c * t (e, a) + (c + 10)) l (.leaf 0) fun a _ acc =>
      (((((EvalLE.hd _).node ((EvalLE.tl _).comp (EvalLE.hd _))).comp (hP (e, a))).node
        ((EvalLE.tl _).comp (EvalLE.tl _))).mono (by rw [Nat.mul_add, Nat.mul_one]; omega))
  rw [foldl_map_leaf (fun a => enc (f (e, a))) l] at hf
  have hr := revProg_eval (l.map fun a => enc (f (e, a))).reverse
  rw [List.reverse_reverse, List.length_reverse, List.length_map] at hr
  have hall := ((EvalLE.hd (enc (e, l))).node ((EvalLE.tl (enc (e, l))).node
    (EvalLE.lit (.leaf 0) (enc (e, l))))).comp (hf.comp (((EvalLE.tl _).comp (EvalLE.tl _)).comp hr))
  have hout : enc (l.map fun a => f (e, a)) = listCode (l.map fun a => enc (f (e, a))) := by
    rw [enc_list, List.map_map]; rfl
  show EvalLE _ _ (enc (l.map fun a => f (e, a))) _
  rw [hout]
  refine hall.mono ?_
  simp only [sum_map_affine]
  nlinarith [Nat.zero_le c, Nat.zero_le (l.map fun a => t (e, a)).sum]

/-- The step of filtering: keep `x` when `P (node e x)` is true. -/
def filterStep (P : Prog) : Prog :=
  .cond (.comp (.node .hd (.comp .tl .hd)) P) (.node (.comp .tl .hd) (.comp .tl .tl)) (.comp .tl .tl)

/-- Filtering a list with an environment. -/
def filterProg (P : Prog) : Prog :=
  .comp (.node .hd (.node .tl (.lit (.leaf 0))))
    (.comp (foldProg (filterStep P)) (.comp (.comp .tl .tl) revProg))

theorem foldl_filter_listCode {α : Type} (g : α → BTree) (p : α → Bool) (l : List α)
    (zs : List BTree) :
    l.foldl (fun t a => bif p a then BTree.node (g a) t else t) (listCode zs) =
      listCode (((l.filter p).map g).reverse ++ zs) := by
  induction l generalizing zs with
  | nil => rfl
  | cons a l ih =>
    cases hp : p a with
    | false =>
      simp only [List.foldl_cons, List.filter_cons, hp, Bool.cond_false, Bool.false_eq_true,
        ↓reduceIte]
      exact ih zs
    | true =>
      simp only [List.foldl_cons, List.filter_cons, hp, Bool.cond_true, ↓reduceIte, List.map_cons,
        List.reverse_cons, List.append_assoc]
      exact ih (g a :: zs)

theorem foldl_filter_leaf {α : Type} (g : α → BTree) (p : α → Bool) (l : List α) :
    l.foldl (fun t a => bif p a then BTree.node (g a) t else t) (.leaf 0) =
      listCode ((l.filter p).map g).reverse := by
  have h := foldl_filter_listCode g p l []
  rw [List.append_nil] at h
  exact h

theorem tRuns_filter {α γ : Type} [Code α] [Code γ] {p : γ × α → Bool} {t : γ × α → ℕ}
    (h : TRuns p t) : TRuns (fun q : γ × List α => q.2.filter fun a => p (q.1, a))
      fun q => (q.2.map fun a => t (q.1, a)).sum + q.2.length + 1 := by
  obtain ⟨P, c, hP⟩ := h
  refine ⟨filterProg P, c + 120, fun ⟨e, l⟩ => ?_⟩
  have hf := foldProg_eval enc (filterStep P) (enc e)
    (fun a acc => bif p (e, a) then .node (enc a) acc else acc)
    (fun a => c * t (e, a) + (c + 20)) l (.leaf 0) fun a _ acc => by
      have hc := ((EvalLE.hd (.node (enc e) (.node (enc a) acc))).node
        ((EvalLE.tl _).comp (EvalLE.hd _))).comp (hP (e, a))
      cases hpa : p (e, a)
      · refine (EvalLE.condFalse hc (by rw [hpa]; rfl) ((EvalLE.tl _).comp (EvalLE.tl _))).mono ?_
        rw [Nat.mul_add, Nat.mul_one]
        omega
      · refine (EvalLE.condTrue hc (by rw [hpa]; rfl)
          (((EvalLE.tl _).comp (EvalLE.hd _)).node ((EvalLE.tl _).comp (EvalLE.tl _)))).mono ?_
        rw [Nat.mul_add, Nat.mul_one]
        omega
  rw [foldl_filter_leaf enc (fun a => p (e, a)) l] at hf
  have hr := revProg_eval ((l.filter fun a => p (e, a)).map enc).reverse
  rw [List.reverse_reverse, List.length_reverse, List.length_map] at hr
  have hall := ((EvalLE.hd (enc (e, l))).node ((EvalLE.tl (enc (e, l))).node
    (EvalLE.lit (.leaf 0) (enc (e, l))))).comp (hf.comp (((EvalLE.tl _).comp (EvalLE.tl _)).comp hr))
  refine hall.mono ?_
  have hlen := List.length_filter_le (fun a => p (e, a)) l
  simp only [sum_map_affine]
  nlinarith [Nat.zero_le c, Nat.zero_le (l.map fun a => t (e, a)).sum]

/-- The step of the disjunction. -/
def anyStep : Prog := .cond (.comp .tl .hd) (.lit (.leaf 1)) (.comp .tl .tl)

/-- The disjunction of a list of Booleans. -/
def anyProg : Prog :=
  .comp (.node (.lit (.leaf 0)) (.node .id (.lit (.leaf 0)))) (.comp (foldProg anyStep) (.comp .tl .tl))

theorem foldl_any (l : List Bool) (acc : BTree) :
    l.foldl (fun t (b : Bool) => bif b then BTree.leaf 1 else t) acc =
      bif l.any id then BTree.leaf 1 else acc := by
  induction l generalizing acc with
  | nil => rfl
  | cons b l ih =>
    rw [List.foldl_cons, ih]
    cases b
    · rfl
    · cases l.any id <;> rfl

theorem tRuns_any : TRuns (fun l : List Bool => l.any id) fun l => l.length + 1 := by
  refine ⟨anyProg, 50, fun l => ?_⟩
  have hf := foldProg_eval enc anyStep (.leaf 0) (fun b acc => bif b then .leaf 1 else acc)
    (fun _ => 7) l (.leaf 0) fun b _ acc => by
      cases b
      · exact EvalLE.condFalse ((EvalLE.tl _).comp (EvalLE.hd _)) rfl
          ((EvalLE.tl _).comp (EvalLE.tl _))
      · exact (EvalLE.condTrue ((EvalLE.tl _).comp (EvalLE.hd _)) rfl (EvalLE.lit _ _)).mono
          (by omega)
  rw [foldl_any] at hf
  have hall := ((EvalLE.lit _ _).node ((EvalLE.id _).node (EvalLE.lit _ _))).comp
    (hf.comp ((EvalLE.tl _).comp (EvalLE.tl _)))
  have hout : (bif l.any id then BTree.leaf 1 else BTree.leaf 0) = enc (l.any id) := by
    cases l.any id <;> rfl
  rw [hout] at hall
  refine hall.mono ?_
  simp only [List.map_const', List.sum_replicate, smul_eq_mul]
  omega

/-- One round of the counting loop: `node (leaf i) acc ↦ node (leaf (i - 1)) (node (leaf (i - 1)) acc)`. -/
def decProg : Prog := .comp (.node .hd (.lit (.leaf 1))) (.op .sub)

/-- `List.range` by a counting loop. -/
def rangeProg : Prog :=
  .comp (.node .id (.lit (.leaf 0))) (.comp (.loop .hd (.node decProg (.node decProg .tl))) .tl)

theorem size_mono {a b : ℕ} (h : a ≤ b) : Op.cost a 1 ≤ Op.cost b 1 := by
  unfold Op.cost
  exact Nat.pow_le_pow_left (by have := Nat.size_le_size h; omega) 2

theorem rangeLoop_eval (n : ℕ) : ∀ i, i ≤ n → ∀ zs : List BTree,
    EvalLE (.loop .hd (.node decProg (.node decProg .tl))) (.node (.leaf i) (listCode zs))
      (.node (.leaf 0) (listCode (((List.range i).map BTree.leaf) ++ zs)))
      (i * (2 * Op.cost n 1 + 20) + 2)
  | 0, _, zs => (EvalLE.loopStop (EvalLE.hd _) rfl).mono (by simp)
  | i + 1, hi, zs => by
    have hdec : ∀ acc, EvalLE decProg (.node (.leaf (i + 1)) acc) (.leaf i) (Op.cost n 1 + 4) :=
      fun acc => (((EvalLE.hd _).node (EvalLE.lit _ _)).comp (EvalLE.op Op.sub _)).mono
        (by
          show 1 + 1 + 1 + Op.cost (i + 1) 1 + 1 ≤ Op.cost n 1 + 4
          have := size_mono hi
          omega)
    have hb := (hdec (listCode zs)).node ((hdec (listCode zs)).node (EvalLE.tl _))
    have ih := rangeLoop_eval n i (by omega) (.leaf i :: zs)
    have hout : (List.range i).map BTree.leaf ++ BTree.leaf i :: zs =
        (List.range (i + 1)).map BTree.leaf ++ zs := by
      rw [List.range_succ, List.map_append, List.append_assoc]; rfl
    rw [hout] at ih
    refine (EvalLE.loopStep (EvalLE.hd _) rfl hb ih).mono ?_
    rw [Nat.add_mul, one_mul]
    omega

theorem tRuns_range : TRuns List.range fun n => (n + 1) ^ 3 := by
  refine ⟨rangeProg, 60, fun n => ?_⟩
  have h := rangeLoop_eval n n le_rfl []
  rw [List.append_nil] at h
  have hall := ((EvalLE.id _).node (EvalLE.lit _ _)).comp (h.comp (EvalLE.tl _))
  refine hall.mono ?_
  have hc : Op.cost n 1 ≤ (n + 2) ^ 2 := (Op.cost_le n 1).trans (le_of_eq (by ring_nf))
  have h1 : n * (2 * Op.cost n 1 + 20) ≤ n * (2 * (n + 2) ^ 2 + 20) :=
    Nat.mul_le_mul_left _ (by omega)
  have h2 : n * (2 * (n + 2) ^ 2 + 20) + 10 ≤ 60 * ((n + 1) ^ 3 + 1) := by
    have e1 : n * (2 * (n + 2) ^ 2 + 20) + 10 = 2 * n ^ 3 + 8 * n ^ 2 + 28 * n + 10 := by ring
    have e2 : 60 * ((n + 1) ^ 3 + 1) = 60 * n ^ 3 + 180 * n ^ 2 + 180 * n + 120 := by ring
    rw [e1, e2]
    linarith [Nat.zero_le (n ^ 3), Nat.zero_le (n ^ 2)]
  show 1 + 1 + 1 + (n * (2 * Op.cost n 1 + 20) + 2 + 1 + 1) + 1 ≤ 60 * ((n + 1) ^ 3 + 1)
  omega

/-! ### Folds from the left -/

/-- The step of a fold with an accumulator: `node e (node x acc) ↦ P (node e (node acc x))`. -/
def foldStep (P : Prog) : Prog := .comp (.node .hd (.node (.comp .tl .tl) (.comp .tl .hd))) P

/-- The fold from the left of a step program: the input `node e (node acc L)` is rearranged to
`node e (node L acc)`, the loop folds, and the last accumulator is returned. -/
def foldlProg (P : Prog) : Prog :=
  .comp (.node .hd (.node (.comp .tl .tl) (.comp .tl .hd)))
    (.comp (foldProg (foldStep P)) (.comp .tl .tl))

/-- The program `node .hd (node (comp .tl .tl) (comp .tl .hd))` on `node e (node a b)` gives
`node e (node b a)` in 9 steps. -/
theorem swap_eval (e a b : BTree) :
    EvalLE (.node .hd (.node (.comp .tl .tl) (.comp .tl .hd))) (.node e (.node a b))
      (.node e (.node b a)) 9 :=
  (EvalLE.hd _).node (((EvalLE.tl _).comp (EvalLE.tl _)).node ((EvalLE.tl _).comp (EvalLE.hd _)))

/-- **Folding a list from the left, with an environment and an accumulator.** -/
theorem tRuns_foldl {α β γ : Type} [Code α] [Code β] [Code γ] {f : γ × β × α → β}
    {t : γ × β × α → ℕ} (h : TRuns f t) :
    TRuns (fun q : γ × β × List α => q.2.2.foldl (fun acc a => f (q.1, acc, a)) q.2.1)
      fun q => ((foldAccs (fun acc a => f (q.1, acc, a)) q.2.1 q.2.2).map
        fun p => t (q.1, p.1, p.2)).sum + q.2.2.length + 1 := by
  obtain ⟨P, c, hP⟩ := h
  refine ⟨foldlProg P, c + 120, fun ⟨e, acc, l⟩ => ?_⟩
  have hf := foldProg_eval_code enc (foldStep P) (enc e) (fun a acc => f (e, acc, a))
    (fun a acc => c * (t (e, acc, a) + 1) + 20) (fun a acc => by
      have h0 := swap_eval (enc e) (enc a) (enc acc)
      exact (h0.comp (hP (e, acc, a))).mono (by
        show 9 + c * (t (e, acc, a) + 1) + 1 ≤ c * (t (e, acc, a) + 1) + 20
        omega)) l acc
  have hswap : EvalLE (.node .hd (.node (.comp .tl .tl) (.comp .tl .hd))) (enc (e, acc, l))
      (.node (enc e) (.node (enc l) (enc acc))) 9 := swap_eval _ _ _
  have hout : EvalLE (.comp .tl .tl) (.node (enc e) (.node (.leaf 0)
      (enc (l.foldl (fun acc a => f (e, acc, a)) acc))))
      (enc (l.foldl (fun acc a => f (e, acc, a)) acc)) 3 :=
    (EvalLE.tl _).comp (EvalLE.tl _)
  have hall := hswap.comp (hf.comp hout)
  refine hall.mono ?_
  have hlen : (foldAccs (fun acc a => f (e, acc, a)) acc l).length = l.length := foldAccs_length _ _ _
  have hsum : ((foldAccs (fun acc a => f (e, acc, a)) acc l).map
      fun p => c * (t (e, p.1, p.2) + 1) + 20).sum =
      c * ((foldAccs (fun acc a => f (e, acc, a)) acc l).map fun p => t (e, p.1, p.2)).sum +
        (c + 20) * l.length := by
    rw [show (fun p : β × α => c * (t (e, p.1, p.2) + 1) + 20) =
      fun p => c * t (e, p.1, p.2) + (c + 20) from funext fun p => by ring,
      sum_map_affine, hlen]
  rw [hsum]
  dsimp only
  nlinarith [Nat.zero_le c, Nat.zero_le l.length,
    Nat.zero_le ((foldAccs (fun acc a => f (e, acc, a)) acc l).map fun p => t (e, p.1, p.2)).sum]

/-! ### Length, concatenation and indexing -/

/-- The step of the length: `node e (node x (leaf n)) ↦ leaf (n + 1)`. -/
def lenStep : Prog := .comp (.node (.comp .tl .tl) (.lit (.leaf 1))) (.op .add)

/-- The length of a list, by a loop that counts its nodes. -/
def lengthProg : Prog :=
  .comp (.node (.lit (.leaf 0)) (.node .id (.lit (.leaf 0))))
    (.comp (foldProg lenStep) (.comp .tl .tl))

theorem lenLoop_eval {α : Type} (φ : α → BTree) (e : BTree) (N : ℕ) :
    ∀ (l : List α) (n : ℕ), n + l.length ≤ N →
    EvalLE (foldProg lenStep) (.node e (.node (listCode (l.map φ)) (.leaf n)))
      (.node e (.node (.leaf 0) (.leaf (n + l.length)))) (l.length * (Op.cost N 1 + 30) + 30)
  | [], n, _ => (EvalLE.loopStop ((EvalLE.tl _).comp (EvalLE.hd _)) rfl).mono (by simp)
  | a :: l, n, hn => by
    have hstep :
        EvalLE lenStep (.node e (.node (φ a) (.leaf n))) (.leaf (n + 1)) (Op.cost N 1 + 6) :=
      ((((EvalLE.tl _).comp (EvalLE.tl _)).node (EvalLE.lit _ _)).comp (EvalLE.op Op.add _)).mono
        (by
          show 1 + 1 + 1 + 1 + 1 + Op.cost n 1 + 1 ≤ Op.cost N 1 + 6
          have := size_mono (show n ≤ N by simp only [List.length_cons] at hn; omega)
          omega)
    have h1 := foldBody_eval (rest := listCode (l.map φ)) hstep
    have h2 := lenLoop_eval φ e N l (n + 1) (by simp only [List.length_cons] at hn; omega)
    rw [show n + 1 + l.length = n + (a :: l).length by simp only [List.length_cons]; omega] at h2
    refine (EvalLE.loopStep ((EvalLE.tl _).comp (EvalLE.hd _)) rfl h1 h2).mono ?_
    simp only [List.length_cons]
    rw [Nat.add_mul, one_mul]
    omega

theorem tRuns_length {α : Type} [Code α] :
    TRuns (fun l : List α => l.length) fun l => (l.length + 1) ^ 3 := by
  refine ⟨lengthProg, 60, fun l => ?_⟩
  have h := lenLoop_eval enc (.leaf 0) l.length l 0 (by omega)
  rw [Nat.zero_add] at h
  have hall := ((EvalLE.lit (.leaf 0) (enc l)).node ((EvalLE.id _).node (EvalLE.lit _ _))).comp
    (h.comp ((EvalLE.tl _).comp (EvalLE.tl _)))
  refine hall.mono ?_
  beta_reduce
  have hc : Op.cost l.length 1 ≤ (l.length + 2) ^ 2 :=
    (Op.cost_le l.length 1).trans (le_of_eq (by ring_nf))
  set n := l.length
  have h1 : n * (Op.cost n 1 + 30) ≤ n * ((n + 2) ^ 2 + 30) := Nat.mul_le_mul_left _ (by omega)
  have h2 : n * ((n + 2) ^ 2 + 30) + 40 ≤ 60 * ((n + 1) ^ 3 + 1) := by
    have e1 : n * ((n + 2) ^ 2 + 30) + 40 = n ^ 3 + 4 * n ^ 2 + 34 * n + 40 := by ring
    have e2 : 60 * ((n + 1) ^ 3 + 1) = 60 * n ^ 3 + 180 * n ^ 2 + 180 * n + 120 := by ring
    rw [e1, e2]
    linarith [Nat.zero_le (n ^ 3), Nat.zero_le (n ^ 2)]
  omega

/-- The step of the concatenation: push the entries of the next list onto the accumulator. -/
def flatStep : Prog :=
  .comp (.node (.lit (.leaf 0)) .tl) (.comp (foldProg consStep) (.comp .tl .tl))

/-- Concatenating the lists of a list, by pushing all entries onto an accumulator and reversing
it. -/
def flattenProg : Prog :=
  .comp (.node (.lit (.leaf 0)) (.node .id (.lit (.leaf 0))))
    (.comp (foldProg flatStep) (.comp (.comp .tl .tl) revProg))

theorem foldl_flatten_listCode {α : Type} (g : α → BTree) (l : List (List α)) (zs : List BTree) :
    l.foldl (fun t xs => xs.foldl (fun t' a => BTree.node (g a) t') t) (listCode zs) =
      listCode ((l.flatten.map g).reverse ++ zs) := by
  induction l generalizing zs with
  | nil => rfl
  | cons xs l ih =>
    rw [List.foldl_cons, foldl_map_listCode, ih, List.flatten_cons, List.map_append,
      List.reverse_append, List.append_assoc]

theorem flatStep_eval {α : Type} [Code α] (e : BTree) (xs : List α) (acc : BTree) :
    EvalLE flatStep (.node e (.node (enc xs) acc))
      (xs.foldl (fun t a => BTree.node (enc a) t) acc) (37 * xs.length + 40) := by
  have hf := foldProg_eval enc consStep (.leaf 0) (fun a acc => .node (enc a) acc) (fun _ => 7)
    xs acc fun a _ acc => ((EvalLE.tl _).comp (EvalLE.hd _)).node ((EvalLE.tl _).comp (EvalLE.tl _))
  have hall := ((EvalLE.lit (.leaf 0) (.node e (.node (enc xs) acc))).node (EvalLE.tl _)).comp
    (hf.comp ((EvalLE.tl _).comp (EvalLE.tl _)))
  refine hall.mono ?_
  simp only [List.map_const', List.sum_replicate, smul_eq_mul]
  omega

theorem tRuns_flatten {α : Type} [Code α] :
    TRuns (fun l : List (List α) => l.flatten) fun l => (l.map List.length).sum + l.length := by
  refine ⟨flattenProg, 120, fun l => ?_⟩
  have hf := foldProg_eval enc flatStep (.leaf 0)
    (fun xs acc => xs.foldl (fun t a => BTree.node (enc a) t) acc)
    (fun xs => 37 * xs.length + 40) l (.leaf 0) fun xs _ acc => flatStep_eval _ xs acc
  rw [show (BTree.leaf 0) = listCode [] from rfl, foldl_flatten_listCode, List.append_nil] at hf
  have hr := revProg_eval (l.flatten.map enc).reverse
  rw [List.reverse_reverse, List.length_reverse, List.length_map] at hr
  have hall := ((EvalLE.lit (listCode []) (enc l)).node ((EvalLE.id _).node (EvalLE.lit _ _))).comp
    (hf.comp (((EvalLE.tl _).comp (EvalLE.tl _)).comp hr))
  have hout : enc l.flatten = listCode (l.flatten.map enc) := rfl
  rw [hout]
  refine hall.mono ?_
  have hs : (l.map fun xs => 37 * xs.length + 40).sum =
      37 * (l.map List.length).sum + 40 * l.length := by
    rw [show (fun xs : List α => 37 * xs.length + 40) = fun xs => 37 * List.length xs + 40 from rfl,
      sum_map_affine]
  rw [hs, List.length_flatten]
  beta_reduce
  omega

/-- One round of the index loop: `node l (leaf i) ↦ node (tl l) (leaf (i - 1))`. -/
def dropStep : Prog := .node (.comp .hd .tl) (.comp (.node .tl (.lit (.leaf 1))) (.op .sub))

/-- The entry at an index, or the default `d`: drop as many entries, then take the head. -/
def getDProg (d : BTree) : Prog := .comp (.loop .tl dropStep) (.cond .hd (.comp .hd .hd) (.lit d))

theorem tl_listCode (zs : List BTree) : (listCode zs).tl = listCode zs.tail := by
  cases zs <;> rfl

theorem dropLoop_eval (N : ℕ) : ∀ i, i ≤ N → ∀ zs : List BTree,
    EvalLE (.loop .tl dropStep) (.node (listCode zs) (.leaf i))
      (.node (listCode (zs.drop i)) (.leaf 0)) (i * (Op.cost N 1 + 10) + 2)
  | 0, _, zs => (EvalLE.loopStop (EvalLE.tl _) rfl).mono (by simp)
  | i + 1, hi, zs => by
    have hb : EvalLE dropStep (.node (listCode zs) (.leaf (i + 1)))
        (.node (listCode zs.tail) (.leaf i)) (Op.cost N 1 + 8) := by
      have h := ((EvalLE.hd (.node (listCode zs) (.leaf (i + 1)))).comp (EvalLE.tl _)).node
        (((EvalLE.tl _).node (EvalLE.lit (.leaf 1) _)).comp (EvalLE.op Op.sub _))
      rw [show (BTree.node (listCode zs) (.leaf (i + 1))).hd.tl = listCode zs.tail from
        tl_listCode zs] at h
      refine h.mono ?_
      show 1 + 1 + 1 + (1 + 1 + 1 + Op.cost (i + 1) 1 + 1) + 1 ≤ Op.cost N 1 + 8
      have := size_mono hi
      omega
    have ih := dropLoop_eval N i (by omega) zs.tail
    rw [List.drop_tail] at ih
    refine (EvalLE.loopStep (EvalLE.tl _) rfl hb ih).mono ?_
    rw [Nat.add_mul, one_mul]
    omega

theorem getD_eq_drop {α : Type} (l : List α) (i : ℕ) (d : α) :
    l.getD i d = match l.drop i with
      | [] => d
      | a :: _ => a := by
  rw [List.getD_eq_getElem?_getD, ← List.head?_drop]
  cases l.drop i <;> rfl

theorem tRuns_getD {α : Type} [Code α] (d : α) :
    TRuns (fun q : List α × ℕ => q.1.getD q.2 d) fun q => (q.2 + 1) ^ 3 := by
  refine ⟨getDProg (enc d), 60, fun ⟨l, i⟩ => ?_⟩
  have h := dropLoop_eval i i le_rfl (l.map enc)
  rw [← List.map_drop] at h
  have hout : enc ((l, i).1.getD (l, i).2 d) =
      (match l.drop i with
        | [] => enc d
        | a :: _ => enc a) := by
    show enc (l.getD i d) = _
    rw [getD_eq_drop]
    cases l.drop i <;> rfl
  rw [hout]
  have hc : Op.cost i 1 ≤ (i + 2) ^ 2 := (Op.cost_le i 1).trans (le_of_eq (by ring_nf))
  have h1 : i * (Op.cost i 1 + 10) ≤ i * ((i + 2) ^ 2 + 10) := Nat.mul_le_mul_left _ (by omega)
  have h2 : i * ((i + 2) ^ 2 + 10) + 10 ≤ 60 * ((i + 1) ^ 3 + 1) := by
    have e1 : i * ((i + 2) ^ 2 + 10) + 10 = i ^ 3 + 4 * i ^ 2 + 14 * i + 10 := by ring
    have e2 : 60 * ((i + 1) ^ 3 + 1) = 60 * i ^ 3 + 180 * i ^ 2 + 180 * i + 120 := by ring
    rw [e1, e2]
    linarith [Nat.zero_le (i ^ 3), Nat.zero_le (i ^ 2)]
  cases hd : l.drop i with
  | nil =>
    rw [hd] at h
    refine (h.comp (EvalLE.condFalse (EvalLE.hd _) rfl (EvalLE.lit _ _))).mono ?_
    show i * (Op.cost i 1 + 10) + 2 + (1 + 1 + 1) + 1 ≤ 60 * ((i + 1) ^ 3 + 1)
    omega
  | cons a rest =>
    rw [hd] at h
    refine (h.comp (EvalLE.condTrue (EvalLE.hd _) rfl ((EvalLE.hd _).comp (EvalLE.hd _)))).mono ?_
    show i * (Op.cost i 1 + 10) + 2 + (1 + (1 + 1 + 1) + 1) + 1 ≤ 60 * ((i + 1) ^ 3 + 1)
    omega

/-- **The tree machine as a cost model**: every law of `CostModel` holds. -/
def treeModel : CostModel where
  Runs f t := TRuns f t
  mono h ht := by
    obtain ⟨P, c, hP⟩ := h
    exact ⟨P, c, fun a => (hP a).mono (Nat.mul_le_mul_left _ (by have := ht a; omega))⟩
  recode h hfg := by
    obtain ⟨P, c, hP⟩ := h
    exact ⟨P, c, fun a => by rw [hfg]; exact hP a⟩
  ident := ⟨0, .id, 1, fun a => (EvalLE.id _).mono (by omega)⟩
  const b := ⟨0, .lit (enc b), 1, fun _ => (EvalLE.lit _ _).mono (by omega)⟩
  comp {_ _ _} _ _ _ f g t s hf hg := by
    obtain ⟨P, c, hP⟩ := hf
    obtain ⟨Q, d, hQ⟩ := hg
    refine ⟨.comp P Q, c + d + 1, fun a => ((hP a).comp (hQ (f a))).mono ?_⟩
    nlinarith [Nat.zero_le (t a), Nat.zero_le (s (f a))]
  pair {_ _ _} _ _ _ f g t s hf hg := by
    obtain ⟨P, c, hP⟩ := hf
    obtain ⟨Q, d, hQ⟩ := hg
    refine ⟨.node P Q, c + d + 1, fun a => ((hP a).node (hQ a)).mono ?_⟩
    nlinarith [Nat.zero_le (t a), Nat.zero_le (s a)]
  fst := ⟨0, .hd, 1, fun _ => (EvalLE.hd _).mono (by omega)⟩
  snd := ⟨0, .tl, 1, fun _ => (EvalLE.tl _).mono (by omega)⟩
  branch {_ _} _ _ c f g tc tf tg hc hf hg := by
    obtain ⟨C, x, hC⟩ := hc
    obtain ⟨P, y, hP⟩ := hf
    obtain ⟨Q, z, hQ⟩ := hg
    refine ⟨.cond C P Q, x + y + z + 1, fun a => ?_⟩
    cases hca : c a
    · have hQ' : EvalLE Q (enc a) (enc (bif c a then f a else g a)) (z * (tg a + 1)) := by
        rw [hca]; exact hQ a
      refine (EvalLE.condFalse (hC a) (by rw [truthy_enc_bool, hca]) hQ').mono ?_
      nlinarith [Nat.zero_le (tc a), Nat.zero_le (tf a), Nat.zero_le (tg a)]
    · have hP' : EvalLE P (enc a) (enc (bif c a then f a else g a)) (y * (tf a + 1)) := by
        rw [hca]; exact hP a
      refine (EvalLE.condTrue (hC a) (by rw [truthy_enc_bool, hca]) hP').mono ?_
      nlinarith [Nat.zero_le (tc a), Nat.zero_le (tf a), Nat.zero_le (tg a)]
  map h := tRuns_map h
  filter h := tRuns_filter h
  any := ⟨1, by
    obtain ⟨P, c, hP⟩ := tRuns_any
    exact ⟨P, c, fun l => (hP l).mono (by simp)⟩⟩
  range := ⟨1, 3, by
    obtain ⟨P, c, hP⟩ := tRuns_range
    exact ⟨P, c, fun n => (hP n).mono (by simp)⟩⟩
  length {α} _ := ⟨1, 3, by
    obtain ⟨P, c, hP⟩ := tRuns_length (α := α)
    exact ⟨P, c, fun l => (hP l).mono (by simp)⟩⟩
  flatten {α} _ := ⟨1, by
    obtain ⟨P, c, hP⟩ := tRuns_flatten (α := α)
    exact ⟨P, c, fun l => (hP l).mono (Nat.mul_le_mul_left _ (by beta_reduce; omega))⟩⟩
  getD d := ⟨1, 3, by
    obtain ⟨P, c, hP⟩ := tRuns_getD d
    exact ⟨P, c, fun q => (hP q).mono (by simp)⟩⟩
  foldl h := tRuns_foldl h
  arith o := ⟨.op o, 1, fun q => (EvalLE.op o _).mono (by
    show Op.cost q.1 q.2 ≤ 1 * (Op.cost q.1 q.2 + 1)
    omega)⟩

end Param

end HasseTreedepth
