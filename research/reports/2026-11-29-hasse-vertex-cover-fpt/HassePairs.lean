import HasseWordFlow

/-! Unreduced pairs of integers over the register file. A **pair** is a numerator
word and a denominator word on two stacks. Addition cross-multiplies, multiplication
multiplies componentwise, negation negates the numerator and scaling multiplies the
numerator by a word. No pair is reduced. Each operation consumes its operand words and
pushes the words of the exact integer components of the result on its output pair, at
every width, modulo the width. Words move between stacks and the unit through `binInto`
and `unInto`, which run a binary or unary operation of the unit from word stacks. The
costs are exact. -/
namespace HasseCounting.Stack.Arith

open HasseCounting.Stack Routines

variable {K : Type} [DecidableEq K]

local notation:max s "[" k " ↦ " v "]" => Function.update s k v

/-! ### Distinct stacks -/

omit [DecidableEq K] in
/-- The head of a duplicate-free cons is not in its tail. -/
theorem nodup_head {a : K} {l : List K} (h : (a :: l).Nodup) : a ∉ l := (List.nodup_cons.mp h).1

omit [DecidableEq K] in
/-- The tail of a duplicate-free cons is duplicate-free. -/
theorem nodup_tail {a : K} {l : List K} (h : (a :: l).Nodup) : l.Nodup := (List.nodup_cons.mp h).2

omit [DecidableEq K] in
/-- An element of a duplicate-free list is in none of the lists behind it. -/
theorem nodup_mid {l : List K} {a : K} {m : List K} (h : (l ++ a :: m).Nodup) :
    ∀ x ∈ m, x ≠ a :=
  fun _ hx e => nodup_head (List.nodup_append.mp h).2.1 (e ▸ hx)

omit [DecidableEq K] in
/-- No element of the first list of a duplicate-free concatenation is in the second. -/
theorem nodup_tail_mem {l m : List K} (h : (l ++ m).Nodup) : ∀ x ∈ l, x ∉ m :=
  fun x hx hy => (List.nodup_append.mp h).2.2 x hx x hy rfl

omit [DecidableEq K] in
/-- Not a member of a concatenation. -/
theorem not_mem_append {a : K} {l m : List K} (h1 : a ∉ l) (h2 : a ∉ m) : a ∉ l ++ m := by
  simp [List.mem_append, h1, h2]

omit [DecidableEq K] in
/-- Not in the tail of a cons one is not in. -/
theorem not_mem_cons_of {a : K} {l : List K} {x : K} (h : a ∉ x :: l) : a ∉ l :=
  fun hm => h (List.mem_cons_of_mem _ hm)

/-- The registers of a unit on distinct stacks have distinct stacks. -/
theorem Wiring.map_ne' {u : Wiring K} (h : u.list.Nodup) {x y : Alu} (e : x ≠ y) :
    u.map x ≠ u.map y := by
  rintro eq
  have hx : (u.rename h).inv (u.map x) = some x := (u.rename h).inv_map x
  have hy : (u.rename h).inv (u.map y) = some y := (u.rename h).inv_map y
  rw [eq] at hx
  exact e (Option.some.inj (hx.symm.trans hy))

omit [DecidableEq K] in
/-- Every register's stack is in the list of the unit's stacks. -/
theorem Wiring.map_mem (u : Wiring K) (x : Alu) : u.map x ∈ u.list := by
  rcases x with _ | _ | _ | _ | _ | _ | ⟨⟨⟩⟩ <;> simp [Wiring.list, Wiring.map]

theorem Wiring.out_ne_rhs {u : Wiring K} (h : u.list.Nodup) : u.out ≠ u.rhs :=
  Wiring.map_ne' h (x := .acc) (y := .operand) (by decide)

theorem Wiring.out_ne_lhs {u : Wiring K} (h : u.list.Nodup) : u.out ≠ u.lhs :=
  Wiring.map_ne' h (x := .acc) (y := .other (some ())) (by decide)

/-- The stacks of a clear unit are not its operands. -/
theorem Wiring.other_ne {u : Wiring K} (h : u.list.Nodup) :
    u.out ≠ u.rhs ∧ u.out ≠ u.lhs ∧ u.factor ≠ u.rhs ∧ u.factor ≠ u.lhs ∧
      u.saved ≠ u.rhs ∧ u.saved ≠ u.lhs ∧ u.result ≠ u.rhs ∧ u.result ≠ u.lhs ∧
      u.quo ≠ u.rhs ∧ u.quo ≠ u.lhs ∧ u.lhs ≠ u.rhs :=
  ⟨Wiring.map_ne' h (x := .acc) (y := .operand) (by decide),
    Wiring.map_ne' h (x := .acc) (y := .other (some ())) (by decide),
    Wiring.map_ne' h (x := .factor) (y := .operand) (by decide),
    Wiring.map_ne' h (x := .factor) (y := .other (some ())) (by decide),
    Wiring.map_ne' h (x := .saved) (y := .operand) (by decide),
    Wiring.map_ne' h (x := .saved) (y := .other (some ())) (by decide),
    Wiring.map_ne' h (x := .result) (y := .operand) (by decide),
    Wiring.map_ne' h (x := .result) (y := .other (some ())) (by decide),
    Wiring.map_ne' h (x := .other none) (y := .operand) (by decide),
    Wiring.map_ne' h (x := .other none) (y := .other (some ())) (by decide),
    Wiring.map_ne' h (x := .other (some ())) (y := .operand) (by decide)⟩

/-! ### The unit from word stacks -/

/-- The unit holds the words of `x` and `y` on its operands and nothing else. -/
def Wiring.Ready (u : Wiring K) (s : Store K) (w : ℕ) (x y : ℤ) : Prop :=
  s u.lhs = enc w x ∧ s u.rhs = enc w y ∧ s u.out = [] ∧ s u.factor = [] ∧ s u.saved = [] ∧
    s u.result = [] ∧ s u.quo = []

/-- The unit holds the word of `x` on its left operand and nothing else. -/
def Wiring.ReadyL (u : Wiring K) (s : Store K) (w : ℕ) (x : ℤ) : Prop :=
  s u.lhs = enc w x ∧ s u.rhs = [] ∧ s u.out = [] ∧ s u.factor = [] ∧ s u.saved = [] ∧
    s u.result = [] ∧ s u.quo = []

/-- A clear unit stays clear on a stack outside it. -/
theorem Wiring.Clear.upd {u : Wiring K} {s : Store K} (h : u.Clear s) {A : K} (hA : A ∉ u.list)
    {v : List Bool} : u.Clear (s[A ↦ v]) := fun X hX => by
  have hXA : X ≠ A := fun e => hA (e ▸ hX)
  simp only [Function.update_of_ne hXA]
  exact h X hX

/-- Two words moved onto the operands of a clear unit make it ready. -/
theorem Wiring.Ready.clear {u : Wiring K} {s : Store K} {w x y} (h : u.list.Nodup)
    (hc : u.Clear s) : u.Ready (s[u.lhs ↦ enc w x][u.rhs ↦ enc w y]) w x y := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := Wiring.other_ne h
  refine ⟨?_, Function.update_self _ _ _, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Function.update_of_ne h11, Function.update_self]
  · simp only [Function.update_of_ne h1, Function.update_of_ne h2, show s u.out = [] from hc _ (u.map_mem .acc)]
  · simp only [Function.update_of_ne h3, Function.update_of_ne h4, show s u.factor = [] from hc _ (u.map_mem .factor)]
  · simp only [Function.update_of_ne h5, Function.update_of_ne h6, show s u.saved = [] from hc _ (u.map_mem .saved)]
  · simp only [Function.update_of_ne h7, Function.update_of_ne h8, show s u.result = [] from hc _ (u.map_mem .result)]
  · simp only [Function.update_of_ne h9, Function.update_of_ne h10, show s u.quo = [] from hc _ (u.map_mem (.other none))]

/-- A word moved onto the left operand of a clear unit makes it ready. -/
theorem Wiring.ReadyL.clear {u : Wiring K} {s : Store K} {w x} (h : u.list.Nodup)
    (hc : u.Clear s) : u.ReadyL (s[u.lhs ↦ enc w x]) w x := by
  obtain ⟨-, h2, -, h4, -, h6, -, h8, -, h10, h11⟩ := Wiring.other_ne h
  refine ⟨Function.update_self _ _ _, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Function.update_of_ne (Ne.symm h11), show s u.rhs = [] from hc _ (u.map_mem .operand)]
  · simp only [Function.update_of_ne h2, show s u.out = [] from hc _ (u.map_mem .acc)]
  · simp only [Function.update_of_ne h4, show s u.factor = [] from hc _ (u.map_mem .factor)]
  · simp only [Function.update_of_ne h6, show s u.saved = [] from hc _ (u.map_mem .saved)]
  · simp only [Function.update_of_ne h8, show s u.result = [] from hc _ (u.map_mem .result)]
  · simp only [Function.update_of_ne h10, show s u.quo = [] from hc _ (u.map_mem (.other none))]

/-- A binary operation of the unit on the words on `A` and `B`, its result pushed on
`C` through the empty `T`. -/
def binInto (u : Wiring K) (A B C T : K) (op : Flow K) : Flow K :=
  .seq (moveWord A u.lhs T) (.seq (moveWord B u.rhs T) (.seq op (moveWord u.out C T)))

/-- `op` runs from the ready unit and leaves the word of `f x y` on its output. -/
def UnitBin (u : Wiring K) (w : ℕ) (x y : ℤ) (f : ℤ → ℤ → ℤ) (op : Flow K) (c : ℕ) : Prop :=
  ∀ s : Store K, u.Ready s w x y →
    Runs op s (s[u.lhs ↦ []][u.rhs ↦ []][u.out ↦ enc w (f x y)]) c

theorem binInto_runs (u : Wiring K) {A B C T : K} (h : (A :: B :: C :: T :: u.list).Nodup)
    (w : ℕ) (x y : ℤ) (f : ℤ → ℤ → ℤ) (c : ℕ) {op : Flow K} {s : Store K} (hA : s A = enc w x)
    (hB : s B = enc w y) (hu : u.Clear s) (hT : s T = []) (hop : UnitBin u w x y f op c) :
    Runs (binInto u A B C T op) s
      (s[A ↦ []][B ↦ []][C ↦ enc w (f x y) ++ s C]) (c + 3*(2*w+2)) := by
  have h' := h
  simp only [Wiring.list] at h'
  nodup_ne h'
  have hu' : u.list.Nodup := by simp only [Wiring.list]; nodup_intro
  have hl : s u.lhs = [] := hu _ (by simp [Wiring.list])
  have hr : s u.rhs = [] := hu _ (by simp [Wiring.list])
  have ho : s u.out = [] := hu _ (by simp [Wiring.list])
  have c1 := (moveWord_runs (A := A) (B := u.lhs) (T := T) (by nodup_intro) (enc w x) hA hT).congr
    rfl (by rw [enc_length])
  have c2 := (moveWord_runs (A := B) (B := u.rhs) (T := T) (by nodup_intro) (enc w y)
    (s := s[A ↦ []][u.lhs ↦ enc w x ++ s u.lhs]) (by simp [*]) (by simp [*])).congr rfl
    (by rw [enc_length])
  have hA1 : A ∉ u.list := not_mem_cons_of (not_mem_cons_of (not_mem_cons_of (nodup_head h)))
  have hB1 : B ∉ u.list :=
    not_mem_cons_of (not_mem_cons_of (nodup_head (nodup_tail h) : B ∉ C :: T :: u.list))
  have hu1 : u.Clear s[A ↦ []] := hu.upd hA1
  have hu2 : u.Clear s[A ↦ []][B ↦ []] := hu1.upd hB1
  let s2 : Store K := (s[A ↦ []][u.lhs ↦ enc w x ++ s u.lhs])[B ↦ []][u.rhs ↦ enc w y ++
    (s[A ↦ []][u.lhs ↦ enc w x ++ s u.lhs]) u.rhs]
  have e2 : s2 = s[A ↦ []][B ↦ []][u.lhs ↦ enc w x][u.rhs ↦ enc w y] := by
    simp only [s2]
    funext k
    chain_at k [A, B, u.lhs, u.rhs]
  have hs2 : u.Ready s2 w x y := e2 ▸ Wiring.Ready.clear hu' hu2
  have c3 := hop s2 hs2
  rw [e2] at c3
  have c2' : Runs (moveWord B u.rhs T) (s[A ↦ []][u.lhs ↦ enc w x ++ s u.lhs]) s2 (2*w+2) := c2
  rw [e2] at c2'
  have c4 := (moveWord_runs (A := u.out) (B := C) (T := T) (by nodup_intro) (enc w (f x y))
    (s := s[A ↦ []][B ↦ []][u.lhs ↦ enc w x][u.rhs ↦ enc w y][u.lhs ↦ []][u.rhs ↦ []]
      [u.out ↦ enc w (f x y)]) (by simp) (by simp [*])).congr rfl (by rw [enc_length])
  have e4 : s[A ↦ []][B ↦ []][u.lhs ↦ enc w x][u.rhs ↦ enc w y][u.lhs ↦ []][u.rhs ↦ []]
      [u.out ↦ enc w (f x y)][u.out ↦ []][C ↦ enc w (f x y) ++
        (s[A ↦ []][B ↦ []][u.lhs ↦ enc w x][u.rhs ↦ enc w y][u.lhs ↦ []][u.rhs ↦ []]
          [u.out ↦ enc w (f x y)]) C] =
      s[A ↦ []][B ↦ []][C ↦ enc w (f x y) ++ s C] := by
    funext k
    chain_at k [A, B, u.lhs, u.rhs, u.out, C]
  rw [e4] at c4
  exact (c1.seq (c2'.seq (c3.seq c4))).congr rfl (by ring)

/-- The unit's addition from two word stacks into a third. -/
def addInto (u : Wiring K) (A B C T : K) : Flow K := binInto u A B C T (addFlow u)

theorem addInto_runs (u : Wiring K) {A B C T : K} (h : (A :: B :: C :: T :: u.list).Nodup)
    (w : ℕ) (x y : ℤ) {s : Store K} (hA : s A = enc w x) (hB : s B = enc w y)
    (hu : u.Clear s) (hT : s T = []) :
    Runs (addInto u A B C T) s (s[A ↦ []][B ↦ []][C ↦ enc w (x+y) ++ s C]) (8*w+8) := by
  have h' := h
  simp only [Wiring.list] at h'
  nodup_ne h'
  have hu' : u.list.Nodup := by simp only [Wiring.list]; nodup_intro
  refine (binInto_runs u h w x y (·+·) (2*w+2) hA hB hu hT ?_).congr rfl (by ring)
  intro s hr
  obtain ⟨h1, h2, h3, _, h5, _, _⟩ := hr
  exact addFlow_runs u hu' w x y h1 h2 h3 h5

/-- The unit's subtraction from two word stacks into a third. -/
def subInto (u : Wiring K) (A B C T : K) : Flow K := binInto u A B C T (subFlow u)

theorem subInto_runs (u : Wiring K) {A B C T : K} (h : (A :: B :: C :: T :: u.list).Nodup)
    (w : ℕ) (x y : ℤ) {s : Store K} (hA : s A = enc w x) (hB : s B = enc w y)
    (hu : u.Clear s) (hT : s T = []) :
    Runs (subInto u A B C T) s (s[A ↦ []][B ↦ []][C ↦ enc w (x-y) ++ s C]) (8*w+8) := by
  have h' := h
  simp only [Wiring.list] at h'
  nodup_ne h'
  have hu' : u.list.Nodup := by simp only [Wiring.list]; nodup_intro
  refine (binInto_runs u h w x y (·-·) (2*w+2) hA hB hu hT ?_).congr rfl (by ring)
  intro s hr
  obtain ⟨h1, h2, h3, _, h5, _, _⟩ := hr
  exact subFlow_runs u hu' w x y h1 h2 h3 h5

/-- The unit's multiplication from two word stacks into a third. -/
def mulInto (u : Wiring K) (A B C T : K) : Flow K := binInto u A B C T (mulFlow u)

theorem mulInto_runs (u : Wiring K) {A B C T : K} (h : (A :: B :: C :: T :: u.list).Nodup)
    (w : ℕ) (x y : ℤ) {s : Store K} (hA : s A = enc w x) (hB : s B = enc w y)
    (hu : u.Clear s) (hT : s T = []) :
    Runs (mulInto u A B C T) s (s[A ↦ []][B ↦ []][C ↦ enc w (x*y) ++ s C])
      (6*w+6+mulCost w) := by
  have h' := h
  simp only [Wiring.list] at h'
  nodup_ne h'
  have hu' : u.list.Nodup := by simp only [Wiring.list]; nodup_intro
  refine (binInto_runs u h w x y (·*·) (mulCost w) hA hB hu hT ?_).congr rfl (by ring)
  intro s hr
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hr
  exact mulFlow_runs u hu' w x y h1 h2 h3 h4 h5 h6 h7

/-- A unary operation of the unit on the word on `A`, its result pushed on `C` through
the empty `T`. -/
def unInto (u : Wiring K) (A C T : K) (op : Flow K) : Flow K :=
  .seq (moveWord A u.lhs T) (.seq op (moveWord u.out C T))

/-- `op` runs from the ready unit and leaves the word of `f x` on its output. -/
def UnitUn (u : Wiring K) (w : ℕ) (x : ℤ) (f : ℤ → ℤ) (op : Flow K) (c : ℕ) : Prop :=
  ∀ s : Store K, u.ReadyL s w x →
    Runs op s (s[u.lhs ↦ []][u.out ↦ enc w (f x)]) c

theorem unInto_runs (u : Wiring K) {A C T : K} (h : (A :: C :: T :: u.list).Nodup)
    (w : ℕ) (x : ℤ) (f : ℤ → ℤ) (c : ℕ) {op : Flow K} {s : Store K} (hA : s A = enc w x)
    (hu : u.Clear s) (hT : s T = []) (hop : UnitUn u w x f op c) :
    Runs (unInto u A C T op) s (s[A ↦ []][C ↦ enc w (f x) ++ s C]) (c + 2*(2*w+2)) := by
  have h' := h
  simp only [Wiring.list] at h'
  nodup_ne h'
  have hu' : u.list.Nodup := by simp only [Wiring.list]; nodup_intro
  have hl : s u.lhs = [] := hu _ (by simp [Wiring.list])
  have hl : s u.lhs = [] := hu _ (by simp [Wiring.list])
  have ho : s u.out = [] := hu _ (by simp [Wiring.list])
  have c1 := (moveWord_runs (A := A) (B := u.lhs) (T := T) (by nodup_intro) (enc w x) hA hT).congr
    rfl (by rw [enc_length])
  let s1 : Store K := s[A ↦ []][u.lhs ↦ enc w x ++ s u.lhs]
  have e1 : s1 = s[A ↦ []][u.lhs ↦ enc w x] := by
    simp only [s1]
    funext k
    chain_at k [A, u.lhs]
  have hs1 : u.ReadyL s1 w x :=
    e1 ▸ Wiring.ReadyL.clear hu' (hu.upd (not_mem_cons_of (not_mem_cons_of (nodup_head h))))
  have c2 := hop s1 hs1
  rw [e1] at c2
  have c1' : Runs (moveWord A u.lhs T) s s1 (2*w+2) := c1
  rw [e1] at c1'
  have c3 := (moveWord_runs (A := u.out) (B := C) (T := T) (by nodup_intro) (enc w (f x))
    (s := s[A ↦ []][u.lhs ↦ enc w x][u.lhs ↦ []][u.out ↦ enc w (f x)]) (by simp) (by simp [*])).congr
    rfl (by rw [enc_length])
  have e3 : s[A ↦ []][u.lhs ↦ enc w x][u.lhs ↦ []][u.out ↦ enc w (f x)][u.out ↦ []]
      [C ↦ enc w (f x) ++
        (s[A ↦ []][u.lhs ↦ enc w x][u.lhs ↦ []][u.out ↦ enc w (f x)]) C] =
      s[A ↦ []][C ↦ enc w (f x) ++ s C] := by
    funext k
    chain_at k [A, u.lhs, u.out, C]
  rw [e3] at c3
  exact (c1'.seq (c2.seq c3)).congr rfl (by ring)

/-- The unit's negation of a word on `A` into `C`. -/
def negInto (u : Wiring K) (A C T : K) : Flow K := unInto u A C T (negFlow u)

theorem negInto_runs (u : Wiring K) {A C T : K} (h : (A :: C :: T :: u.list).Nodup)
    (w : ℕ) (x : ℤ) {s : Store K} (hA : s A = enc w x) (hu : u.Clear s) (hT : s T = []) :
    Runs (negInto u A C T) s (s[A ↦ []][C ↦ enc w (-x) ++ s C]) (6*w+6) := by
  have h' := h
  simp only [Wiring.list] at h'
  nodup_ne h'
  have hu' : u.list.Nodup := by simp only [Wiring.list]; nodup_intro
  refine (unInto_runs u h w x (fun z => -z) (2*w+2) hA hu hT ?_).congr rfl (by ring)
  intro s hr
  obtain ⟨h1, _, h3, _, h5, _, _⟩ := hr
  exact negFlow_runs u hu' w x h1 h3 h5

/-! ### Avoided stacks -/

theorem subFlow_avoids (u : Wiring K) {Z : K} (hZ : Z ∉ u.list) : (subFlow u).Avoids Z :=
  Flow.avoids_call (u.map_ne hZ) _ fun _ => trivial

theorem negFlow_avoids (u : Wiring K) {Z : K} (hZ : Z ∉ u.list) : (negFlow u).Avoids Z :=
  Flow.avoids_call (u.map_ne hZ) _ fun _ => trivial

theorem binInto_avoids (u : Wiring K) {A B C T Z : K} {op : Flow K}
    (hZ : Z ∉ A :: B :: C :: T :: u.list) (hop : op.Avoids Z) :
    (binInto u A B C T op).Avoids Z := by
  simp only [List.mem_cons, not_or] at hZ
  obtain ⟨h1, h2, h3, h4, hu⟩ := hZ
  exact ⟨moveWord_avoids (Ne.symm h1) (u.map_ne hu (.other (some ()))) (Ne.symm h4),
    moveWord_avoids (Ne.symm h2) (u.map_ne hu .operand) (Ne.symm h4), hop,
    moveWord_avoids (u.map_ne hu .acc) (Ne.symm h3) (Ne.symm h4)⟩

theorem addInto_avoids (u : Wiring K) {A B C T Z : K} (hZ : Z ∉ A :: B :: C :: T :: u.list) :
    (addInto u A B C T).Avoids Z :=
  binInto_avoids u hZ
    (addFlow_avoids u (not_mem_cons_of (not_mem_cons_of (not_mem_cons_of (not_mem_cons_of hZ)))))

theorem subInto_avoids (u : Wiring K) {A B C T Z : K} (hZ : Z ∉ A :: B :: C :: T :: u.list) :
    (subInto u A B C T).Avoids Z :=
  binInto_avoids u hZ
    (subFlow_avoids u (not_mem_cons_of (not_mem_cons_of (not_mem_cons_of (not_mem_cons_of hZ)))))

theorem mulInto_avoids (u : Wiring K) {A B C T Z : K} (hZ : Z ∉ A :: B :: C :: T :: u.list) :
    (mulInto u A B C T).Avoids Z :=
  binInto_avoids u hZ
    (mulFlow_avoids u (not_mem_cons_of (not_mem_cons_of (not_mem_cons_of (not_mem_cons_of hZ)))))

theorem unInto_avoids (u : Wiring K) {A C T Z : K} {op : Flow K}
    (hZ : Z ∉ A :: C :: T :: u.list) (hop : op.Avoids Z) :
    (unInto u A C T op).Avoids Z := by
  simp only [List.mem_cons, not_or] at hZ
  obtain ⟨h1, h2, h3, hu⟩ := hZ
  exact ⟨moveWord_avoids (Ne.symm h1) (u.map_ne hu (.other (some ()))) (Ne.symm h3), hop,
    moveWord_avoids (u.map_ne hu .acc) (Ne.symm h2) (Ne.symm h3)⟩

theorem negInto_avoids (u : Wiring K) {A C T Z : K} (hZ : Z ∉ A :: C :: T :: u.list) :
    (negInto u A C T).Avoids Z :=
  unInto_avoids u hZ (negFlow_avoids u (not_mem_cons_of (not_mem_cons_of (not_mem_cons_of hZ))))

/-! ### Pairs -/

/-- A pair of stacks: the numerator word and the denominator word of an unreduced
fraction. -/
structure Pair (K : Type) where
  /-- The numerator. -/
  num : K
  /-- The denominator. -/
  den : K

/-- The stacks of a pair. -/
def Pair.list (p : Pair K) : List K := [p.num, p.den]

/-- Both stacks of a pair are empty. -/
def Pair.Clear (p : Pair K) (s : Store K) : Prop := ∀ A ∈ p.list, s A = []

omit [DecidableEq K] in
theorem Pair.Clear_eq (p : Pair K) {s : Store K} (h : p.Clear s) : s p.num = [] ∧ s p.den = [] :=
  ⟨h _ (by simp [Pair.list]), h _ (by simp [Pair.list])⟩

omit [DecidableEq K] in
theorem Pair.Clear_of (p : Pair K) {s : Store K} (hn : s p.num = []) (hd : s p.den = []) :
    p.Clear s := by
  intro A hA
  simp only [Pair.list, List.mem_cons, List.not_mem_nil, or_false] at hA
  rcases hA with rfl | rfl <;> assumption

/-- Move the pair on `a` onto `o` through the empty `T`. -/
def pairMove (a o : Pair K) (T : K) : Flow K :=
  .seq (moveWord a.num o.num T) (moveWord a.den o.den T)

theorem pairMove_runs {a o : Pair K} {T : K} (h : [a.num, a.den, o.num, o.den, T].Nodup)
    (w : ℕ) (x y : ℤ) {s : Store K} (hn : s a.num = enc w x) (hd : s a.den = enc w y)
    (hT : s T = []) :
    Runs (pairMove a o T) s
      (s[a.num ↦ []][a.den ↦ []][o.num ↦ enc w x ++ s o.num][o.den ↦ enc w y ++ s o.den])
      (4*w+4) := by
  have h' := h
  nodup_ne h'
  have c1 := moveWord_runs (A := a.num) (B := o.num) (T := T) (by nodup_intro) (enc w x) hn hT
  have c2 := moveWord_runs (A := a.den) (B := o.den) (T := T) (by nodup_intro) (enc w y)
    (s := s[a.num ↦ []][o.num ↦ enc w x ++ s o.num]) (by simp [*]) (by simp [*])
  exact (c1.seq c2).congr (by funext k; chain_at k [a.num, a.den, o.num, o.den])
    (by simp [enc_length]; ring)

theorem pairMove_avoids {a o : Pair K} {T Z : K} (hZ : Z ∉ [a.num, a.den, o.num, o.den, T]) :
    (pairMove a o T).Avoids Z := by
  simp only [List.mem_cons, not_or] at hZ
  obtain ⟨h1, h2, h3, h4, h5, -⟩ := hZ
  exact ⟨moveWord_avoids (Ne.symm h1) (Ne.symm h3) (Ne.symm h5),
    moveWord_avoids (Ne.symm h2) (Ne.symm h4) (Ne.symm h5)⟩

/-- Copy the pair on `a` onto `o` through the empty `T` and `T'`. -/
def pairCopy (a o : Pair K) (T T' : K) : Flow K :=
  .seq (copyWord a.num o.num T T') (copyWord a.den o.den T T')

theorem pairCopy_runs {a o : Pair K} {T T' : K}
    (h : [a.num, a.den, o.num, o.den, T, T'].Nodup) (w : ℕ) (x y : ℤ) {s : Store K}
    (hn : s a.num = enc w x) (hd : s a.den = enc w y) (hT : s T = []) (hT' : s T' = []) :
    Runs (pairCopy a o T T') s
      (s[o.num ↦ enc w x ++ s o.num][o.den ↦ enc w y ++ s o.den]) (6*w+6) := by
  have h' := h
  nodup_ne h'
  have c1 : Runs (copyWord a.num o.num T T') s (s[o.num ↦ enc w x ++ s o.num]) (3*w+3) := by
    refine (copyWord_runs (A := a.num) (B := o.num) (T := T) (T' := T') (by nodup_intro)
      hT hT').congr ?_ (by rw [hn]; simp only [enc_length])
    funext k
    simp only [Function.update_apply]
    split_ifs <;> simp_all
  have e1 : (s[o.num ↦ enc w x ++ s o.num]) a.den = enc w y := by
    simp only [Function.update_of_ne (show a.den ≠ o.num by assumption)]
    exact hd
  have e2 : (s[o.num ↦ enc w x ++ s o.num]) o.den = s o.den := by
    simp only [Function.update_of_ne (show o.den ≠ o.num by assumption)]
  have c2 : Runs (copyWord a.den o.den T T')
      (s[o.num ↦ enc w x ++ s o.num]) (s[o.num ↦ enc w x ++ s o.num][o.den ↦ enc w y ++ s o.den])
      (3*w+3) := by
    refine (copyWord_runs (A := a.den) (B := o.den) (T := T) (T' := T')
      (s := s[o.num ↦ enc w x ++ s o.num]) (by nodup_intro) (by simp [*]) (by simp [*])).congr
      ?_ (by rw [e1, enc_length])
    simp only [e1, e2]
  exact (c1.seq c2).congr (by funext k; chain_at k [a.num, a.den, o.num, o.den]) (by ring)

theorem pairCopy_avoids {a o : Pair K} {T T' Z : K}
    (hZ : Z ∉ [a.num, a.den, o.num, o.den, T, T']) : (pairCopy a o T T').Avoids Z := by
  simp only [List.mem_cons, not_or] at hZ
  obtain ⟨h1, h2, h3, h4, h5, h6, -⟩ := hZ
  exact ⟨copyWord_avoids (Ne.symm h1) (Ne.symm h3) (Ne.symm h5) (Ne.symm h6),
    copyWord_avoids (Ne.symm h2) (Ne.symm h4) (Ne.symm h5) (Ne.symm h6)⟩

/-- The transitions of a pair multiplication at width `w`. -/
def pairMulCost (w : ℕ) : ℕ := 12*w+12+2*mulCost w

/-- Multiply the pairs on `a` and `b`: the numerators and the denominators. The operand
pairs are consumed and the result is pushed on `o`. -/
def pairMul (u : Wiring K) (a b o : Pair K) (T : K) : Flow K :=
  .seq (mulInto u a.num b.num o.num T) (mulInto u a.den b.den o.den T)

theorem pairMul_runs (u : Wiring K) (a b o : Pair K) (T : K)
    (h : (a.num :: a.den :: b.num :: b.den :: o.num :: o.den :: T :: u.list).Nodup)
    (w : ℕ) (x y x' y' : ℤ) {s : Store K} (hn : s a.num = enc w x) (hd : s a.den = enc w y)
    (hn' : s b.num = enc w x') (hd' : s b.den = enc w y') (hu : u.Clear s) (hT : s T = []) :
    Runs (pairMul u a b o T) s
      (s[a.num ↦ []][a.den ↦ []][b.num ↦ []][b.den ↦ []]
        [o.num ↦ enc w (x*x') ++ s o.num][o.den ↦ enc w (y*y') ++ s o.den])
      (pairMulCost w) := by
  have h' := h
  simp only [Wiring.list] at h'
  nodup_ne h'
  have hmem : ∀ x ∈ [a.num, a.den, b.num, b.den, o.num, o.den, T], x ∉ u.list :=
    nodup_tail_mem (by simpa only [List.cons_append, List.nil_append] using h :
      ([a.num, a.den, b.num, b.den, o.num, o.den, T] ++ u.list).Nodup)
  have c1 := mulInto_runs (u := u) (A := a.num) (B := b.num) (C := o.num) (T := T)
    (by simp only [Wiring.list]; nodup_intro) w x x' hn hn' hu hT
  have c2 := mulInto_runs (u := u) (A := a.den) (B := b.den) (C := o.den) (T := T)
    (by simp only [Wiring.list]; nodup_intro) w y y'
    (s := s[a.num ↦ []][b.num ↦ []][o.num ↦ enc w (x*x') ++ s o.num])
    (by simp [*]) (by simp [*])
    (hu.upd (hmem _ (by simp)) |> fun hc => hc.upd (hmem _ (by simp)) |> fun hc => hc.upd (hmem _ (by simp)))
    (by simp [*])
  exact (c1.seq c2).congr (by funext k; chain_at k [a.num, a.den, b.num, b.den, o.num, o.den])
    (by simp [pairMulCost]; ring)

theorem pairMul_avoids (u : Wiring K) (a b o : Pair K) (T Z : K)
    (hZ : Z ∉ a.num :: a.den :: b.num :: b.den :: o.num :: o.den :: T :: u.list) :
    (pairMul u a b o T).Avoids Z := by
  simp only [List.mem_cons, not_or] at hZ
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, hu⟩ := hZ
  have e1 : Z ∉ a.num :: b.num :: o.num :: T :: u.list := by
    simp only [List.mem_cons, not_or]
    exact ⟨h1, h3, h5, h7, hu⟩
  have e2 : Z ∉ a.den :: b.den :: o.den :: T :: u.list := by
    simp only [List.mem_cons, not_or]
    exact ⟨h2, h4, h6, h7, hu⟩
  exact ⟨mulInto_avoids u e1, mulInto_avoids u e2⟩

/-- The transitions of a pair addition at width `w`. -/
def pairAddCost (w : ℕ) : ℕ := 36*w+36+3*mulCost w

/-- Add the pairs on `a` and `b` by the cross product `(x v + z y) / (y v)` for
`(x/y)` and `(z/v)`. The operand pairs are consumed and the result is pushed on `o`.
The word `X` and the stacks `T` and `T'` are empty before and after. -/
def pairAdd (u : Wiring K) (a b o : Pair K) (X T T' : K) : Flow K :=
  .seq (copyWord b.den X T T')
    (.seq (mulByFlow u X a.num T T') (.seq (mulByFlow u a.den b.num T T')
    (.seq (mulByFlow u X a.den T T') (.seq (addInto u b.num a.num o.num T)
    (.seq (moveWord a.den o.den T) (.seq (dropAll X) (dropAll b.den)))))))

theorem pairAdd_runs (u : Wiring K) (a b o : Pair K) (X T T' : K)
    (h : (a.num :: a.den :: b.num :: b.den :: o.num :: o.den :: X :: T :: T' :: u.list).Nodup)
    (w : ℕ) (x y z v : ℤ) {s : Store K} (hn : s a.num = enc w x) (hd : s a.den = enc w y)
    (hn' : s b.num = enc w z) (hd' : s b.den = enc w v) (hu : u.Clear s) (hX : s X = [])
    (hT : s T = []) (hT' : s T' = []) :
    Runs (pairAdd u a b o X T T') s
      (s[a.num ↦ []][a.den ↦ []][b.num ↦ []][b.den ↦ []]
        [o.num ↦ enc w (x*v+z*y) ++ s o.num][o.den ↦ enc w (y*v) ++ s o.den])
      (pairAddCost w) := by
  have h' := h
  simp only [Wiring.list] at h'
  nodup_ne h'
  have hA : (b.num :: a.num :: o.num :: T :: u.list).Nodup := by
    simp only [Wiring.list]; nodup_intro
  have hB : (X :: a.num :: T :: T' :: u.list).Nodup := by simp only [Wiring.list]; nodup_intro
  have hC : (a.den :: b.num :: T :: T' :: u.list).Nodup := by simp only [Wiring.list]; nodup_intro
  have hD : (X :: a.den :: T :: T' :: u.list).Nodup := by simp only [Wiring.list]; nodup_intro
  have hmem : ∀ x ∈ [a.num, a.den, b.num, b.den, o.num, o.den, X, T, T'], x ∉ u.list :=
    nodup_tail_mem (by simpa only [List.cons_append, List.nil_append] using h :
      ([a.num, a.den, b.num, b.den, o.num, o.den, X, T, T'] ++ u.list).Nodup)
  -- save the right denominator
  have c1 : Runs (copyWord b.den X T T') s (s[X ↦ enc w v]) (3*w+3) := by
    refine (copyWord_runs (A := b.den) (B := X) (T := T) (T' := T') (by nodup_intro)
      hT hT').congr ?_ (by rw [hd']; simp only [enc_length])
    funext k
    simp only [Function.update_apply]
    split_ifs <;> simp_all
  let s1 : Store K := s[X ↦ enc w v]
  have hs1 : u.Clear s1 := hu.upd (hmem _ (by simp))
  have hX1 : s1 X = enc w v := Function.update_self X (enc w v) s
  -- left numerator by the right denominator
  have c2 : Runs (mulByFlow u X a.num T T') s1 (s1[a.num ↦ enc w (x*v)]) (7*w+7+mulCost w) :=
    mulByFlow_runs u hB w x v hX1 (by simp [s1, *]) hs1 (by simp [s1, *]) (by simp [s1, *])
  let s2 : Store K := s1[a.num ↦ enc w (x*v)]
  have hs2 : u.Clear s2 := hs1.upd (hmem _ (by simp))
  -- right numerator by the left denominator
  have c3 : Runs (mulByFlow u a.den b.num T T') s2 (s2[b.num ↦ enc w (z*y)]) (7*w+7+mulCost w) :=
    mulByFlow_runs u hC w z y (by simp [s2, s1, *]) (by simp [s2, s1, *]) hs2
      (by simp [s2, s1, *]) (by simp [s2, s1, *])
  let s3 : Store K := s2[b.num ↦ enc w (z*y)]
  have hs3 : u.Clear s3 := hs2.upd (hmem _ (by simp))
  -- left denominator by the saved right denominator
  have c4 : Runs (mulByFlow u X a.den T T') s3 (s3[a.den ↦ enc w (y*v)]) (7*w+7+mulCost w) :=
    mulByFlow_runs u hD w y v (by simp [s3, s2, s1, *]) (by simp [s3, s2, s1, *]) hs3
      (by simp [s3, s2, s1, *]) (by simp [s3, s2, s1, *])
  let s4 : Store K := s3[a.den ↦ enc w (y*v)]
  have hs4 : u.Clear s4 := hs3.upd (hmem _ (by simp))
  -- the cross sum
  have c5 : Runs (addInto u b.num a.num o.num T) s4
      (s4[b.num ↦ []][a.num ↦ []][o.num ↦ enc w (x*v+z*y) ++ s4 o.num]) (8*w+8) := by
    have h5 := addInto_runs u hA w (z*y) (x*v) (by simp [s4, s3, s2, s1, *])
      (by simp [s4, s3, s2, s1, *]) hs4 (by simp [s4, s3, s2, s1, *])
    rw [show z*y + x*v = x*v + z*y by ring] at h5
    exact h5
  let s5 : Store K := s4[b.num ↦ []][a.num ↦ []][o.num ↦ enc w (x*v+z*y) ++ s4 o.num]
  have c6 : Runs (moveWord a.den o.den T) s5
      (s5[a.den ↦ []][o.den ↦ enc w (y*v) ++ s5 o.den]) (2*w+2) :=
    (moveWord_runs (A := a.den) (B := o.den) (T := T) (by nodup_intro) (enc w (y*v))
      (by simp [s5, s4, *]) (by simp [s5, s4, s3, s2, s1, *])).congr rfl (by rw [enc_length])
  let s6 : Store K := s5[a.den ↦ []][o.den ↦ enc w (y*v) ++ s5 o.den]
  have c7 : Runs (dropAll X) s6 (s6[X ↦ []]) (w+1) :=
    (dropAll_eq (A := X) (enc w v) (s := s6) (by simp [s6, s5, s4, s3, s2, s1, *])).congr rfl
      (by simp only [enc_length])
  let s7 : Store K := s6[X ↦ []]
  have c8 : Runs (dropAll b.den) s7 (s7[b.den ↦ []]) (w+1) :=
    (dropAll_eq (A := b.den) (enc w v) (s := s7) (by simp [s7, s6, s5, s4, s3, s2, s1, *])).congr
      rfl (by simp only [enc_length])
  refine (c1.seq (c2.seq (c3.seq (c4.seq (c5.seq (c6.seq (c7.seq c8))))))).congr ?_
    (by simp [pairAddCost]; ring)
  funext k
  simp only [s7, s6, s5, s4, s3, s2, s1]
  chain_at k [a.num, a.den, b.num, b.den, o.num, o.den, X]

theorem pairAdd_avoids (u : Wiring K) (a b o : Pair K) (X T T' Z : K)
    (hZ : Z ∉ a.num :: a.den :: b.num :: b.den :: o.num :: o.den :: X :: T :: T' :: u.list) :
    (pairAdd u a b o X T T').Avoids Z := by
  simp only [List.mem_cons, not_or] at hZ
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, hu⟩ := hZ
  have e1 : Z ∉ X :: a.num :: T :: T' :: u.list := by
    simp only [List.mem_cons, not_or]; exact ⟨h7, h1, h8, h9, hu⟩
  have e2 : Z ∉ a.den :: b.num :: T :: T' :: u.list := by
    simp only [List.mem_cons, not_or]; exact ⟨h2, h3, h8, h9, hu⟩
  have e3 : Z ∉ X :: a.den :: T :: T' :: u.list := by
    simp only [List.mem_cons, not_or]; exact ⟨h7, h2, h8, h9, hu⟩
  have e4 : Z ∉ b.num :: a.num :: o.num :: T :: u.list := by
    simp only [List.mem_cons, not_or]; exact ⟨h3, h1, h5, h8, hu⟩
  exact ⟨copyWord_avoids (Ne.symm h4) (Ne.symm h7) (Ne.symm h8) (Ne.symm h9),
    mulByFlow_avoids u e1, mulByFlow_avoids u e2, mulByFlow_avoids u e3, addInto_avoids u e4,
    moveWord_avoids (Ne.symm h2) (Ne.symm h6) (Ne.symm h8),
    ⟨by simp [dropAll, dropAllCode, Flow.Avoids, Code.avoids, Ne.symm h7],
      by simp [dropAll, dropAllCode, Flow.Avoids, Code.avoids, Ne.symm h4]⟩⟩

/-- The transitions of a pair negation at width `w`. -/
def pairNegCost (w : ℕ) : ℕ := 8*w+8

/-- Negate the pair on `a`: its numerator is negated and its denominator moved. The
pair is consumed and the result is pushed on `o`. -/
def pairNeg (u : Wiring K) (a o : Pair K) (T : K) : Flow K :=
  .seq (negInto u a.num o.num T) (moveWord a.den o.den T)

theorem pairNeg_runs (u : Wiring K) (a o : Pair K) (T : K)
    (h : (a.num :: a.den :: o.num :: o.den :: T :: u.list).Nodup) (w : ℕ) (x y : ℤ)
    {s : Store K} (hn : s a.num = enc w x) (hd : s a.den = enc w y) (hu : u.Clear s)
    (hT : s T = []) :
    Runs (pairNeg u a o T) s
      (s[a.num ↦ []][a.den ↦ []][o.num ↦ enc w (-x) ++ s o.num]
        [o.den ↦ enc w y ++ s o.den]) (pairNegCost w) := by
  have h' := h
  simp only [Wiring.list] at h'
  nodup_ne h'
  have c1 := negInto_runs (u := u) (A := a.num) (C := o.num) (T := T)
    (by simp only [Wiring.list]; nodup_intro) w x hn hu hT
  have c2 := (moveWord_runs (A := a.den) (B := o.den) (T := T) (by nodup_intro) (enc w y)
    (s := s[a.num ↦ []][o.num ↦ enc w (-x) ++ s o.num]) (by simp [*]) (by simp [*])).congr rfl
    (by rw [enc_length])
  exact (c1.seq c2).congr (by funext k; chain_at k [a.num, a.den, o.num, o.den])
    (by simp [pairNegCost]; ring)

theorem pairNeg_avoids (u : Wiring K) (a o : Pair K) (T Z : K)
    (hZ : Z ∉ a.num :: a.den :: o.num :: o.den :: T :: u.list) : (pairNeg u a o T).Avoids Z := by
  simp only [List.mem_cons, not_or] at hZ
  obtain ⟨h1, h2, h3, h4, h5, hu⟩ := hZ
  have e1 : Z ∉ a.num :: o.num :: T :: u.list := by
    simp only [List.mem_cons, not_or]; exact ⟨h1, h3, h5, hu⟩
  exact ⟨negInto_avoids u e1, moveWord_avoids (Ne.symm h2) (Ne.symm h4) (Ne.symm h5)⟩

/-- The transitions of scaling a pair by a word at width `w`. -/
def pairScaleCost (w : ℕ) : ℕ := 11*w+11+mulCost w

/-- Scale the pair on `a` by the word on `X`, which is restored: the numerator is
multiplied by the word and the denominator moved. The pair is consumed and the result
is pushed on `o`. -/
def pairScale (u : Wiring K) (X : K) (a o : Pair K) (T T' : K) : Flow K :=
  .seq (mulByFlow u X a.num T T') (.seq (moveWord a.num o.num T) (moveWord a.den o.den T))

theorem pairScale_runs (u : Wiring K) (X : K) (a o : Pair K) (T T' : K)
    (h : (X :: a.num :: a.den :: o.num :: o.den :: T :: T' :: u.list).Nodup) (w : ℕ)
    (k x y : ℤ) {s : Store K} (hk : s X = enc w k) (hn : s a.num = enc w x)
    (hd : s a.den = enc w y) (hu : u.Clear s) (hT : s T = []) (hT' : s T' = []) :
    Runs (pairScale u X a o T T') s
      (s[a.num ↦ []][a.den ↦ []][o.num ↦ enc w (x*k) ++ s o.num]
        [o.den ↦ enc w y ++ s o.den]) (pairScaleCost w) := by
  have h' := h
  simp only [Wiring.list] at h'
  nodup_ne h'
  have hA : (X :: a.num :: T :: T' :: u.list).Nodup := by simp only [Wiring.list]; nodup_intro
  have c1 : Runs (mulByFlow u X a.num T T') s (s[a.num ↦ enc w (x*k)]) (7*w+7+mulCost w) :=
    mulByFlow_runs u hA w x k hk hn hu hT hT'
  have c2 : Runs (moveWord a.num o.num T) (s[a.num ↦ enc w (x*k)])
      (s[a.num ↦ enc w (x*k)][a.num ↦ []][o.num ↦ enc w (x*k) ++ s o.num]) (2*w+2) :=
    (moveWord_runs (A := a.num) (B := o.num) (T := T) (by nodup_intro) (enc w (x*k))
      (by simp [*]) (by simp [*])).congr (by simp [Function.update_of_ne (show o.num ≠ a.num by
        assumption)]) (by rw [enc_length])
  have c3 : Runs (moveWord a.den o.den T)
      (s[a.num ↦ enc w (x*k)][a.num ↦ []][o.num ↦ enc w (x*k) ++ s o.num])
      (s[a.num ↦ enc w (x*k)][a.num ↦ []][o.num ↦ enc w (x*k) ++ s o.num][a.den ↦ []]
        [o.den ↦ enc w y ++ s o.den]) (2*w+2) :=
    (moveWord_runs (A := a.den) (B := o.den) (T := T) (by nodup_intro) (enc w y)
      (s := s[a.num ↦ enc w (x*k)][a.num ↦ []][o.num ↦ enc w (x*k) ++ s o.num])
      (by simp [*]) (by simp [*])).congr (by simp [Function.update_of_ne (show o.den ≠ o.num by
        assumption), Function.update_of_ne (show o.den ≠ a.num by assumption)]) (by rw [enc_length])
  have e3 : s[a.num ↦ enc w (x*k)][a.num ↦ []][o.num ↦ enc w (x*k) ++ s o.num][a.den ↦ []]
        [o.den ↦ enc w y ++ s o.den] =
      s[a.num ↦ []][a.den ↦ []][o.num ↦ enc w (x*k) ++ s o.num][o.den ↦ enc w y ++ s o.den] := by
    funext k'
    chain_at k' [a.num, a.den, o.num, o.den]
  rw [e3] at c3
  exact (c1.seq (c2.seq c3)).congr
    (by funext k'; chain_at k' [a.num, a.den, o.num, o.den, X])
    (by simp [pairScaleCost]; ring)

theorem pairScale_avoids (u : Wiring K) (X : K) (a o : Pair K) (T T' Z : K)
    (hZ : Z ∉ X :: a.num :: a.den :: o.num :: o.den :: T :: T' :: u.list) :
    (pairScale u X a o T T').Avoids Z := by
  simp only [List.mem_cons, not_or] at hZ
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, hu⟩ := hZ
  have e1 : Z ∉ X :: a.num :: T :: T' :: u.list := by
    simp only [List.mem_cons, not_or]; exact ⟨h1, h2, h6, h7, hu⟩
  exact ⟨mulByFlow_avoids u e1, moveWord_avoids (Ne.symm h2) (Ne.symm h4) (Ne.symm h6),
    moveWord_avoids (Ne.symm h3) (Ne.symm h5) (Ne.symm h6)⟩

end HasseCounting.Stack.Arith
