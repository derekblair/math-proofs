import MathProofs.HasseTreedepth.SelectionGadget
import Mathlib.Tactic.Ring

/-!
# Multicolored Clique to Number List Coloring (Fellows et al.)

This is the reduction of Fellows, Fomin, Lokshtanov, Rosamond, Saurabh, Szeider and Thomassen
(*Inform. Comput.* 209 (2011), §2.2, Theorem 3). Let `G` be a graph on a finite linearly ordered
type `W` with a coloring `col : W → Fin k`.

* **Groups and gadgets.** There is a group for every ordered pair `(a, b)` of distinct colors,
  and a gadget in group `(a, b)` for every dart `(x, y)` of `G` with `col x = a` and `col y = b`.
  Every edge between two classes gives two gadgets, one in each direction. The gadgets are trees of
  height two, built by `Selection.graph` with `z = Z1 = n^6` non-distinguished children, as in
  the paper.
* **Colors** (`Color k`). The helper colors `σ[a, b]` and `σ'[a, b]` of the groups, and channel
  colors in pairs: `ε[a, b], ε'[a, b]` for `a < b` and `τ_a[b, c], τ'_a[b, c]` for `b < c` with
  `a ∉ {b, c}`. The type `Color k` has all index combinations; colors that no list contains get
  target `0`.
* **Channels.** The grandchildren of the dart `(x, y)` of group `(a, b)` serve one channel for
  each color `c ≠ a`. For `c = b` it is the edge channel `ε[a, b]` (for `a < b`) or `ε[b, a]`
  (for `b < a`), and the dart sends the number `edgeCode x y` of its edge. For `c ∉ {a, b}` it is
  the vertex channel `τ_a[b, c]` or `τ_a[c, b]`, and the dart sends the number `idx x` of its
  `a`-end. The two groups of a channel are its sides: `(a, b)` and `(b, a)` for an edge channel,
  `(a, b)` and `(a, c)` for a vertex channel. Side A (the group with the smaller second index)
  sends `up` vertices of the unprimed color and `Z0 - up` of the primed one, side B the reverse.
  With targets `Z0` for both colors, the channel is satisfied iff both sides send the same number.

Numbers. Fellows et al. take `v[up] ∈ [n^2+1, n^2+n]`, `e[up] ∈ [2n^2+1, 2n^2+m]` and
`Z0 = n^3`; for `n = 2` an edge number exceeds `Z0`. Any injective numbering below `Z0` works, and
we take `idx x < n` (the rank of `x` in a linear order of `W`, so that the construction involves no
choice), `edgeCode x y < n^2` and `Z0 = n^2`. Their gadgets of group `(a, b)` also serve
`c = a`: forward gadgets list `τ_a[r, b]` for all `r < b`, backward gadgets `τ_a[b, r]` for all
`r > b`, so `τ_a[a, b]` or `τ_a[b, a]` appears, which is not a color, and they count `k Z0`
grandchildren. With the channel to the gadget's own class left out there are `(k - 1) Z0`, and
the target of `σ'` is `(M - 1) + (Z1 + 1) + (k - 1)(M - 1) Z0` instead of their
`(M - 1) + (Z1 + 1) + k(M - 1) Z0`.

Group sizes. Fellows et al. assume that all classes, and all edge sets between two classes, have
the same sizes `N` and `M`, which they obtain from `k!` copies of `G`. Here the targets of the
group `(a, b)` use its own number of darts `dartCount a b` in place of `M`, so no copies are
needed.

`multiClique_iff_numberList`: for `k ≠ 1`, `G` has a multicolored clique iff the instance has a
number list coloring. (For `k = 1` the instance is empty while a clique needs a vertex.)
-/

universe u

namespace HasseTreedepth

namespace Fellows

open Finset

/-- The colors of the Number List Coloring instance, for `k` classes. -/
inductive Color (k : ℕ) where
  /-- `sig a b false` is `σ[a, b]` and `sig a b true` is `σ'[a, b]`. -/
  | sig : Fin k → Fin k → Bool → Color k
  /-- `eps a b false` is `ε[a, b]` and `eps a b true` is `ε'[a, b]`. -/
  | eps : Fin k → Fin k → Bool → Color k
  /-- `tau a b c false` is `τ_a[b, c]` and `tau a b c true` is `τ'_a[b, c]`. -/
  | tau : Fin k → Fin k → Fin k → Bool → Color k
  deriving DecidableEq

/-- `Color k` as a sum of finite products. -/
def Color.equiv (k : ℕ) :
    Color k ≃ (Fin k × Fin k × Bool) ⊕ (Fin k × Fin k × Bool) ⊕ (Fin k × Fin k × Fin k × Bool) where
  toFun
    | .sig a b p => .inl (a, b, p)
    | .eps a b p => .inr (.inl (a, b, p))
    | .tau a b c p => .inr (.inr (a, b, c, p))
  invFun
    | .inl (a, b, p) => .sig a b p
    | .inr (.inl (a, b, p)) => .eps a b p
    | .inr (.inr (a, b, c, p)) => .tau a b c p
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with ⟨a, b, p⟩ | ⟨a, b, p⟩ | ⟨a, b, c, p⟩ <;> rfl

instance (k : ℕ) : Fintype (Color k) := Fintype.ofEquiv _ (Color.equiv k).symm

/-- There are `2 k^3 + 4 k^2` colors. -/
theorem Color.card (k : ℕ) : Fintype.card (Color k) = 2 * k ^ 3 + 4 * k ^ 2 := by
  rw [Fintype.card_congr (Color.equiv k)]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  ring

/-- The groups: ordered pairs of distinct classes. -/
abbrev GadgetGroup (k : ℕ) := {g : Fin k × Fin k // g.1 ≠ g.2}

/-- The channel color of group `(a, b)` towards the class `c`. -/
def chanColor {k : ℕ} (a b c : Fin k) (p : Bool) : Color k :=
  if c = b then (if a < b then .eps a b p else .eps b a p)
  else (if b < c then .tau a b c p else .tau a c b p)

/-- Group `(a, b)` is side A of its channel towards `c`. -/
def sideA {k : ℕ} (a b c : Fin k) : Bool :=
  if c = b then decide (a < b) else decide (b < c)

section Instance

variable {W : Type u} [Fintype W] [LinearOrder W] (G : SimpleGraph W) {k : ℕ} (col : W → Fin k)

/-- The gadgets: darts of `G` between distinct classes. -/
abbrev Dart := {d : W × W // G.Adj d.1 d.2 ∧ col d.1 ≠ col d.2}

/-- The group of a dart. -/
def grp (d : Dart G col) : GadgetGroup k := ⟨(col d.1.1, col d.1.2), d.2.2⟩

variable (W) in
/-- The channel size `Z0 = n^2`. -/
def Z0 : ℕ := Fintype.card W * Fintype.card W

variable (W) in
/-- The number `Z1 = n^6` of non-distinguished children of a root, as in the paper. -/
def Z1 : ℕ := Fintype.card W ^ 6

/-- The number of a vertex, below `n`: its rank in the order of `W`. -/
def idx (x : W) : ℕ := (univ.filter fun y => y < x).card

/-- The number of the edge `{x, y}`, below `n^2`. -/
def edgeCode (x y : W) : ℕ :=
  min (idx x) (idx y) * Fintype.card W + max (idx x) (idx y)

/-- The number a dart sends on its channel towards `c`. -/
def ident (d : Dart G col) (c : Fin k) : ℕ :=
  if c = col d.1.2 then edgeCode d.1.1 d.1.2 else idx d.1.1

/-- The number of grandchildren of the dart `d` for the channel `c` and the primed flag `p`. -/
def cnt (d : Dart G col) (c : Fin k) (p : Bool) : ℕ :=
  if c = col d.1.1 then 0
  else if sideA (col d.1.1) (col d.1.2) c = p then Z0 W - ident G col d c else ident G col d c

/-- The grandchildren. -/
abbrev Grand := Σ d : Dart G col, Σ c : Fin k, Σ p : Bool, Fin (cnt G col d c p)

/-- The gadget of a grandchild. -/
def own (u : Grand G col) : Dart G col := u.1

/-- The channel color of a grandchild. -/
def chan (u : Grand G col) : Color k := chanColor (col u.1.1.1) (col u.1.1.2) u.2.1 u.2.2.1

/-- The helper color `σ` of a group. -/
def sigma (g : GadgetGroup k) : Color k := .sig g.1.1 g.1.2 false

/-- The helper color `σ'` of a group. -/
def sigma' (g : GadgetGroup k) : Color k := .sig g.1.1 g.1.2 true

/-- The vertices of the Number List Coloring instance. -/
abbrev NVert := Selection.Vert (Dart G col) (Grand G col) (Z1 W)

instance instDecidableEqGrand : DecidableEq (Grand G col) :=
  inferInstanceAs (DecidableEq (Σ d : Dart G col, Σ c : Fin k, Σ p : Bool, Fin (cnt G col d c p)))

instance instDecidableEqNVert : DecidableEq (NVert G col) :=
  Selection.instDecidableEqVert _

/-- The forest of the Number List Coloring instance. -/
def forest : SimpleGraph (NVert G col) := Selection.graph (own G col) (Z1 W)

/-- The lists of the Number List Coloring instance. -/
def lists : NVert G col → Finset (Color k) :=
  Selection.lists (grp G col) (own G col) (chan G col) sigma sigma' (Z1 W)

variable [DecidableRel G.Adj]

/-- The number of darts from class `a` to class `b`. -/
def dartCount (a b : Fin k) : ℕ := (univ.filter fun d : Dart G col => col d.1.1 = a ∧ col d.1.2 = b).card

/-- The numerical targets. -/
def target : Color k → ℕ
  | .sig a b false => if a ≠ b then (dartCount G col a b - 1) * (Z1 W + 1) + 1 else 0
  | .sig a b true => if a ≠ b then
      (dartCount G col a b - 1) + (Z1 W + 1) + (dartCount G col a b - 1) * ((k - 1) * Z0 W)
    else 0
  | .eps a b _ => if a < b then Z0 W else 0
  | .tau a b c _ => if b < c ∧ a ≠ b ∧ a ≠ c then Z0 W else 0

end Instance

section Numbers

variable {W : Type u} [Fintype W] [LinearOrder W]

theorem idx_lt (x : W) : idx x < Fintype.card W := by
  unfold idx
  rw [← card_univ]
  exact card_lt_card (filter_ssubset.2 ⟨x, mem_univ x, lt_irrefl x⟩)

theorem idx_lt_idx {x y : W} (h : x < y) : idx x < idx y := by
  unfold idx
  have hsub : (univ.filter fun z => z < x) ⊆ univ.filter fun z => z < y := fun z hz => by
    simp only [mem_filter, mem_univ, true_and] at hz ⊢
    exact hz.trans h
  refine card_lt_card ((ssubset_iff_of_subset hsub).2 ⟨x, ?_, ?_⟩)
  · simp [h]
  · simp

theorem idx_injective : Function.Injective (idx : W → ℕ) := fun x y h => by
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · exact absurd h (idx_lt_idx hxy).ne
  · rfl
  · exact absurd h (idx_lt_idx hyx).ne'

theorem edgeCode_comm (x y : W) : edgeCode x y = edgeCode y x := by
  unfold edgeCode
  rw [min_comm, max_comm]

theorem edgeCode_lt (x y : W) : edgeCode x y < Z0 W := by
  have hx := idx_lt x
  have hy := idx_lt y
  have h1 : min (idx x) (idx y) ≤ Fintype.card W - 1 := by omega
  have h3 : min (idx x) (idx y) * Fintype.card W ≤ (Fintype.card W - 1) * Fintype.card W :=
    Nat.mul_le_mul_right _ h1
  have h4 : (Fintype.card W - 1) * Fintype.card W + Fintype.card W =
      Fintype.card W * Fintype.card W := by
    rw [Nat.sub_one_mul]
    have := Nat.le_mul_self (Fintype.card W)
    omega
  unfold edgeCode Z0
  omega

theorem idx_lt_Z0 (x : W) : idx x < Z0 W := by
  have hx := idx_lt x
  unfold Z0
  nlinarith

/-- Division with remainder: `a n + b` determines `a` and `b < n`. -/
theorem eq_of_mul_add {a b a' b' n : ℕ} (hb : b < n) (hb' : b' < n)
    (h : a * n + b = a' * n + b') : a = a' ∧ b = b' := by
  rcases lt_trichotomy a a' with hlt | rfl | hgt
  · have : (a + 1) * n ≤ a' * n := Nat.mul_le_mul_right n hlt
    nlinarith
  · exact ⟨rfl, by omega⟩
  · have : (a' + 1) * n ≤ a * n := Nat.mul_le_mul_right n hgt
    nlinarith

/-- An edge number determines the edge. -/
theorem edgeCode_eq {x y x' y' : W} (h : edgeCode x y = edgeCode x' y') :
    (x = x' ∧ y = y') ∨ (x = y' ∧ y = x') := by
  have hm : ∀ a b : W, max (idx a) (idx b) < Fintype.card W := fun a b =>
    max_lt (idx_lt a) (idx_lt b)
  obtain ⟨h1, h2⟩ := eq_of_mul_add (hm x y) (hm x' y') h
  have key : (idx x = idx x' ∧ idx y = idx y') ∨ (idx x = idx y' ∧ idx y = idx x') := by
    omega
  rcases key with ⟨h3, h4⟩ | ⟨h3, h4⟩
  · exact Or.inl ⟨idx_injective h3, idx_injective h4⟩
  · exact Or.inr ⟨idx_injective h3, idx_injective h4⟩

end Numbers

section Counts

variable {W : Type u} [Fintype W] [LinearOrder W] (G : SimpleGraph W) {k : ℕ} (col : W → Fin k)

theorem ident_le (d : Dart G col) (c : Fin k) : ident G col d c ≤ Z0 W := by
  unfold ident
  split_ifs
  · exact (edgeCode_lt _ _).le
  · exact (idx_lt_Z0 _).le

/-- The two primed flags of a channel carry `Z0` grandchildren together. -/
theorem sum_cnt (d : Dart G col) (c : Fin k) :
    ∑ p : Bool, cnt G col d c p = if c = col d.1.1 then 0 else Z0 W := by
  have := ident_le G col d c
  rw [Fintype.sum_bool]
  unfold cnt
  by_cases hc : c = col d.1.1
  · simp [hc]
  · cases hs : sideA (col d.1.1) (col d.1.2) c <;> simp [hc] <;> omega

/-- Counting grandchildren by gadget, channel and primed flag. -/
theorem card_grand_filter (P : Grand G col → Prop) [DecidablePred P]
    (Q : Dart G col → Fin k → Bool → Prop) [∀ d c p, Decidable (Q d c p)]
    (hPQ : ∀ u, P u ↔ Q u.1 u.2.1 u.2.2.1) [DecidableRel G.Adj] :
    (univ.filter P).card = ∑ d, ∑ c, ∑ p, if Q d c p then cnt G col d c p else 0 := by
  rw [card_filter]
  simp only [Fintype.sum_sigma]
  refine sum_congr rfl fun d _ => sum_congr rfl fun c _ => sum_congr rfl fun p _ => ?_
  by_cases h : Q d c p
  · simp [hPQ, h]
  · simp [hPQ, h]

/-- Every gadget has `(k - 1) Z0` grandchildren. -/
theorem card_own [DecidableRel G.Adj] (d : Dart G col) :
    (univ.filter fun u : Grand G col => own G col u = d).card = (k - 1) * Z0 W := by
  rw [card_grand_filter G col (fun u => own G col u = d) (fun d' _ _ => d' = d) fun u => Iff.rfl]
  rw [sum_eq_single d (fun d' _ hd' => by simp [hd']) (fun h => absurd (mem_univ d) h)]
  simp only [↓reduceIte]
  rw [sum_congr rfl fun c _ => sum_cnt G col d c, sum_ite, sum_const_zero, zero_add, sum_const,
    smul_eq_mul, filter_ne', card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]

end Counts

section Channels

/-- The channel colors `ε` come from the group pair of the edge channel. -/
theorem eq_of_chanColor_eq_eps {k : ℕ} {a b a' b' c : Fin k} {p p' : Bool} (hab' : a' ≠ b')
    (h : chanColor a' b' c p' = .eps a b p) :
    c = b' ∧ p' = p ∧ ((a' = a ∧ b' = b) ∨ (a' = b ∧ b' = a)) ∧ a < b := by
  by_cases h1 : c = b'
  · by_cases h2 : a' < b'
    · simp only [chanColor, h1, h2, ↓reduceIte, Color.eps.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨h1, rfl, Or.inl ⟨rfl, rfl⟩, h2⟩
    · simp only [chanColor, h1, h2, ↓reduceIte, Color.eps.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨h1, rfl, Or.inr ⟨rfl, rfl⟩, lt_of_le_of_ne (not_lt.1 h2) (Ne.symm hab')⟩
  · by_cases h2 : b' < c <;> simp [chanColor, h1, h2] at h

/-- The channel colors `τ` come from the two groups of the vertex channel. -/
theorem eq_of_chanColor_eq_tau {k : ℕ} {a b c a' b' c' : Fin k} {p p' : Bool}
    (h : chanColor a' b' c' p' = .tau a b c p) :
    c' ≠ b' ∧ p' = p ∧ a' = a ∧ ((b' = b ∧ c' = c) ∨ (b' = c ∧ c' = b)) ∧ b < c := by
  by_cases h1 : c' = b'
  · by_cases h2 : a' < b' <;> simp [chanColor, h1, h2] at h
  · by_cases h2 : b' < c'
    · simp only [chanColor, h1, h2, ↓reduceIte, Color.tau.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h
      exact ⟨h1, rfl, rfl, Or.inl ⟨rfl, rfl⟩, h2⟩
    · simp only [chanColor, h1, h2, ↓reduceIte, Color.tau.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h
      exact ⟨h1, rfl, rfl, Or.inr ⟨rfl, rfl⟩, lt_of_le_of_ne (not_lt.1 h2) h1⟩

theorem chanColor_sig_ne {k : ℕ} (a b c a' b' : Fin k) (p p' : Bool) :
    chanColor a b c p ≠ .sig a' b' p' := by
  unfold chanColor
  split_ifs <;> simp

/-- A double sum with a single matching index pair. -/
theorem sum_sum_ite_single {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    [DecidableEq β] (P : α → β → Prop) [∀ a b, Decidable (P a b)] (F : α → β → ℕ) (a0 : α)
    (b0 : β) (h : ∀ a b, P a b → a = a0 ∧ b = b0) (h0 : P a0 b0) :
    ∑ a, ∑ b, (if P a b then F a b else 0) = F a0 b0 := by
  rw [sum_eq_single a0, sum_eq_single b0]
  · simp [h0]
  · intro b _ hb
    rw [ite_eq_right_iff]
    exact fun hP => absurd (h _ _ hP).2 hb
  · simp
  · intro a _ ha
    refine sum_eq_zero fun b _ => ?_
    rw [ite_eq_right_iff]
    exact fun hP => absurd (h _ _ hP).1 ha
  · simp

variable {W : Type u} [Fintype W] [LinearOrder W] (G : SimpleGraph W) [DecidableRel G.Adj]
  {k : ℕ} (col : W → Fin k)

omit [Fintype W] [LinearOrder W] [DecidableRel G.Adj] in
theorem col_sel {sel : GadgetGroup k → Dart G col} (hsel : ∀ g, grp G col (sel g) = g) (g : GadgetGroup k) :
    col (sel g).1.1 = g.1.1 ∧ col (sel g).1.2 = g.1.2 := by
  have := congrArg Subtype.val (hsel g)
  simp only [grp] at this
  exact Prod.ext_iff.1 this

/-- **Selected grandchildren of a color**, by group, channel and primed flag. -/
theorem card_selected (sel : GadgetGroup k → Dart G col) (hsel : ∀ g, grp G col (sel g) = g)
    (κ : Color k) :
    (univ.filter fun u : Grand G col =>
        sel (grp G col (own G col u)) = own G col u ∧ chan G col u = κ).card =
      ∑ g : GadgetGroup k, ∑ c, ∑ p,
        if chanColor g.1.1 g.1.2 c p = κ then cnt G col (sel g) c p else 0 := by
  rw [card_grand_filter G col
    (fun u => sel (grp G col (own G col u)) = own G col u ∧ chan G col u = κ)
    (fun d c p => sel (grp G col d) = d ∧ chanColor (col d.1.1) (col d.1.2) c p = κ)
    fun u => Iff.rfl]
  have step : ∀ d : Dart G col, (∑ c, ∑ p, if sel (grp G col d) = d ∧
      chanColor (col d.1.1) (col d.1.2) c p = κ then cnt G col d c p else 0) =
      if sel (grp G col d) = d then ∑ c, ∑ p,
        (if chanColor (col d.1.1) (col d.1.2) c p = κ then cnt G col d c p else 0) else 0 := by
    intro d
    by_cases h : sel (grp G col d) = d
    · simp only [h, true_and, ↓reduceIte]
    · simp only [h, false_and, ↓reduceIte, sum_const_zero]
  rw [sum_congr rfl fun d _ => step d, ← sum_filter]
  have himg : (univ.filter fun d : Dart G col => sel (grp G col d) = d) = univ.image sel := by
    ext d
    simp only [mem_filter, mem_univ, true_and, mem_image]
    constructor
    · intro h
      exact ⟨_, h⟩
    · rintro ⟨g, rfl⟩
      rw [hsel]
  rw [himg, sum_image fun g _ g' _ h => by rw [← hsel g, h, hsel]]
  refine sum_congr rfl fun g _ => ?_
  obtain ⟨h1, h2⟩ := col_sel G col hsel g
  rw [h1, h2]

omit [DecidableRel G.Adj] in
theorem cnt_of_ne (d : Dart G col) {c : Fin k} (p : Bool) (hc : c ≠ col d.1.1) :
    cnt G col d c p = if sideA (col d.1.1) (col d.1.2) c = p then Z0 W - ident G col d c
      else ident G col d c := by
  simp [cnt, hc]

/-- **The edge channel `ε[a, b]`** carries the numbers of the selected edges of the groups
`(a, b)` and `(b, a)`. -/
theorem card_eps (sel : GadgetGroup k → Dart G col) (hsel : ∀ g, grp G col (sel g) = g) {a b : Fin k}
    (hab : a < b) (p : Bool) :
    (univ.filter fun u : Grand G col =>
        sel (grp G col (own G col u)) = own G col u ∧ chan G col u = .eps a b p).card =
      cnt G col (sel ⟨(a, b), hab.ne⟩) b p + cnt G col (sel ⟨(b, a), hab.ne'⟩) a p := by
  rw [card_selected G col sel hsel]
  have hne : (⟨(a, b), hab.ne⟩ : GadgetGroup k) ≠ ⟨(b, a), hab.ne'⟩ := by
    simp [Subtype.ext_iff, Prod.ext_iff, hab.ne]
  rw [sum_eq_add_of_mem _ _ (mem_univ _) (mem_univ _) hne ?_]
  · congr 1
    · refine sum_sum_ite_single _ _ b p (fun c p' h => ?_) (by simp [chanColor, hab])
      obtain ⟨h1, h2, -⟩ := eq_of_chanColor_eq_eps hab.ne h
      exact ⟨h1, h2⟩
    · refine sum_sum_ite_single _ _ a p (fun c p' h => ?_) (by simp [chanColor, not_lt.2 hab.le])
      obtain ⟨h1, h2, -⟩ := eq_of_chanColor_eq_eps hab.ne' h
      exact ⟨h1, h2⟩
  · rintro g - ⟨hg1, hg2⟩
    refine sum_eq_zero fun c _ => sum_eq_zero fun p' _ => ?_
    rw [ite_eq_right_iff]
    intro h
    obtain ⟨-, -, hg, -⟩ := eq_of_chanColor_eq_eps g.2 h
    rcases hg with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact absurd (Subtype.ext (Prod.ext h1 h2)) hg1
    · exact absurd (Subtype.ext (Prod.ext h1 h2)) hg2

/-- **The vertex channel `τ_a[b, c]`** carries the numbers of the `a`-ends of the selected edges
of the groups `(a, b)` and `(a, c)`. -/
theorem card_tau (sel : GadgetGroup k → Dart G col) (hsel : ∀ g, grp G col (sel g) = g)
    {a b c : Fin k} (hbc : b < c) (hab : a ≠ b) (hac : a ≠ c) (p : Bool) :
    (univ.filter fun u : Grand G col =>
        sel (grp G col (own G col u)) = own G col u ∧ chan G col u = .tau a b c p).card =
      cnt G col (sel ⟨(a, b), hab⟩) c p + cnt G col (sel ⟨(a, c), hac⟩) b p := by
  rw [card_selected G col sel hsel]
  have hne : (⟨(a, b), hab⟩ : GadgetGroup k) ≠ ⟨(a, c), hac⟩ := by
    simp [Subtype.ext_iff, Prod.ext_iff, hbc.ne]
  rw [sum_eq_add_of_mem _ _ (mem_univ _) (mem_univ _) hne ?_]
  · congr 1
    · refine sum_sum_ite_single _ _ c p (fun c' p' h => ?_) (by simp [chanColor, hbc, hbc.ne'])
      obtain ⟨h1, h2, -, h4, -⟩ := eq_of_chanColor_eq_tau h
      rcases h4 with ⟨-, h5⟩ | ⟨h5, -⟩
      · exact ⟨h5, h2⟩
      · exact absurd h5 hbc.ne
    · refine sum_sum_ite_single _ _ b p (fun c' p' h => ?_)
        (by simp [chanColor, hbc.ne, not_lt.2 hbc.le])
      obtain ⟨h1, h2, -, h4, -⟩ := eq_of_chanColor_eq_tau h
      rcases h4 with ⟨h5, -⟩ | ⟨-, h5⟩
      · exact absurd h5 hbc.ne'
      · exact ⟨h5, h2⟩
  · rintro g - ⟨hg1, hg2⟩
    refine sum_eq_zero fun c' _ => sum_eq_zero fun p' _ => ?_
    rw [ite_eq_right_iff]
    intro h
    obtain ⟨-, -, h3, h4, -⟩ := eq_of_chanColor_eq_tau h
    rcases h4 with ⟨h5, -⟩ | ⟨h5, -⟩
    · exact absurd (Subtype.ext (Prod.ext h3 h5)) hg1
    · exact absurd (Subtype.ext (Prod.ext h3 h5)) hg2

/-- A color that is not a channel color of a selected grandchild with a nonzero count. -/
theorem card_zero (sel : GadgetGroup k → Dart G col) (hsel : ∀ g, grp G col (sel g) = g) (κ : Color k)
    (h : ∀ g : GadgetGroup k, ∀ c p, chanColor g.1.1 g.1.2 c p = κ → c = g.1.1) :
    (univ.filter fun u : Grand G col =>
        sel (grp G col (own G col u)) = own G col u ∧ chan G col u = κ).card = 0 := by
  rw [card_selected G col sel hsel]
  refine sum_eq_zero fun g _ => sum_eq_zero fun c _ => sum_eq_zero fun p _ => ?_
  rw [ite_eq_right_iff]
  intro hc
  have := h g c p hc
  simp [cnt, this, (col_sel G col hsel g).1]

end Channels

section Clique

variable {W : Type u} [Fintype W] [LinearOrder W] (G : SimpleGraph W) [DecidableRel G.Adj]
  {k : ℕ} (col : W → Fin k)

/-- A selection is **consistent** when the two gadgets selected for an edge channel carry the
same edge and the gadgets selected in the groups `(a, ·)` carry the same `a`-end. -/
def Consistent (sel : GadgetGroup k → Dart G col) : Prop :=
  (∀ a b (h : a < b), edgeCode (sel ⟨(a, b), h.ne⟩).1.1 (sel ⟨(a, b), h.ne⟩).1.2 =
      edgeCode (sel ⟨(b, a), h.ne'⟩).1.1 (sel ⟨(b, a), h.ne'⟩).1.2) ∧
    ∀ a b c (_ : b < c) (hab : a ≠ b) (hac : a ≠ c),
      (sel ⟨(a, b), hab⟩).1.1 = (sel ⟨(a, c), hac⟩).1.1

omit [DecidableRel G.Adj] in
theorem cnt_edge {sel : GadgetGroup k → Dart G col} (hsel : ∀ g, grp G col (sel g) = g) {a b : Fin k}
    (hab : a ≠ b) (p : Bool) :
    cnt G col (sel ⟨(a, b), hab⟩) b p =
      if decide (a < b) = p then
        Z0 W - edgeCode (sel ⟨(a, b), hab⟩).1.1 (sel ⟨(a, b), hab⟩).1.2
      else edgeCode (sel ⟨(a, b), hab⟩).1.1 (sel ⟨(a, b), hab⟩).1.2 := by
  obtain ⟨h1, h2⟩ := col_sel G col hsel ⟨(a, b), hab⟩
  rw [cnt_of_ne G col _ p (by rw [h1]; exact hab.symm)]
  simp only [ident, sideA, h1, h2, ↓reduceIte]

omit [DecidableRel G.Adj] in
theorem cnt_vertex {sel : GadgetGroup k → Dart G col} (hsel : ∀ g, grp G col (sel g) = g)
    {a b c : Fin k} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (p : Bool) :
    cnt G col (sel ⟨(a, b), hab⟩) c p =
      if decide (b < c) = p then Z0 W - idx (sel ⟨(a, b), hab⟩).1.1
      else idx (sel ⟨(a, b), hab⟩).1.1 := by
  obtain ⟨h1, h2⟩ := col_sel G col hsel ⟨(a, b), hab⟩
  rw [cnt_of_ne G col _ p (by rw [h1]; exact hac.symm)]
  simp only [ident, sideA, h2, hbc.symm, ↓reduceIte]

theorem sig_of_not_helper {κ : Color k} (hκ : ∀ g : GadgetGroup k, κ ≠ sigma g ∧ κ ≠ sigma' g)
    {a b : Fin k} {p : Bool} (h : κ = .sig a b p) : a = b := by
  by_contra hab
  subst h
  cases p
  · exact (hκ ⟨(a, b), hab⟩).1 rfl
  · exact (hκ ⟨(a, b), hab⟩).2 rfl

/-- **Channels.** The other targets hold for a selection iff it is consistent. -/
theorem channels_iff (sel : GadgetGroup k → Dart G col) (hsel : ∀ g, grp G col (sel g) = g) :
    (∀ κ, (∀ g, κ ≠ sigma g ∧ κ ≠ sigma' g) →
      (univ.filter fun u : Grand G col =>
        sel (grp G col (own G col u)) = own G col u ∧ chan G col u = κ).card =
        target G col κ) ↔ Consistent G col sel := by
  constructor
  · intro h
    constructor
    · intro a b hab
      have := h (.eps a b false) fun g => by simp [sigma, sigma']
      rw [card_eps G col sel hsel hab, cnt_edge G col hsel, cnt_edge G col hsel] at this
      have h2 := edgeCode_lt (sel ⟨(b, a), hab.ne'⟩).1.1 (sel ⟨(b, a), hab.ne'⟩).1.2
      simp only [target, hab, ↓reduceIte, decide_true, not_lt.2 hab.le, decide_false] at this
      simp only [Bool.true_eq_false, ↓reduceIte] at this
      omega
    · intro a b c hbc hab hac
      have := h (.tau a b c false) fun g => by simp [sigma, sigma']
      rw [card_tau G col sel hsel hbc hab hac, cnt_vertex G col hsel hab hac hbc.ne,
        cnt_vertex G col hsel hac hab hbc.ne'] at this
      have h2 := idx_lt_Z0 (sel ⟨(a, c), hac⟩).1.1
      simp only [target, hbc, ne_eq, hab, not_false_eq_true, hac, and_self, ↓reduceIte,
        decide_true, not_lt.2 hbc.le, decide_false, Bool.true_eq_false] at this
      exact idx_injective (by omega)
  · rintro ⟨heps, htau⟩ κ hκ
    match κ with
    | .sig a b p =>
      obtain rfl := sig_of_not_helper hκ rfl
      rw [card_zero G col sel hsel _ fun g c p' h => absurd h (chanColor_sig_ne _ _ _ _ _ _ _)]
      cases p <;> simp [target]
    | .eps a b p =>
      by_cases hab : a < b
      · rw [card_eps G col sel hsel hab, cnt_edge G col hsel, cnt_edge G col hsel, heps a b hab]
        have h2 := edgeCode_lt (sel ⟨(b, a), hab.ne'⟩).1.1 (sel ⟨(b, a), hab.ne'⟩).1.2
        simp only [target, hab, ↓reduceIte, decide_true, not_lt.2 hab.le, decide_false]
        cases p <;> simp <;> omega
      · rw [card_zero G col sel hsel _ fun g c p' h =>
          absurd (eq_of_chanColor_eq_eps g.2 h).2.2.2 hab]
        simp [target, hab]
    | .tau a b c p =>
      by_cases hgood : b < c ∧ a ≠ b ∧ a ≠ c
      · obtain ⟨hbc, hab, hac⟩ := hgood
        rw [card_tau G col sel hsel hbc hab hac, cnt_vertex G col hsel hab hac hbc.ne,
          cnt_vertex G col hsel hac hab hbc.ne', htau a b c hbc hab hac]
        have h2 := idx_lt_Z0 (sel ⟨(a, c), hac⟩).1.1
        simp only [target, hbc, ne_eq, hab, not_false_eq_true, hac, and_self, ↓reduceIte,
          decide_true, not_lt.2 hbc.le, decide_false]
        cases p <;> simp <;> omega
      · rw [card_zero G col sel hsel _ fun g c' p' h => ?_]
        · simp only [target]
          exact (ite_eq_right_iff.2 fun h' => absurd h' hgood).symm
        · obtain ⟨-, -, h3, h4, h5⟩ := eq_of_chanColor_eq_tau h
          have hg := g.2
          rcases h4 with ⟨h6, h7⟩ | ⟨h6, h7⟩
          · by_cases hac : a = c
            · rw [h7, ← hac, h3]
            · exact absurd ⟨h5, fun hab => hg (h3.trans (hab.trans h6.symm)), hac⟩ hgood
          · by_cases hab : a = b
            · rw [h7, ← hab, h3]
            · exact absurd ⟨h5, hab, fun hac => hg (h3.trans (hac.trans h6.symm))⟩ hgood

omit [DecidableRel G.Adj] in
/-- In a consistent selection all gadgets selected in the groups `(a, ·)` share their `a`-end. -/
theorem Consistent.fst_eq {sel : GadgetGroup k → Dart G col} (hs : Consistent G col sel) {a b c : Fin k}
    (hab : a ≠ b) (hac : a ≠ c) : (sel ⟨(a, b), hab⟩).1.1 = (sel ⟨(a, c), hac⟩).1.1 := by
  rcases lt_trichotomy b c with hbc | rfl | hcb
  · exact hs.2 a b c hbc hab hac
  · rfl
  · exact (hs.2 a c b hcb hac hab).symm

omit [DecidableRel G.Adj] in
/-- In a consistent selection the gadgets selected in the groups `(a, b)` and `(b, a)` are the two
darts of one edge. -/
theorem Consistent.snd_eq {sel : GadgetGroup k → Dart G col} (hsel : ∀ g, grp G col (sel g) = g)
    (hs : Consistent G col sel) {a b : Fin k} (hab : a ≠ b) :
    (sel ⟨(a, b), hab⟩).1.2 = (sel ⟨(b, a), hab.symm⟩).1.1 := by
  have key : ∀ {a b : Fin k} (hab : a < b),
      (sel ⟨(a, b), hab.ne⟩).1.2 = (sel ⟨(b, a), hab.ne'⟩).1.1 ∧
        (sel ⟨(b, a), hab.ne'⟩).1.2 = (sel ⟨(a, b), hab.ne⟩).1.1 := by
    intro a b hab
    rcases edgeCode_eq (hs.1 a b hab) with ⟨h1, -⟩ | ⟨h1, h2⟩
    · have e1 := (col_sel G col hsel ⟨(a, b), hab.ne⟩).1
      have e2 := (col_sel G col hsel ⟨(b, a), hab.ne'⟩).1
      rw [h1] at e1
      exact absurd (e1.symm.trans e2) hab.ne
    · exact ⟨h2, h1.symm⟩
  rcases lt_or_gt_of_ne hab with h | h
  · exact (key h).1
  · exact (key h).2

/-- A class other than `a`; there is one when `k ≠ 1`. -/
def other (hk : k ≠ 1) (a : Fin k) : Fin k :=
  ⟨if (a : ℕ) = 0 then 1 else 0, by have := a.isLt; split_ifs <;> omega⟩

theorem other_ne (hk : k ≠ 1) (a : Fin k) : a ≠ other hk a := by
  intro h
  have := congrArg Fin.val h
  simp only [other] at this
  split_ifs at this <;> omega

omit [DecidableRel G.Adj] in
/-- **Consistent selections are multicolored cliques** (for `k ≠ 1`). -/
theorem multiClique_iff_consistent (hk : k ≠ 1) :
    MultiClique G col ↔
      ∃ sel : GadgetGroup k → Dart G col, (∀ g, grp G col (sel g) = g) ∧ Consistent G col sel := by
  constructor
  · rintro ⟨x, hx, hadj⟩
    refine ⟨fun g => ⟨(x g.1.1, x g.1.2), hadj _ _ g.2, by rw [hx, hx]; exact g.2⟩,
      fun g => ?_, ⟨fun a b _ => edgeCode_comm _ _, fun a b c _ _ _ => rfl⟩⟩
    simp only [grp, hx]
  · rintro ⟨sel, hsel, hs⟩
    refine ⟨fun a => (sel ⟨(a, other hk a), other_ne hk a⟩).1.1, fun a =>
      (col_sel G col hsel _).1, fun i j hij => ?_⟩
    beta_reduce
    rw [Consistent.fst_eq G col hs (other_ne hk i) hij,
      Consistent.fst_eq G col hs (other_ne hk j) hij.symm, ← Consistent.snd_eq G col hsel hs hij]
    exact (sel ⟨(i, j), hij⟩).2.1

end Clique

section Main

variable {W : Type u} [Fintype W] [LinearOrder W] (G : SimpleGraph W) [DecidableRel G.Adj]
  {k : ℕ} (col : W → Fin k)

omit [LinearOrder W] in
theorem groupCard_eq (g : GadgetGroup k) :
    Selection.groupCard (grp G col) g = dartCount G col g.1.1 g.1.2 := by
  unfold Selection.groupCard dartCount
  congr 1
  ext d
  simp only [mem_filter, mem_univ, true_and, grp, Subtype.ext_iff, Prod.ext_iff]

/-- **Fellows et al., Theorem 3 (correctness).** For `k ≠ 1` classes, `G` has a multicolored
clique iff the forest instance has a number list coloring. -/
theorem multiClique_iff_numberList (hk : k ≠ 1) :
    MultiClique G col ↔ NumberListColorable (forest G col) (lists G col) (target G col) := by
  rw [multiClique_iff_consistent G col hk, forest, lists,
    Selection.numberList_iff (N := fun _ => (k - 1) * Z0 W)]
  · refine exists_congr fun sel => ⟨fun ⟨hsel, hs⟩ => ⟨hsel, ?_⟩, fun ⟨hsel, hs⟩ => ⟨hsel, ?_⟩⟩
    · exact (channels_iff G col sel hsel).2 hs
    · exact (channels_iff G col sel hsel).1 hs
  · intro d
    have : 0 < Fintype.card W := Fintype.card_pos_iff.2 ⟨d.1.1⟩
    exact pow_pos this 6
  · intro g g'
    simp [sigma, sigma']
  · intro g g' h
    simp only [sigma, Color.sig.injEq, and_true] at h
    exact Subtype.ext (Prod.ext h.1 h.2)
  · intro g g' h
    simp only [sigma', Color.sig.injEq, and_true] at h
    exact Subtype.ext (Prod.ext h.1 h.2)
  · exact fun u g => ⟨chanColor_sig_ne _ _ _ _ _ _ _, chanColor_sig_ne _ _ _ _ _ _ _⟩
  · exact card_own G col
  · intro g
    simp only [sigma, target, ne_eq, g.2, not_false_eq_true, ↓reduceIte, groupCard_eq]
  · intro g
    simp only [sigma', target, ne_eq, g.2, not_false_eq_true, ↓reduceIte, groupCard_eq]

end Main

end Fellows

end HasseTreedepth
