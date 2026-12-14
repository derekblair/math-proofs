import Mathproofs.Combinatorics.TernaryBlockDistribution

/-!
# Two-sided windows of products of packed distributions

`TernaryPackedConvolution` bounds the *tails* of a product of agreement distributions,
whatever the block centres. Tokushige's problem needs *windows* instead: a centre is good for
a word when the number of agreements lies in an interval, so the bad words are those with
fewer than `a` or at least `b` agreements. Their number is `winVal a b D = Σ D - tail a D +
tail b D`.

* `tail_pair_conv_le`: if `tail (b - p) D + tail (a - p) D' ≤ tail (b - p) D' + tail (a - p) D`
  for every shift `p` up to the degree of `P`, the same holds for `conv P D` and `conv P D'`
  with `a, b`. For distributions of equal mass this compares the windows `(a, b)`: a window
  comparison survives convolution once all its shifts do.
* `condOK B c x y` compares the window `c` of two packed distributions of equal mass, and
  `domW B C x y` compares all windows of a list `C`. A table `conds R` lists the windows
  needed at depth `R`, that is, before multiplying by factors of total degree `R`;
  `Closed conds` says that shifting a window of `conds R` by `p ≤ s` gives a window of
  `conds (R + s)` or a trivial one. `condsOf W0` is such a table (`closed_condsOf`).
* `runW` multiplies banks (each with the degree of its distributions). Before each
  multiplication it keeps the entries a bit mask marks, after checking (`coverOK`) that
  every other entry is dominated by the kept entry its witness names, found in a lookup tree
  (`Tree.ofList`). The kernel checks the dominations; it does not search for them.
* `windowsOK_sound` and `winVal_le_of_windowsOK` turn one kernel evaluation into a bound on
  the base windows of every product of bank elements.

Nothing here refers to words.
-/

namespace PackedWindows
open PackedConv BlockDist

/-! ## Windows of distributions -/

/-- Words with fewer than `a` or at least `b` agreements: `Σ D - tail a D + tail b D`. -/
def winVal (a b : Nat) (D : List Nat) : Nat := D.sum - tail a D + tail b D

theorem tail_le_sum (t : Nat) (D : List Nat) : tail t D ≤ D.sum := sum_drop_le D t

/-- Shifted sums of a pair of comparisons. -/
theorem shiftSum_pair_le {f g f' g' : Nat → Nat} :
    ∀ (P : List Nat) (a b : Nat),
      (∀ p, p < P.length → f (b - p) + g (a - p) ≤ f' (b - p) + g' (a - p)) →
      shiftSum f P b + shiftSum g P a ≤ shiftSum f' P b + shiftSum g' P a
  | [], _, _, _ => by simp [shiftSum]
  | q :: P, a, b, h => by
    have h0 := h 0 (by simp)
    have ih := shiftSum_pair_le P (a - 1) (b - 1) (fun p hp => by
      have := h (p + 1) (by simp; omega)
      rwa [Nat.sub_sub, Nat.sub_sub, Nat.add_comm 1 p])
    simp only [Nat.sub_zero] at h0
    simp only [shiftSum]
    have hm := Nat.mul_le_mul_left q h0
    rw [Nat.mul_add, Nat.mul_add] at hm
    omega

/-- The comparison of window `(a, b)` survives convolution once all its shifts do. -/
theorem tail_pair_conv_le {D D' : List Nat} (P : List Nat) (a b : Nat)
    (h : ∀ p, p < P.length → tail (b - p) D + tail (a - p) D' ≤ tail (b - p) D' + tail (a - p) D) :
    tail b (conv P D) + tail a (conv P D') ≤ tail b (conv P D') + tail a (conv P D) := by
  rw [tail_conv, tail_conv, tail_conv, tail_conv]
  exact shiftSum_pair_le (f := fun s => tail s D) (g := fun s => tail s D')
    (f' := fun s => tail s D') (g' := fun s => tail s D) P a b h

/-! ## Window conditions on packed numbers -/

/-- Window `c = (a, b)` of `x` is at most that of `y`, for packed distributions of equal
mass. A window with `a = 0` is a tail. -/
def condOK (B : Nat) (c : Nat × Nat) (x y : Nat) : Bool :=
  if c.1 = 0 then decide (ptail B c.2 x ≤ ptail B c.2 y)
  else decide (ptail B c.2 x + ptail B c.1 y ≤ ptail B c.2 y + ptail B c.1 x)

/-- All windows of `C`. -/
def domW (B : Nat) (C : List (Nat × Nat)) (x y : Nat) : Bool := C.all fun c => condOK B c x y

theorem condOK_iff {B : Nat} {c : Nat × Nat} {x y : Nat} (h0 : ptail B 0 x = ptail B 0 y) :
    condOK B c x y = true ↔
      ptail B c.2 x + ptail B c.1 y ≤ ptail B c.2 y + ptail B c.1 x := by
  unfold condOK
  split
  · next h =>
    rw [h, h0, decide_eq_true_eq]
    omega
  · exact decide_eq_true_iff

theorem domW_refl (B : Nat) (C : List (Nat × Nat)) (x : Nat) : domW B C x x = true := by
  simp only [domW, List.all_eq_true]
  intro c _
  unfold condOK
  split <;> simp

/-- `x` packs a distribution of total mass `τ` with `len` entries. -/
def ValidLen (B τ len x : Nat) : Prop := ∃ D : List Nat, x = enc B D ∧ D.sum = τ ∧ D.length = len

theorem digitsOf_length (B : Nat) : ∀ len x : Nat, (digitsOf B len x).length = len
  | 0, _ => rfl
  | len + 1, x => by simp [digitsOf, digitsOf_length B len (x / B)]

theorem validLen_of_validOK {B τ len x : Nat} (h : validOK B τ len x = true) :
    ValidLen B τ len x := by
  simp only [validOK, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨digitsOf B len x, h.1.symm, h.2, digitsOf_length B len x⟩

theorem valid_of_validLen {B τ len x : Nat} (h : ValidLen B τ len x) : Valid B τ x := by
  obtain ⟨D, hx, hs, _⟩ := h
  exact ⟨D, hx, hs⟩

theorem ptail_zero_of_valid {B τ x : Nat} (hB : 2 ≤ B) (hτ : τ < B - 1) (hx : Valid B τ x) :
    ptail B 0 x = τ := by
  obtain ⟨D, rfl, hD⟩ := hx
  rw [ptail_enc hB (by omega), tail_zero, hD]

/-- The windows needed at depth `R` come from those at depth `R + s` by shifts `p ≤ s`. -/
def Closed (conds : Nat → List (Nat × Nat)) : Prop :=
  ∀ R s, ∀ c ∈ conds R, ∀ p, p ≤ s →
    (c.1 - p, c.2 - p) ∈ conds (R + s) ∨ c.2 - p = c.1 - p

/-- Multiplying by a packed distribution of degree at most `s` carries the windows of depth
`R + s` to those of depth `R`. -/
theorem domW_mul {B τ σ len q y z R s : Nat} {conds : Nat → List (Nat × Nat)}
    (hB : 2 ≤ B) (hclosed : Closed conds) (hσ : σ < B - 1) (hτσ : τ * σ < B - 1)
    (hlen : len ≤ s + 1) (hq : ValidLen B τ len q) (hy : Valid B σ y) (hz : Valid B σ z)
    (h : domW B (conds (R + s)) y z = true) :
    domW B (conds R) (q * y) (q * z) = true := by
  obtain ⟨Q, rfl, hQ, hQl⟩ := hq
  obtain ⟨Y, rfl, hY⟩ := hy
  obtain ⟨Z, rfl, hZ⟩ := hz
  have hYs : Y.sum < B - 1 := by omega
  have hZs : Z.sum < B - 1 := by omega
  have hQY : (conv Q Y).sum < B - 1 := by rw [sum_conv, hQ, hY]; exact hτσ
  have hQZ : (conv Q Z).sum < B - 1 := by rw [sum_conv, hQ, hZ]; exact hτσ
  have h0 : ptail B 0 (enc B Y) = ptail B 0 (enc B Z) := by
    rw [ptail_enc hB hYs, ptail_enc hB hZs, tail_zero, tail_zero, hY, hZ]
  have h0' : ptail B 0 (enc B Q * enc B Y) = ptail B 0 (enc B Q * enc B Z) := by
    rw [← enc_conv, ← enc_conv, ptail_enc hB hQY, ptail_enc hB hQZ, tail_zero, tail_zero,
      sum_conv, sum_conv, hY, hZ]
  simp only [domW, List.all_eq_true] at h ⊢
  intro c hc
  rw [condOK_iff h0']
  rw [← enc_conv, ← enc_conv, ptail_enc hB hQY, ptail_enc hB hQZ, ptail_enc hB hQY,
    ptail_enc hB hQZ]
  apply tail_pair_conv_le
  intro p hp
  rcases hclosed R s c hc p (by omega) with hmem | htriv
  · have := (condOK_iff h0).mp (h _ hmem)
    rwa [ptail_enc hB hYs, ptail_enc hB hZs, ptail_enc hB hYs, ptail_enc hB hZs] at this
  · rw [htriv]
    omega

/-! ## The window table -/

/-- Shift a window down by `q`. -/
def shiftC (c : Nat × Nat) (q : Nat) : Nat × Nat := (c.1 - q, c.2 - q)

/-- Remove repeated entries, keeping first occurrences (reversed). -/
def dedupGo : List (Nat × Nat) → List (Nat × Nat) → List (Nat × Nat)
  | seen, [] => seen
  | seen, c :: cs => if seen.contains c then dedupGo seen cs else dedupGo (c :: seen) cs

theorem mem_dedupGo : ∀ (seen cs : List (Nat × Nat)) (c : Nat × Nat),
    c ∈ seen ∨ c ∈ cs → c ∈ dedupGo seen cs
  | seen, [], c, h => by
    rcases h with h | h
    · exact h
    · simp at h
  | seen, d :: cs, c, h => by
    unfold dedupGo
    split
    · next hd =>
      apply mem_dedupGo
      rcases h with h | h
      · exact Or.inl h
      · rcases List.mem_cons.mp h with rfl | h
        · exact Or.inl (List.elem_iff.mp hd)
        · exact Or.inr h
    · apply mem_dedupGo
      rcases h with h | h
      · exact Or.inl (List.mem_cons_of_mem _ h)
      · rcases List.mem_cons.mp h with rfl | h
        · exact Or.inl List.mem_cons_self
        · exact Or.inr h

theorem mem_dedupGo_inv : ∀ (seen cs : List (Nat × Nat)) (c : Nat × Nat),
    c ∈ dedupGo seen cs → c ∈ seen ∨ c ∈ cs
  | seen, [], c, h => Or.inl h
  | seen, d :: cs, c, h => by
    unfold dedupGo at h
    split at h
    · rcases mem_dedupGo_inv seen cs c h with h | h
      · exact Or.inl h
      · exact Or.inr (List.mem_cons_of_mem _ h)
    · rcases mem_dedupGo_inv (d :: seen) cs c h with h | h
      · rcases List.mem_cons.mp h with rfl | h
        · exact Or.inr List.mem_cons_self
        · exact Or.inl h
      · exact Or.inr (List.mem_cons_of_mem _ h)

/-- The windows needed at depth `R`: all shifts by `q ≤ R` of the base windows `W0`, without
the empty ones. -/
def condsOf (W0 : List (Nat × Nat)) (R : Nat) : List (Nat × Nat) :=
  dedupGo [] ((W0.flatMap fun c => (List.range (R + 1)).map (shiftC c)).filter
    fun c => c.1 != c.2)

theorem mem_condsOf {W0 : List (Nat × Nat)} {R : Nat} {c : Nat × Nat} :
    c ∈ condsOf W0 R ↔ c.1 ≠ c.2 ∧ ∃ c0 ∈ W0, ∃ q, q ≤ R ∧ c = shiftC c0 q := by
  constructor
  · intro h
    rcases mem_dedupGo_inv [] _ c h with h | h
    · simp at h
    · simp only [List.mem_filter, List.mem_flatMap, List.mem_map, List.mem_range,
        bne_iff_ne, ne_eq] at h
      obtain ⟨⟨c0, hc0, q, hq, rfl⟩, hne⟩ := h
      exact ⟨hne, c0, hc0, q, by omega, rfl⟩
  · rintro ⟨hne, c0, hc0, q, hq, rfl⟩
    apply mem_dedupGo
    right
    simp only [List.mem_filter, List.mem_flatMap, List.mem_map, List.mem_range, bne_iff_ne,
      ne_eq]
    exact ⟨⟨c0, hc0, q, by omega, rfl⟩, hne⟩

theorem closed_condsOf (W0 : List (Nat × Nat)) : Closed (condsOf W0) := by
  intro R s c hc p hp
  obtain ⟨_, c0, hc0, q, hq, rfl⟩ := mem_condsOf.mp hc
  by_cases h : c0.2 - q - p = c0.1 - q - p
  · exact Or.inr (by simpa [shiftC] using h)
  · left
    refine mem_condsOf.mpr ⟨?_, c0, hc0, q + p, by omega, ?_⟩
    · simpa [shiftC] using Ne.symm h
    · simp [shiftC, Nat.sub_sub]

/-! ## Lookup trees -/

/-- Binary trees with numbers at the leaves. They give logarithmic lookup of the entries that
the certificates name as witnesses. -/
inductive Tree where
  | nil
  | leaf (x : Nat)
  | node (l r : Tree)

namespace Tree

/-- The leaf reached by the binary digits of `p`, least significant first. -/
def get : Tree → Nat → Option Nat
  | nil, _ => none
  | leaf x, _ => some x
  | node l r, p => if p % 2 = 0 then get l (p / 2) else get r (p / 2)

/-- Pair up neighbours. -/
def pairUp : List Tree → List Tree
  | a :: b :: rest => node a b :: pairUp rest
  | ts => ts

/-- Pair up until one tree is left, for at most `fuel` rounds. -/
def build : Nat → List Tree → Tree
  | _, [] => nil
  | _, [t] => t
  | 0, _ => nil
  | fuel + 1, ts => build fuel (pairUp ts)

/-- A tree with the entries of `xs` at its leaves. -/
def ofList (xs : List Nat) : Tree := build 64 (xs.map leaf)

/-- The numbers at the leaves. -/
def elems : Tree → List Nat
  | nil => []
  | leaf x => [x]
  | node l r => elems l ++ elems r

theorem mem_of_get : ∀ {t : Tree} {p y : Nat}, t.get p = some y → y ∈ t.elems
  | nil, _, _, h => by simp [get] at h
  | leaf x, _, y, h => by
    simp only [get, Option.some.injEq] at h
    simp [elems, h]
  | node l r, p, y, h => by
    simp only [get] at h
    split at h
    · exact List.mem_append_left _ (mem_of_get h)
    · exact List.mem_append_right _ (mem_of_get h)

theorem elems_pairUp : ∀ ts : List Tree, (pairUp ts).flatMap elems = ts.flatMap elems
  | a :: b :: rest => by
    simp only [pairUp, List.flatMap_cons, elems, elems_pairUp rest, List.append_assoc]
  | [] => rfl
  | [_] => rfl

theorem mem_build : ∀ (fuel : Nat) (ts : List Tree) {y : Nat},
    y ∈ (build fuel ts).elems → y ∈ ts.flatMap elems
  | _, [], _, h => by simp [build, elems] at h
  | _, [t], _, h => by simpa [build] using h
  | 0, _ :: _ :: _, _, h => by simp [build, elems] at h
  | fuel + 1, a :: b :: rest, y, h => by
    have := mem_build fuel (pairUp (a :: b :: rest)) h
    rwa [elems_pairUp] at this

theorem mem_ofList {xs : List Nat} {y : Nat} (h : y ∈ (ofList xs).elems) : y ∈ xs := by
  have := mem_build 64 _ h
  simpa [List.flatMap_map, elems] using this

end Tree

/-! ## Certified pruning -/

/-- The entries of `items` whose bit in `mask` is set (bit `i` for entry `i`). -/
def maskFilter : Nat → List Nat → List Nat
  | _, [] => []
  | m, x :: xs => if m % 2 = 1 then x :: maskFilter (m / 2) xs else maskFilter (m / 2) xs

/-- Every entry of `items` is kept (its bit in `m` is set) or is dominated by the entry that
`look` returns for its witness, the next base-`D` digit of `w`. -/
def coverOK (dom : Nat → Nat → Bool) (D : Nat) (look : Nat → Option Nat) :
    Nat → Nat → List Nat → Bool
  | _, _, [] => true
  | m, w, x :: xs =>
    if m % 2 = 1 then coverOK dom D look (m / 2) w xs
    else
      (match look (w % D) with
        | some y => dom x y
        | none => false) && coverOK dom D look (m / 2) (w / D) xs

theorem maskFilter_sub : ∀ (m : Nat) (items : List Nat), ∀ y ∈ maskFilter m items, y ∈ items
  | _, [], y, hy => by simp [maskFilter] at hy
  | m, x :: xs, y, hy => by
    unfold maskFilter at hy
    split at hy
    · rcases List.mem_cons.mp hy with rfl | hy
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (maskFilter_sub (m / 2) xs y hy)
    · exact List.mem_cons_of_mem _ (maskFilter_sub (m / 2) xs y hy)

/-- What `coverOK` certifies. -/
theorem coverOK_sound {dom : Nat → Nat → Bool} {D : Nat} {look : Nat → Option Nat} :
    ∀ (m w : Nat) (items : List Nat), coverOK dom D look m w items = true →
      ∀ x ∈ items, x ∈ maskFilter m items ∨ ∃ j y, look j = some y ∧ dom x y = true
  | _, _, [], _, x, hx => by simp at hx
  | m, w, z :: zs, h, x, hx => by
    have hcons : maskFilter (m / 2) zs ⊆ maskFilter m (z :: zs) := by
      intro y hy
      unfold maskFilter
      split
      · exact List.mem_cons_of_mem _ hy
      · exact hy
    unfold coverOK at h
    split at h
    · next hm =>
      rcases List.mem_cons.mp hx with rfl | hx
      · left
        unfold maskFilter
        simp [hm]
      · rcases coverOK_sound (m / 2) w zs h x hx with h' | h'
        · exact Or.inl (hcons h')
        · exact Or.inr h'
    · rw [Bool.and_eq_true] at h
      obtain ⟨h1, h2⟩ := h
      rcases List.mem_cons.mp hx with rfl | hx
      · right
        split at h1
        · next y hy => exact ⟨w % D, y, hy, h1⟩
        · exact absurd h1 (by simp)
      · rcases coverOK_sound (m / 2) (w / D) zs h2 x hx with h' | h'
        · exact Or.inl (hcons h')
        · exact Or.inr h'

/-! ## The pipeline -/

/-- Pruning data for one stage: the kept entries (`mask`), the witnesses (`wit`, one base-`D`
digit per other entry) and the base `D`. -/
structure Step where
  mask : Nat
  wit : Nat
  D : Nat

/-- Sum of the degrees. -/
def degSum (banks : List (Nat × List Nat)) : Nat := (banks.map Prod.fst).sum

/-- Multiply the banks in one at a time. Before each multiplication, the current entries are
pruned to those the step keeps, after checking that every other entry is dominated by a kept
entry in the windows for the remaining degree. -/
def runW (B : Nat) (conds : Nat → List (Nat × Nat)) :
    List Nat → List (Nat × List Nat) → List Step → Option (List Nat)
  | items, [], [] => some items
  | items, (s, b) :: bs, st :: sts =>
    let kept := maskFilter st.mask items
    if coverOK (domW B (conds (s + degSum bs))) st.D (Tree.ofList kept).get st.mask st.wit
        items then
      runW B conds (b.flatMap fun q => kept.map (q * ·)) bs sts
    else none
  | _, _, _ => none

/-- Products of one entry from each bank, in order. -/
def IsProd : List (List Nat) → Nat → Prop
  | [], x => x = 1
  | b :: bs, x => ∃ q ∈ b, ∃ y, IsProd bs y ∧ x = q * y

theorem one_le_prod : ∀ {τs : List Nat}, (∀ τ ∈ τs, 1 ≤ τ) → 1 ≤ τs.prod
  | [], _ => by simp
  | τ :: τs, h => by
    rw [List.prod_cons]
    exact Nat.mul_le_mul (h τ List.mem_cons_self)
      (one_le_prod fun σ hσ => h σ (List.mem_cons_of_mem _ hσ))

theorem valid_of_isProd {B : Nat} : ∀ {banks : List (Nat × List Nat)} {τs : List Nat},
    Forall2 (fun sb τ => ∀ q ∈ sb.2, ValidLen B τ (sb.1 + 1) q) banks τs →
    ∀ {z : Nat}, IsProd (banks.map Prod.snd) z → Valid B τs.prod z
  | [], [], Forall2.nil, z, hz => by
    simp only [List.map_nil, IsProd] at hz
    subst hz
    exact ⟨[1], rfl, rfl⟩
  | _ :: _, _ :: _, Forall2.cons hb hrest, _, hz => by
    simp only [List.map_cons, IsProd] at hz
    obtain ⟨q, hq, z', hz', rfl⟩ := hz
    rw [List.prod_cons]
    exact valid_mul (valid_of_validLen (hb q hq)) (valid_of_isProd hrest hz')

theorem domW_trans {B σ x y z : Nat} {C : List (Nat × Nat)} (hB : 2 ≤ B) (hσ : σ < B - 1)
    (hx : Valid B σ x) (hy : Valid B σ y) (hz : Valid B σ z)
    (h1 : domW B C x y = true) (h2 : domW B C y z = true) : domW B C x z = true := by
  have h0x := ptail_zero_of_valid hB hσ hx
  have h0y := ptail_zero_of_valid hB hσ hy
  have h0z := ptail_zero_of_valid hB hσ hz
  simp only [domW, List.all_eq_true] at h1 h2 ⊢
  intro c hc
  have e1 := (condOK_iff (h0x.trans h0y.symm)).mp (h1 c hc)
  have e2 := (condOK_iff (h0y.trans h0z.symm)).mp (h2 c hc)
  exact (condOK_iff (h0x.trans h0z.symm)).mpr (by omega)

/-- The pipeline invariant: every product of entries of the banks seen so far (`seen`), times
any product of later banks, is dominated by an entry of the output, in the base windows. -/
theorem runW_sound {B : Nat} {conds : Nat → List (Nat × Nat)} (hB : 2 ≤ B)
    (hclosed : Closed conds) :
    ∀ (banks : List (Nat × List Nat)) (steps : List Step) (τs : List Nat) (items out : List Nat)
      (seen : Nat → Prop) (σ : Nat),
      Forall2 (fun sb τ => ∀ q ∈ sb.2, ValidLen B τ (sb.1 + 1) q) banks τs →
      (∀ τ ∈ τs, 1 ≤ τ) → σ * τs.prod < B - 1 →
      (∀ x, seen x → Valid B σ x) → (∀ y ∈ items, Valid B σ y) →
      (∀ x, seen x → ∃ y ∈ items, domW B (conds (degSum banks)) x y = true) →
      runW B conds items banks steps = some out →
      (∀ y ∈ out, Valid B (σ * τs.prod) y) ∧
      ∀ x, seen x → ∀ z, IsProd (banks.map Prod.snd) z →
        ∃ y ∈ out, domW B (conds 0) (z * x) y = true
  | [], [], [], items, out, seen, σ, _, _, _, _, hitems, hdom, hrun => by
    simp only [runW, Option.some.injEq] at hrun
    subst hrun
    simp only [List.prod_nil, Nat.mul_one]
    refine ⟨hitems, fun x hx z hz => ?_⟩
    simp only [List.map_nil, IsProd] at hz
    subst hz
    rw [Nat.one_mul]
    exact hdom x hx
  | (s, b) :: bs, st :: sts, τ :: τs, items, out, seen, σ,
      Forall2.cons hb hrest, hpos, hprod, hseen, hitems, hdom, hrun => by
    simp only [runW] at hrun
    split at hrun
    · next hcov =>
      have hτ : 1 ≤ τ := hpos τ List.mem_cons_self
      have hpos' : ∀ σ' ∈ τs, 1 ≤ σ' := fun σ' h => hpos σ' (List.mem_cons_of_mem _ h)
      have hp1 := one_le_prod hpos'
      rw [List.prod_cons] at hprod
      have hle1 : σ ≤ σ * (τ * τs.prod) := Nat.le_mul_of_pos_right _ (Nat.mul_pos hτ hp1)
      have hle2 : σ * τ ≤ σ * (τ * τs.prod) := by
        rw [← Nat.mul_assoc]
        exact Nat.le_mul_of_pos_right _ hp1
      have hkept : ∀ y ∈ maskFilter st.mask items, Valid B σ y :=
        fun y hy => hitems y (maskFilter_sub _ _ y hy)
      have hcover := coverOK_sound st.mask st.wit items hcov
      have hR : degSum ((s, b) :: bs) = s + degSum bs := by
        simp only [degSum, List.map_cons, List.sum_cons]
      -- every seen product is dominated by a kept entry
      have hstep : ∀ x, seen x → ∃ y ∈ maskFilter st.mask items,
          domW B (conds (degSum bs + s)) x y = true := by
        intro x hx
        obtain ⟨y, hy, hxy⟩ := hdom x hx
        rw [hR, Nat.add_comm] at hxy
        rcases hcover y hy with hk | ⟨j, z, hz, hyz⟩
        · exact ⟨y, hk, hxy⟩
        · have hz' := Tree.mem_ofList (Tree.mem_of_get hz)
          refine ⟨z, hz', ?_⟩
          rw [Nat.add_comm] at hyz
          exact domW_trans hB (by omega) (hseen x hx) (hitems y hy) (hkept z hz') hxy hyz
      have ih := runW_sound hB hclosed bs sts τs
        (b.flatMap fun q => (maskFilter st.mask items).map (q * ·)) out
        (fun x => ∃ q ∈ b, ∃ x', seen x' ∧ x = q * x') (σ * τ) hrest hpos'
        (by rw [Nat.mul_assoc]; exact hprod)
        (by
          rintro x ⟨q, hq, x', hx', rfl⟩
          rw [Nat.mul_comm σ τ]
          exact valid_mul (valid_of_validLen (hb q hq)) (hseen x' hx'))
        (by
          intro y hy
          obtain ⟨q, hq, y', hy', rfl⟩ := mem_mulMap.mp hy
          rw [Nat.mul_comm σ τ]
          exact valid_mul (valid_of_validLen (hb q hq)) (hkept y' hy'))
        (by
          rintro x ⟨q, hq, x', hx', rfl⟩
          obtain ⟨y, hy, hxy⟩ := hstep x' hx'
          refine ⟨q * y, mem_mulMap.mpr ⟨q, hq, y, hy, rfl⟩, ?_⟩
          exact domW_mul hB hclosed (by omega) (by rw [Nat.mul_comm]; omega) (Nat.le_refl _)
            (hb q hq) (hseen x' hx') (hkept y hy) hxy)
        hrun
      rw [List.prod_cons, ← Nat.mul_assoc]
      refine ⟨ih.1, fun x hx z hz => ?_⟩
      simp only [List.map_cons, IsProd] at hz
      obtain ⟨q, hq, z', hz', rfl⟩ := hz
      obtain ⟨y, hy, hdy⟩ := ih.2 (q * x) ⟨q, hq, x, hx, rfl⟩ z' hz'
      refine ⟨y, hy, ?_⟩
      rwa [show q * z' * x = z' * (q * x) by rw [Nat.mul_comm q z', Nat.mul_assoc]]
    · exact absurd hrun (by simp)
  | [], _ :: _, _, _, _, _, _, _, _, _, _, _, _, hrun => by simp [runW] at hrun
  | _ :: _, [], _, _, _, _, _, _, _, _, _, _, _, hrun => by simp [runW] at hrun
  | [], [], _ :: _, _, _, _, _, h, _, _, _, _, _, _ => by cases h
  | _ :: _, _ :: _, [], _, _, _, _, h, _, _, _, _, _, _ => by cases h

/-! ## The kernel check -/

/-- Window `(a, b)` of a packed distribution of mass `τ` is at most `β`. -/
def boundW (B τ : Nat) (W : List ((Nat × Nat) × Nat)) (x : Nat) : Bool :=
  W.all fun w => decide (τ - ptail B w.1.1 x + ptail B w.1.2 x ≤ w.2)

/-- The kernel check for one shape: the first bank is the initial list of entries, the
pipeline runs over the other banks, and every final entry meets the window bounds. -/
def windowsOK (B τ : Nat) (conds : Nat → List (Nat × Nat)) (banks : List (Nat × List Nat))
    (steps : List Step) (W : List ((Nat × Nat) × Nat)) : Bool :=
  W.all (fun w => (conds 0).contains w.1) &&
    match banks with
    | [] => false
    | (_, b) :: bs =>
      match runW B conds b bs steps with
      | some out => out.all (boundW B τ W)
      | none => false

/-- **Windows from one kernel evaluation.** Every product of one entry from each bank has
window `(a, b)` at most `β`, for every `((a, b), β) ∈ W`. -/
theorem windowsOK_sound {B : Nat} {conds : Nat → List (Nat × Nat)} (hB : 2 ≤ B)
    (hclosed : Closed conds) {banks : List (Nat × List Nat)} {τs : List Nat} {steps : List Step}
    {W : List ((Nat × Nat) × Nat)}
    (hv : Forall2 (fun sb τ => ∀ q ∈ sb.2, ValidLen B τ (sb.1 + 1) q) banks τs)
    (hpos : ∀ τ ∈ τs, 1 ≤ τ) (hprod : τs.prod < B - 1)
    (hok : windowsOK B τs.prod conds banks steps W = true) :
    ∀ x, IsProd (banks.map Prod.snd) x → ∀ w ∈ W,
      τs.prod - ptail B w.1.1 x + ptail B w.1.2 x ≤ w.2 := by
  intro x hx w hw
  have hxv := valid_of_isProd hv hx
  simp only [windowsOK, Bool.and_eq_true, List.all_eq_true] at hok
  obtain ⟨hmem, hrest⟩ := hok
  match banks, τs, hv, hrest, hx with
  | (s, b) :: bs, τ :: τs', Forall2.cons hb hv', hrest, hx =>
    simp only at hrest
    split at hrest
    · next out hrun =>
      simp only [List.map_cons, IsProd] at hx
      obtain ⟨q, hq, z, hz, rfl⟩ := hx
      have hpos' : ∀ σ' ∈ τs', 1 ≤ σ' := fun σ' h => hpos σ' (List.mem_cons_of_mem _ h)
      have hτ : 1 ≤ τ := hpos τ List.mem_cons_self
      rw [List.prod_cons] at hprod hxv hrest ⊢
      have hle : τ ≤ τ * τs'.prod := Nat.le_mul_of_pos_right _ (one_le_prod hpos')
      obtain ⟨hout, hdom⟩ := runW_sound hB hclosed bs steps τs' b out (fun x => x ∈ b) τ hv'
        hpos' hprod (fun x hx => valid_of_validLen (hb x hx))
        (fun y hy => valid_of_validLen (hb y hy))
        (fun x hx => ⟨x, hx, domW_refl B _ x⟩) hrun
      obtain ⟨y, hy, hxy⟩ := hdom q hq z hz
      have hb' := List.all_eq_true.mp hrest y hy
      simp only [boundW, List.all_eq_true, decide_eq_true_eq] at hb'
      have hwy := hb' w hw
      rw [show q * z = z * q from Nat.mul_comm q z] at hxv ⊢
      have hx0 := ptail_zero_of_valid hB (by omega) hxv
      have hy0 := ptail_zero_of_valid hB (by omega) (hout y hy)
      have hc := (condOK_iff (hx0.trans hy0.symm)).mp
        (List.all_eq_true.mp hxy w.1 (List.elem_iff.mp (hmem w hw)))
      obtain ⟨X, hXe, hX⟩ := hxv
      obtain ⟨Y, hYe, hY⟩ := hout y hy
      rw [hXe] at hc ⊢
      rw [hYe] at hc hwy
      have hXs : X.sum < B - 1 := by omega
      have hYs : Y.sum < B - 1 := by omega
      rw [ptail_enc hB hXs, ptail_enc hB hXs] at hc ⊢
      rw [ptail_enc hB hYs, ptail_enc hB hYs] at hc hwy
      have ha := tail_le_sum w.1.1 X
      have ha' := tail_le_sum w.1.1 Y
      omega
    · exact absurd hrest (by simp)

theorem isProd_convNest {B : Nat} : ∀ {Ds : List (List Nat)} {banks : List (List Nat)},
    Forall2 (fun D b => enc B D ∈ b) Ds banks → IsProd banks (enc B (convNest Ds))
  | [], [], Forall2.nil => by simp [IsProd, convNest, enc]
  | D :: Ds, b :: bs, Forall2.cons hD hrest =>
    ⟨enc B D, hD, enc B (convNest Ds), isProd_convNest hrest, by simp [convNest, enc_conv]⟩

/-- The same bound for distributions whose packings lie in the banks. -/
theorem winVal_le_of_windowsOK {B : Nat} {conds : Nat → List (Nat × Nat)} (hB : 2 ≤ B)
    (hclosed : Closed conds) {banks : List (Nat × List Nat)} {τs : List Nat} {steps : List Step}
    {W : List ((Nat × Nat) × Nat)}
    (hv : Forall2 (fun sb τ => ∀ q ∈ sb.2, ValidLen B τ (sb.1 + 1) q) banks τs)
    (hpos : ∀ τ ∈ τs, 1 ≤ τ) (hprod : τs.prod < B - 1)
    (hok : windowsOK B τs.prod conds banks steps W = true) {Ds : List (List Nat)}
    (hDs : Forall2 (fun D b => enc B D ∈ b) Ds (banks.map Prod.snd))
    (hsum : (convNest Ds).sum = τs.prod) :
    ∀ w ∈ W, winVal w.1.1 w.1.2 (convNest Ds) ≤ w.2 := by
  intro w hw
  have h := windowsOK_sound hB hclosed hv hpos hprod hok _ (isProd_convNest hDs) w hw
  have hs : (convNest Ds).sum < B - 1 := by omega
  rw [ptail_enc hB hs, ptail_enc hB hs] at h
  unfold winVal
  rw [hsum]
  exact h

end PackedWindows

#print axioms PackedWindows.runW_sound
#print axioms PackedWindows.windowsOK_sound
#print axioms PackedWindows.winVal_le_of_windowsOK
