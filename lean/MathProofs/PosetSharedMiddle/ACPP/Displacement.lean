import MathProofs.PosetSharedMiddle.ACPP.ChooseTriple

/-!
# ACPP v2, Lemma 4.2 (the displacement bound) and Claims 4.3, 4.4

Throughout, `(x, y, z)` is a triple with the structure given by ACPP v2, Lemma 3.2
(`TripleShape`): Case D, the partition (3.5) `X = L ⊔ {x, y, z} ⊔ U` with `L = {w ≺ y}`,
`U = {w ≻ y}`, and (3.6) `L ∪ {x} ≺ U ∪ {z}`.

ACPP's proof of Claim 4.3 writes `e(P) = e(P[L']) e(P[U']) (1 + r + s)` with
`r = P[f_{L'}(x) = m]`, `s = P[f_{U'}(z) = 1]`, and uses that, conditionally on
`f(x) < f(y)`, the order induced on `L' = L ∪ {x}` is uniform. We formalize the same counting
with events of `P` itself:

* `A = {x ≺ y ≺ z}`, `B = {f(y) < f(x)}`, `C = {f(z) < f(y)}` partition the linear extensions;
* `XLast` (`x` is last in `L'`) and `ZFirst` (`z` is first in `U' = U ∪ {z}`);
* adjacent swaps give `P[B] = P[A ∩ XLast]`, `P[C] = P[A ∩ ZFirst]`,
  `P[B ∩ ZFirst] = P[C ∩ XLast] = P[A ∩ XLast ∩ ZFirst]` (in `B`, `x` immediately follows `y`;
  in `C`, `y` immediately follows `z`);
* exchanging the `U'`-parts of two extensions in `A` (`mixExt`) gives the independence
  `P[A ∩ XLast ∩ ZFirst] P[A] = P[A ∩ XLast] P[A ∩ ZFirst]`, which is ACPP's factorization
  `e(P) = e(P[L']) e(P[U']) (1 + r + s)` restricted to `A`.

These give `P[∃ w ∈ L, f(x) < f(w)] = (1 - p)(1 - r)` and its mirror image, hence
`α, β ≥ V(a)` (`alpha_ge`, `beta_ge`); the rest is Claims 4.3 and 4.4.
-/

namespace PosetSharedMiddle

open Finset Classical

section Order

variable {α : Type} [PartialOrder α]

/-- The structure of a BFT triple given by ACPP v2, Lemma 3.2: Case D, the partition (3.5)
and the relation (3.6). -/
structure TripleShape (x y z : α) : Prop where
  caseD : CaseD x y z
  cover : ∀ w, w < y ∨ w = x ∨ w = y ∨ w = z ∨ y < w
  sep : ∀ w w', (w < y ∨ w = x) → (y < w' ∨ w' = z) → w < w'

/-- The elements of `U ∪ {z}`. -/
def IsHigh (y z w : α) : Prop :=
  y < w ∨ w = z

variable {x y z : α} (hS : TripleShape x y z)
include hS

theorem TripleShape.xz : x < z := hS.caseD.1

theorem TripleShape.ixy : Incomp x y := hS.caseD.2.1

theorem TripleShape.iyz : Incomp y z := hS.caseD.2.2

theorem TripleShape.lt_z {w : α} (h : w < y) : w < z :=
  hS.sep w z (Or.inl h) (Or.inr rfl)

theorem TripleShape.x_lt {w : α} (h : y < w) : x < w :=
  hS.sep x w (Or.inr rfl) (Or.inl h)

theorem TripleShape.ne_x_of_lt {w : α} (h : w < y) : w ≠ x :=
  fun e => hS.ixy.1 (e ▸ h.le)

theorem TripleShape.ne_z_of_lt {w : α} (h : w < y) : w ≠ z :=
  fun e => hS.iyz.2 (e ▸ h.le)

theorem TripleShape.ne_x_of_gt {w : α} (h : y < w) : w ≠ x :=
  fun e => hS.ixy.2 (e ▸ h.le)

theorem TripleShape.ne_z_of_gt {w : α} (h : y < w) : w ≠ z :=
  fun e => hS.iyz.1 (e ▸ h.le)

theorem TripleShape.xy : x ≠ y := hS.ixy.ne

theorem TripleShape.yz : y ≠ z := hS.iyz.ne

theorem TripleShape.xz' : x ≠ z := hS.xz.ne

end Order

section Shape

variable {α : Type} [PartialOrder α] [Fintype α]

/-- `x ≺ y ≺ z` in the linear extension. -/
def InOrder3 (x y z : α) (L : LinExt α) : Prop :=
  L.Before x y ∧ L.Before y z

/-- `x` comes after every element of `L = {w ≺ y}`: `x` is last in `L ∪ {x}`. -/
def XLast (x y : α) (L : LinExt α) : Prop :=
  ∀ w, w < y → L.Before w x

/-- `z` comes before every element of `U = {w ≻ y}`: `z` is first in `U ∪ {z}`. -/
def ZFirst (y z : α) (L : LinExt α) : Prop :=
  ∀ w, y < w → L.Before z w

/-- If nothing lies between `a` and `b`, then `b` immediately follows `a`. -/
theorem LinExt.adj_of_no_between (L : LinExt α) {a b : α} (hab : L.Before a b)
    (hno : ∀ w, L.Before a w → L.Before w b → False) : (L.1 b : ℕ) = L.1 a + 1 := by
  by_contra hne
  have hab' : (L.1 a : ℕ) < L.1 b := hab
  have hb := (L.1 b).isLt
  have hlt : (L.1 a : ℕ) + 1 < Fintype.card α := by omega
  obtain ⟨w, hw⟩ : ∃ w, (L.1 w : ℕ) = L.1 a + 1 :=
    ⟨L.1.symm ⟨(L.1 a : ℕ) + 1, hlt⟩, by rw [Equiv.apply_symm_apply]⟩
  have h1 : L.Before a w := by
    show (L.1 a : ℕ) < (L.1 w : ℕ)
    omega
  have h2 : L.Before w b := by
    show (L.1 w : ℕ) < (L.1 b : ℕ)
    omega
  exact hno w h1 h2

variable {x y z : α} (hS : TripleShape x y z)
include hS

/-- In `B = {f(y) < f(x)}`, `x` immediately follows `y`. -/
theorem TripleShape.adj_yx (L : LinExt α) (h : L.Before y x) : (L.1 x : ℕ) = L.1 y + 1 :=
  L.adj_of_no_between h fun w h1 h2 => by
    rcases hS.cover w with hw | rfl | rfl | rfl | hw
    · exact LinExt.before_asymm h1 (L.before_of_lt hw)
    · exact L.before_irrefl _ h2
    · exact L.before_irrefl _ h1
    · exact LinExt.before_asymm h2 (L.before_of_lt hS.xz)
    · exact LinExt.before_asymm h2 (L.before_of_lt (hS.x_lt hw))

/-- In `C = {f(z) < f(y)}`, `y` immediately follows `z`. -/
theorem TripleShape.adj_zy (L : LinExt α) (h : L.Before z y) : (L.1 y : ℕ) = L.1 z + 1 :=
  L.adj_of_no_between h fun w h1 h2 => by
    rcases hS.cover w with hw | rfl | rfl | rfl | hw
    · exact LinExt.before_asymm h1 (L.before_of_lt (hS.lt_z hw))
    · exact LinExt.before_asymm h1 (L.before_of_lt hS.xz)
    · exact L.before_irrefl _ h2
    · exact L.before_irrefl _ h1
    · exact LinExt.before_asymm h2 (L.before_of_lt hw)

/-- In `A ∩ XLast`, `y` immediately follows `x`. -/
theorem TripleShape.adj_xy (L : LinExt α) (hA : InOrder3 x y z L) (hX : XLast x y L) :
    (L.1 y : ℕ) = L.1 x + 1 :=
  L.adj_of_no_between hA.1 fun w h1 h2 => by
    rcases hS.cover w with hw | rfl | rfl | rfl | hw
    · exact LinExt.before_asymm h1 (hX w hw)
    · exact L.before_irrefl _ h1
    · exact L.before_irrefl _ h2
    · exact LinExt.before_asymm h2 hA.2
    · exact LinExt.before_asymm h2 (L.before_of_lt hw)

/-- In `A ∩ ZFirst`, `z` immediately follows `y`. -/
theorem TripleShape.adj_yz (L : LinExt α) (hA : InOrder3 x y z L) (hZ : ZFirst y z L) :
    (L.1 z : ℕ) = L.1 y + 1 :=
  L.adj_of_no_between hA.2 fun w h1 h2 => by
    rcases hS.cover w with hw | rfl | rfl | rfl | hw
    · exact LinExt.before_asymm h1 (L.before_of_lt hw)
    · exact LinExt.before_asymm h1 hA.1
    · exact L.before_irrefl _ h1
    · exact L.before_irrefl _ h2
    · exact LinExt.before_asymm h2 (hZ w hw)

/-- Exchanging `x` and `y` matches `B ∩ Q` with `A ∩ XLast ∩ Q`, for an event `Q` that does
not depend on the positions of `x` and `y`. -/
theorem TripleShape.prob_swap_xy (Q : LinExt α → Prop)
    (hQ : ∀ L L' : LinExt α, (∀ w, w ≠ x → w ≠ y → (L.1 w : ℕ) = L'.1 w) → Q L → Q L') :
    prob (fun L => L.Before y x ∧ Q L) =
      prob (fun L => (InOrder3 x y z L ∧ XLast x y L) ∧ Q L) := by
  refine prob_eq_of_swap hS.ixy.symm (fun L hL => hS.adj_yx L hL.1) (fun L hadj hL => ?_)
    (fun L hL => hS.adj_xy L hL.1.1 hL.1.2) (fun L hadj hL => ?_)
  · obtain ⟨h1, h2, h3⟩ := L.swapAdj_val hS.ixy.symm hadj
    have hyx : (L.1 y : ℕ) < L.1 x := hL.1
    refine ⟨⟨⟨?_, ?_⟩, fun w hw => ?_⟩, hQ L _ (fun w hwx hwy => (h3 w hwy hwx).symm) hL.2⟩
    · show ((L.swapAdj _ hadj).1 x : ℕ) < (L.swapAdj _ hadj).1 y
      omega
    · show ((L.swapAdj _ hadj).1 y : ℕ) < (L.swapAdj _ hadj).1 z
      have := h3 z hS.yz.symm hS.xz'.symm
      have : (L.1 x : ℕ) < L.1 z := L.before_of_lt hS.xz
      omega
    · show ((L.swapAdj _ hadj).1 w : ℕ) < (L.swapAdj _ hadj).1 x
      have := h3 w hw.ne (hS.ne_x_of_lt hw)
      have : (L.1 w : ℕ) < L.1 y := L.before_of_lt hw
      omega
  · obtain ⟨h1, h2, h3⟩ := L.swapAdj_val hS.ixy.symm.symm hadj
    refine ⟨?_, hQ L _ (fun w hwx hwy => (h3 w hwx hwy).symm) hL.2⟩
    show ((L.swapAdj _ hadj).1 y : ℕ) < (L.swapAdj _ hadj).1 x
    have : (L.1 x : ℕ) < L.1 y := hL.1.1.1
    omega

/-- Exchanging `y` and `z` matches `C ∩ Q` with `A ∩ ZFirst ∩ Q`, for an event `Q` that does
not depend on the positions of `y` and `z`. -/
theorem TripleShape.prob_swap_yz (Q : LinExt α → Prop)
    (hQ : ∀ L L' : LinExt α, (∀ w, w ≠ y → w ≠ z → (L.1 w : ℕ) = L'.1 w) → Q L → Q L') :
    prob (fun L => L.Before z y ∧ Q L) =
      prob (fun L => (InOrder3 x y z L ∧ ZFirst y z L) ∧ Q L) := by
  refine prob_eq_of_swap hS.iyz.symm (fun L hL => hS.adj_zy L hL.1) (fun L hadj hL => ?_)
    (fun L hL => hS.adj_yz L hL.1.1 hL.1.2) (fun L hadj hL => ?_)
  · obtain ⟨h1, h2, h3⟩ := L.swapAdj_val hS.iyz.symm hadj
    have hzy : (L.1 z : ℕ) < L.1 y := hL.1
    refine ⟨⟨⟨?_, ?_⟩, fun w hw => ?_⟩, hQ L _ (fun w hwy hwz => (h3 w hwz hwy).symm) hL.2⟩
    · show ((L.swapAdj _ hadj).1 x : ℕ) < (L.swapAdj _ hadj).1 y
      have := h3 x hS.xz' hS.xy
      have : (L.1 x : ℕ) < L.1 z := L.before_of_lt hS.xz
      omega
    · show ((L.swapAdj _ hadj).1 y : ℕ) < (L.swapAdj _ hadj).1 z
      omega
    · show ((L.swapAdj _ hadj).1 z : ℕ) < (L.swapAdj _ hadj).1 w
      have := h3 w (hS.ne_z_of_gt hw) hw.ne'
      have : (L.1 y : ℕ) < L.1 w := L.before_of_lt hw
      omega
  · obtain ⟨h1, h2, h3⟩ := L.swapAdj_val hS.iyz.symm.symm hadj
    refine ⟨?_, hQ L _ (fun w hwy hwz => (h3 w hwy hwz).symm) hL.2⟩
    show ((L.swapAdj _ hadj).1 z : ℕ) < (L.swapAdj _ hadj).1 y
    have : (L.1 y : ℕ) < L.1 z := hL.1.1.2
    omega

theorem TripleShape.zFirst_stable : ∀ L L' : LinExt α,
    (∀ w, w ≠ x → w ≠ y → (L.1 w : ℕ) = L'.1 w) → ZFirst y z L → ZFirst y z L' := by
  intro L L' hpos hZ w hw
  have h1 := hpos z hS.xz'.symm hS.yz.symm
  have h2 := hpos w (hS.ne_x_of_gt hw) hw.ne'
  have : (L.1 z : ℕ) < L.1 w := hZ w hw
  show (L'.1 z : ℕ) < L'.1 w
  omega

theorem TripleShape.xLast_stable : ∀ L L' : LinExt α,
    (∀ w, w ≠ y → w ≠ z → (L.1 w : ℕ) = L'.1 w) → XLast x y L → XLast x y L' := by
  intro L L' hpos hX w hw
  have h1 := hpos x hS.xy hS.xz'
  have h2 := hpos w hw.ne (hS.ne_z_of_lt hw)
  have : (L.1 w : ℕ) < L.1 x := hX w hw
  show (L'.1 w : ℕ) < L'.1 x
  omega

/-! ### The partition `A ⊔ B ⊔ C` -/

/-- Every event splits along `B = {f(y) < f(x)}`, `A = {x ≺ y ≺ z}`, `C = {f(z) < f(y)}`. -/
theorem TripleShape.prob_split (E : LinExt α → Prop) :
    prob E = prob (fun L => L.Before y x ∧ E L) + prob (fun L => InOrder3 x y z L ∧ E L) +
      prob (fun L => L.Before z y ∧ E L) := by
  rw [← prob_or_of_disjoint (fun L h => LinExt.before_asymm h.1.1 h.2.1.1),
    ← prob_or_of_disjoint (fun L h => by
      rcases h.1 with h' | h'
      · exact LinExt.before_asymm (L.before_trans h.2.1 h'.1) (L.before_of_lt hS.xz)
      · exact LinExt.before_asymm h'.1.2 h.2.1)]
  refine prob_congr fun L => ⟨fun hE => ?_, fun h => ?_⟩
  · by_cases hyx : L.Before y x
    · exact Or.inl (Or.inl ⟨hyx, hE⟩)
    · by_cases hzy : L.Before z y
      · exact Or.inr ⟨hzy, hE⟩
      · exact Or.inl (Or.inr ⟨⟨(L.before_iff_not_before hS.xy).2 hyx,
          (L.before_iff_not_before hS.yz).2 hzy⟩, hE⟩)
  · rcases h with (h | h) | h
    · exact h.2
    · exact h.2
    · exact h.2

/-! ### Exchanging the upper parts of two extensions in `A` -/

theorem TripleShape.pos_le_of_not_high (L : LinExt α) (hA : InOrder3 x y z L) {w : α}
    (hw : ¬ IsHigh y z w) : (L.1 w : ℕ) ≤ L.1 y := by
  rcases hS.cover w with h | rfl | rfl | rfl | h
  · exact (L.before_of_lt h).le
  · exact hA.1.le
  · exact le_rfl
  · exact absurd (Or.inr rfl) hw
  · exact absurd (Or.inl h) hw

theorem TripleShape.pos_gt_of_high (L : LinExt α) (hA : InOrder3 x y z L) {w : α}
    (hw : IsHigh y z w) : (L.1 y : ℕ) < L.1 w := by
  rcases hw with h | rfl
  · exact L.before_of_lt h
  · exact hA.2

/-- In `A`, the position of `y` is `|L| + 1`, the same for all extensions in `A`. -/
theorem TripleShape.pos_y (L : LinExt α) (hA : InOrder3 x y z L) :
    (L.1 y : ℕ) = (univ.filter fun w => w < y).card + 1 := by
  rw [← card_before_eq L y]
  have hx : x ∉ univ.filter fun w => w < y := by
    rw [mem_filter]
    exact fun h => hS.ixy.1 h.2.le
  rw [← card_insert_of_notMem hx]
  congr 1
  ext w
  simp only [mem_filter, mem_univ, true_and, mem_insert]
  constructor
  · intro hw
    rcases hS.cover w with h | rfl | rfl | rfl | h
    · exact Or.inr h
    · exact Or.inl rfl
    · exact absurd hw (L.before_irrefl _)
    · exact absurd hw (LinExt.before_asymm hA.2)
    · exact absurd hw (LinExt.before_asymm (L.before_of_lt h))
  · rintro (rfl | h)
    · exact hA.1
    · exact L.before_of_lt h

theorem TripleShape.pos_y_eq {L₁ L₂ : LinExt α} (h₁ : InOrder3 x y z L₁)
    (h₂ : InOrder3 x y z L₂) : (L₁.1 y : ℕ) = L₂.1 y := by
  rw [hS.pos_y L₁ h₁, hS.pos_y L₂ h₂]

/-- The positions of `L₁` off `U ∪ {z}` and of `L₂` on `U ∪ {z}`. -/
noncomputable def mixFun (y z : α) (L₁ L₂ : LinExt α) (w : α) : Fin (Fintype.card α) :=
  if IsHigh y z w then L₂.1 w else L₁.1 w

omit hS in
theorem mixFun_high {L₁ L₂ : LinExt α} {w : α} (hw : IsHigh y z w) :
    mixFun y z L₁ L₂ w = L₂.1 w := by
  unfold mixFun
  rw [ite_eq_left hw]

omit hS in
theorem mixFun_low {L₁ L₂ : LinExt α} {w : α} (hw : ¬ IsHigh y z w) :
    mixFun y z L₁ L₂ w = L₁.1 w := by
  unfold mixFun
  rw [ite_eq_right hw]

theorem TripleShape.mixFun_injective {L₁ L₂ : LinExt α} (h₁ : InOrder3 x y z L₁)
    (h₂ : InOrder3 x y z L₂) : Function.Injective (mixFun y z L₁ L₂) := by
  intro w w' h
  have hy := hS.pos_y_eq h₁ h₂
  by_cases hw : IsHigh y z w <;> by_cases hw' : IsHigh y z w'
  · rw [mixFun_high hw, mixFun_high hw'] at h
    exact L₂.1.injective h
  · rw [mixFun_high hw, mixFun_low hw'] at h
    have a := hS.pos_gt_of_high L₂ h₂ hw
    have b := hS.pos_le_of_not_high L₁ h₁ hw'
    have c := congrArg Fin.val h
    omega
  · rw [mixFun_low hw, mixFun_high hw'] at h
    have a := hS.pos_le_of_not_high L₁ h₁ hw
    have b := hS.pos_gt_of_high L₂ h₂ hw'
    have c := congrArg Fin.val h
    omega
  · rw [mixFun_low hw, mixFun_low hw'] at h
    exact L₁.1.injective h

theorem TripleShape.mixFun_strictMono {L₁ L₂ : LinExt α} (h₁ : InOrder3 x y z L₁)
    (h₂ : InOrder3 x y z L₂) : StrictMono (mixFun y z L₁ L₂) := by
  intro w w' hww'
  have hy := hS.pos_y_eq h₁ h₂
  show (mixFun y z L₁ L₂ w : ℕ) < mixFun y z L₁ L₂ w'
  by_cases hw : IsHigh y z w <;> by_cases hw' : IsHigh y z w'
  · rw [mixFun_high hw, mixFun_high hw']
    exact L₂.2 hww'
  · exfalso
    rcases hS.cover w' with h | rfl | rfl | rfl | h
    · exact lt_irrefl _ ((hS.sep w' w (Or.inl h) hw).trans hww')
    · exact lt_irrefl _ ((hS.sep w' w (Or.inr rfl) hw).trans hww')
    · rcases hw with h | rfl
      · exact lt_irrefl _ (h.trans hww')
      · exact hS.iyz.2 hww'.le
    · exact hw' (Or.inr rfl)
    · exact hw' (Or.inl h)
  · rw [mixFun_low hw, mixFun_high hw']
    have a := hS.pos_le_of_not_high L₁ h₁ hw
    have b := hS.pos_gt_of_high L₂ h₂ hw'
    omega
  · rw [mixFun_low hw, mixFun_low hw']
    exact L₁.2 hww'

/-- The linear extension with the positions of `L₁` off `U ∪ {z}` and those of `L₂` on it. -/
noncomputable def TripleShape.mixExt {L₁ L₂ : LinExt α} (h₁ : InOrder3 x y z L₁)
    (h₂ : InOrder3 x y z L₂) : LinExt α :=
  ⟨Equiv.ofBijective (mixFun y z L₁ L₂)
      ((Fintype.bijective_iff_injective_and_card _).2
        ⟨hS.mixFun_injective h₁ h₂, (Fintype.card_fin _).symm⟩),
    hS.mixFun_strictMono h₁ h₂⟩

theorem TripleShape.mixExt_apply {L₁ L₂ : LinExt α} (h₁ : InOrder3 x y z L₁)
    (h₂ : InOrder3 x y z L₂) (w : α) : (hS.mixExt h₁ h₂).1 w = mixFun y z L₁ L₂ w :=
  rfl

theorem TripleShape.mixExt_mem {L₁ L₂ : LinExt α} (h₁ : InOrder3 x y z L₁)
    (h₂ : InOrder3 x y z L₂) : InOrder3 x y z (hS.mixExt h₁ h₂) := by
  have hxl : ¬ IsHigh y z x := fun h => h.elim (fun h' => hS.ixy.2 h'.le) hS.xz'
  have hyl : ¬ IsHigh y z y := fun h => h.elim (lt_irrefl y) hS.yz
  have hzh : IsHigh y z z := Or.inr rfl
  have hy := hS.pos_y_eq h₁ h₂
  have hz := hS.pos_gt_of_high L₂ h₂ hzh
  constructor
  · show ((hS.mixExt h₁ h₂).1 x : ℕ) < (hS.mixExt h₁ h₂).1 y
    rw [hS.mixExt_apply, hS.mixExt_apply, mixFun_low hxl, mixFun_low hyl]
    exact h₁.1
  · show ((hS.mixExt h₁ h₂).1 y : ℕ) < (hS.mixExt h₁ h₂).1 z
    rw [hS.mixExt_apply, hS.mixExt_apply, mixFun_low hyl, mixFun_high hzh]
    omega

theorem TripleShape.mixExt_xLast {L₁ L₂ : LinExt α} (h₁ : InOrder3 x y z L₁)
    (h₂ : InOrder3 x y z L₂) : XLast x y (hS.mixExt h₁ h₂) ↔ XLast x y L₁ := by
  have hxl : ¬ IsHigh y z x := fun h => h.elim (fun h' => hS.ixy.2 h'.le) hS.xz'
  refine forall₂_congr fun w hw => ?_
  have hwl : ¬ IsHigh y z w := fun h => h.elim (fun h' => lt_asymm hw h') (hS.ne_z_of_lt hw)
  show ((hS.mixExt h₁ h₂).1 w : ℕ) < (hS.mixExt h₁ h₂).1 x ↔ (L₁.1 w : ℕ) < L₁.1 x
  rw [hS.mixExt_apply, hS.mixExt_apply, mixFun_low hwl, mixFun_low hxl]

theorem TripleShape.mixExt_zFirst {L₁ L₂ : LinExt α} (h₁ : InOrder3 x y z L₁)
    (h₂ : InOrder3 x y z L₂) : ZFirst y z (hS.mixExt h₁ h₂) ↔ ZFirst y z L₂ := by
  refine forall₂_congr fun w hw => ?_
  show ((hS.mixExt h₁ h₂).1 z : ℕ) < (hS.mixExt h₁ h₂).1 w ↔ (L₂.1 z : ℕ) < L₂.1 w
  rw [hS.mixExt_apply, hS.mixExt_apply, mixFun_high (Or.inr rfl), mixFun_high (Or.inl hw)]

theorem TripleShape.mixExt_mixExt {L₁ L₂ : LinExt α} (h₁ : InOrder3 x y z L₁)
    (h₂ : InOrder3 x y z L₂) :
    hS.mixExt (hS.mixExt_mem h₁ h₂) (hS.mixExt_mem h₂ h₁) = L₁ := by
  refine LinExt.ext fun w => ?_
  rw [hS.mixExt_apply]
  by_cases hw : IsHigh y z w
  · rw [mixFun_high hw, hS.mixExt_apply, mixFun_high hw]
  · rw [mixFun_low hw, hS.mixExt_apply, mixFun_low hw]

/-- **Independence in `A`**: `P[A ∩ XLast ∩ ZFirst] P[A] = P[A ∩ XLast] P[A ∩ ZFirst]`. -/
theorem TripleShape.prob_independent :
    prob (fun L => InOrder3 x y z L ∧ XLast x y L ∧ ZFirst y z L) * prob (InOrder3 x y z) =
      prob (fun L => InOrder3 x y z L ∧ XLast x y L) *
        prob (fun L => InOrder3 x y z L ∧ ZFirst y z L) := by
  have e : {L : LinExt α // InOrder3 x y z L ∧ XLast x y L ∧ ZFirst y z L} ×
        {L : LinExt α // InOrder3 x y z L} ≃
      {L : LinExt α // InOrder3 x y z L ∧ XLast x y L} ×
        {L : LinExt α // InOrder3 x y z L ∧ ZFirst y z L} :=
    { toFun := fun p =>
        (⟨hS.mixExt p.1.2.1 p.2.2, hS.mixExt_mem _ _, (hS.mixExt_xLast _ _).2 p.1.2.2.1⟩,
          ⟨hS.mixExt p.2.2 p.1.2.1, hS.mixExt_mem _ _, (hS.mixExt_zFirst _ _).2 p.1.2.2.2⟩)
      invFun := fun p =>
        (⟨hS.mixExt p.1.2.1 p.2.2.1, hS.mixExt_mem _ _, (hS.mixExt_xLast _ _).2 p.1.2.2,
            (hS.mixExt_zFirst _ _).2 p.2.2.2⟩,
          ⟨hS.mixExt p.2.2.1 p.1.2.1, hS.mixExt_mem _ _⟩)
      left_inv := fun p => by
        obtain ⟨⟨L₁, h₁⟩, ⟨L₂, h₂⟩⟩ := p
        exact Prod.ext (Subtype.ext (hS.mixExt_mixExt h₁.1 h₂))
          (Subtype.ext (hS.mixExt_mixExt h₂ h₁.1))
      right_inv := fun p => by
        obtain ⟨⟨L₁, h₁⟩, ⟨L₂, h₂⟩⟩ := p
        exact Prod.ext (Subtype.ext (hS.mixExt_mixExt h₁.1 h₂.1))
          (Subtype.ext (hS.mixExt_mixExt h₂.1 h₁.1)) }
  have hc := Nat.card_congr e
  rw [Nat.card_prod, Nat.card_prod] at hc
  unfold prob
  rw [div_mul_div_comm, div_mul_div_comm]
  congr 1
  exact_mod_cast hc

/-! ### The probabilities `p`, `p'` and `P[A ∩ XLast ∩ ZFirst]` -/

theorem TripleShape.prob_B_eq :
    prob (fun L => L.Before y x) = prob (fun L => InOrder3 x y z L ∧ XLast x y L) := by
  simpa only [and_true] using hS.prob_swap_xy (fun _ => True) (fun _ _ _ _ => trivial)

theorem TripleShape.prob_C_eq :
    prob (fun L => L.Before z y) = prob (fun L => InOrder3 x y z L ∧ ZFirst y z L) := by
  simpa only [and_true] using hS.prob_swap_yz (fun _ => True) (fun _ _ _ _ => trivial)

theorem TripleShape.prob_BZ_eq :
    prob (fun L => L.Before y x ∧ ZFirst y z L) =
      prob (fun L => InOrder3 x y z L ∧ XLast x y L ∧ ZFirst y z L) := by
  rw [hS.prob_swap_xy _ hS.zFirst_stable]
  exact prob_congr fun L => and_assoc

theorem TripleShape.prob_CX_eq :
    prob (fun L => L.Before z y ∧ XLast x y L) =
      prob (fun L => InOrder3 x y z L ∧ XLast x y L ∧ ZFirst y z L) := by
  rw [hS.prob_swap_yz _ hS.xLast_stable]
  exact prob_congr fun L => ⟨fun h => ⟨h.1.1, h.2, h.1.2⟩, fun h => ⟨⟨h.1, h.2.2⟩, h.2.1⟩⟩

/-- `P[XLast] = 2p + t` with `t = P[A ∩ XLast ∩ ZFirst]`. -/
theorem TripleShape.prob_xLast :
    prob (XLast x y) = 2 * prob (fun L => L.Before y x) +
      prob (fun L => InOrder3 x y z L ∧ XLast x y L ∧ ZFirst y z L) := by
  rw [hS.prob_split (XLast x y), ← hS.prob_CX_eq, ← hS.prob_B_eq]
  have : prob (fun L => L.Before y x ∧ XLast x y L) = prob (fun L => L.Before y x) :=
    prob_congr fun L => ⟨fun h => h.1, fun h => ⟨h, fun w hw => L.before_trans
      (L.before_of_lt hw) h⟩⟩
  rw [this]
  ring

/-- `P[ZFirst] = 2p' + t` with `t = P[A ∩ XLast ∩ ZFirst]`. -/
theorem TripleShape.prob_zFirst :
    prob (ZFirst y z) = 2 * prob (fun L => L.Before z y) +
      prob (fun L => InOrder3 x y z L ∧ XLast x y L ∧ ZFirst y z L) := by
  rw [hS.prob_split (ZFirst y z), ← hS.prob_BZ_eq, ← hS.prob_C_eq]
  have : prob (fun L => L.Before z y ∧ ZFirst y z L) = prob (fun L => L.Before z y) :=
    prob_congr fun L => ⟨fun h => h.1, fun h => ⟨h, fun w hw => L.before_trans h
      (L.before_of_lt hw)⟩⟩
  rw [this]
  ring

theorem TripleShape.prob_A :
    prob (InOrder3 x y z) = 1 - prob (fun L => L.Before y x) - prob (fun L => L.Before z y) := by
  have h := hS.prob_split (fun _ => True)
  simp only [and_true] at h
  rw [prob_of_forall (E := fun _ => True) (fun _ => trivial)] at h
  linarith

/-- `t (1 - p - p') = p p'`. -/
theorem TripleShape.prob_t :
    prob (fun L => InOrder3 x y z L ∧ XLast x y L ∧ ZFirst y z L) *
        (1 - prob (fun L => L.Before y x) - prob (fun L => L.Before z y)) =
      prob (fun L => L.Before y x) * prob (fun L => L.Before z y) := by
  rw [← hS.prob_A, hS.prob_independent, ← hS.prob_B_eq, ← hS.prob_C_eq]

/-! ### `α` and `β` -/

omit hS in
/-- The union bound. -/
theorem prob_exists_le_sum {ι : Type*} (s : Finset ι) (E : ι → LinExt α → Prop) :
    prob (fun L => ∃ i ∈ s, E i L) ≤ ∑ i ∈ s, prob (E i) := by
  rw [← expect_ind]
  simp_rw [← expect_ind]
  rw [← expect_sum]
  refine expect_mono fun L => ?_
  by_cases h : ∃ i ∈ s, E i L
  · obtain ⟨i, hi, hE⟩ := h
    rw [ind_of ⟨i, hi, hE⟩]
    calc (1 : ℝ) = ind (E i) L := (ind_of hE).symm
      _ ≤ ∑ j ∈ s, ind (E j) L :=
        Finset.single_le_sum (f := fun j => ind (E j) L) (fun j _ => ind_nonneg _ _) hi
  · rw [ind_of_not h]
    exact Finset.sum_nonneg fun j _ => ind_nonneg _ _

/-- `α = E|{w ∈ L : f(x) < f(w)}| ≥ (1 - p)(1 - r)`, in the form `α ≥ 1 - 2p - t`. -/
theorem TripleShape.alpha_ge :
    1 - 2 * prob (fun L => L.Before y x) -
        prob (fun L => InOrder3 x y z L ∧ XLast x y L ∧ ZFirst y z L) ≤
      ∑ w ∈ univ.filter (fun w => w < y), prob (fun L : LinExt α => L.Before x w) := by
  have h1 := prob_exists_le_sum (univ.filter fun w => w < y)
    (fun w (L : LinExt α) => L.Before x w)
  have h2 : prob (fun L : LinExt α => ∃ w ∈ univ.filter (fun w => w < y), L.Before x w) =
      1 - prob (XLast x y) := by
    rw [← prob_add_prob_not (XLast x y)]
    ring_nf
    refine prob_congr fun L => ⟨fun ⟨w, hw, hxw⟩ hX => ?_, fun hX => ?_⟩
    · rw [mem_filter] at hw
      exact LinExt.before_asymm hxw (hX w hw.2)
    · obtain ⟨w, hw⟩ := not_forall.mp hX
      obtain ⟨hw, hnb⟩ := not_imp.mp hw
      refine ⟨w, mem_filter.2 ⟨mem_univ _, hw⟩, ?_⟩
      exact (L.before_iff_not_before (hS.ne_x_of_lt hw).symm).2 hnb
  rw [h2, hS.prob_xLast] at h1
  linarith

/-- `β = E|{w ∈ U : f(w) < f(z)}| ≥ (1 - p')(1 - s)`, in the form `β ≥ 1 - 2p' - t`. -/
theorem TripleShape.beta_ge :
    1 - 2 * prob (fun L => L.Before z y) -
        prob (fun L => InOrder3 x y z L ∧ XLast x y L ∧ ZFirst y z L) ≤
      ∑ w ∈ univ.filter (fun w => y < w), prob (fun L : LinExt α => L.Before w z) := by
  have h1 := prob_exists_le_sum (univ.filter fun w => y < w)
    (fun w (L : LinExt α) => L.Before w z)
  have h2 : prob (fun L : LinExt α => ∃ w ∈ univ.filter (fun w => y < w), L.Before w z) =
      1 - prob (ZFirst y z) := by
    rw [← prob_add_prob_not (ZFirst y z)]
    ring_nf
    refine prob_congr fun L => ⟨fun ⟨w, hw, hwz⟩ hZ => ?_, fun hZ => ?_⟩
    · rw [mem_filter] at hw
      exact LinExt.before_asymm hwz (hZ w hw.2)
    · obtain ⟨w, hw⟩ := not_forall.mp hZ
      obtain ⟨hw, hnb⟩ := not_imp.mp hw
      refine ⟨w, mem_filter.2 ⟨mem_univ _, hw⟩, ?_⟩
      exact (L.before_iff_not_before (hS.ne_z_of_gt hw)).2 hnb
  rw [h2, hS.prob_zFirst] at h1
  linarith

/-! ### Heights of `x` and `z` -/

/-- `h(x) = m + p - α` with `m = |L| + 1` (ACPP v2, proof of Lemma 4.2). -/
theorem TripleShape.height_x :
    height x = (univ.filter fun w => w < y).card + 1 + prob (fun L => L.Before y x) -
      ∑ w ∈ univ.filter (fun w => w < y), prob (fun L : LinExt α => L.Before x w) := by
  have hpt : ∀ w, (prob fun L : LinExt α => L.Before w x) =
      (if w < y then 1 - prob (fun L : LinExt α => L.Before x w) else 0) +
        (if w = y then prob (fun L : LinExt α => L.Before y x) else 0) := by
    intro w
    rcases hS.cover w with h | rfl | rfl | rfl | h
    · rw [ite_eq_left h, ite_eq_right h.ne, add_zero]
      have := prob_before_add (α := α) (hS.ne_x_of_lt h)
      linarith
    · rw [ite_eq_right (fun h => hS.ixy.1 h.le), ite_eq_right hS.xy, add_zero]
      exact prob_eq_zero_of_forall_not fun L => L.before_irrefl _
    · rw [ite_eq_right (lt_irrefl _), ite_eq_left rfl, zero_add]
    · rw [ite_eq_right (fun h => hS.iyz.2 h.le), ite_eq_right hS.yz.symm, add_zero]
      exact prob_eq_zero_of_forall_not fun L h => LinExt.before_asymm h (L.before_of_lt hS.xz)
    · rw [ite_eq_right (lt_asymm h), ite_eq_right h.ne', add_zero]
      exact prob_eq_zero_of_forall_not fun L h' =>
        LinExt.before_asymm h' (L.before_of_lt (hS.x_lt h))
  rw [height_eq_one_add_expBefore]
  unfold expBefore
  rw [Finset.sum_congr rfl fun w _ => hpt w, Finset.sum_add_distrib, ← Finset.sum_filter,
    Finset.sum_ite_eq', ite_eq_left (mem_univ _), Finset.sum_sub_distrib, Finset.sum_const,
    nsmul_eq_mul, mul_one]
  ring

/-- `h(z) = m + 2 + β - p'` with `m = |L| + 1` (ACPP v2, proof of Lemma 4.2). -/
theorem TripleShape.height_z :
    height z = (univ.filter fun w => w < y).card + 3 - prob (fun L => L.Before z y) +
      ∑ w ∈ univ.filter (fun w => y < w), prob (fun L : LinExt α => L.Before w z) := by
  have hpt : ∀ w, (prob fun L : LinExt α => L.Before w z) =
      (if w < y then 1 else 0) + (if w = x then 1 else 0) +
        (if w = y then 1 - prob (fun L : LinExt α => L.Before z y) else 0) +
        (if y < w then prob (fun L : LinExt α => L.Before w z) else 0) := by
    intro w
    rcases hS.cover w with h | rfl | rfl | rfl | h
    · rw [ite_eq_left h, ite_eq_right (hS.ne_x_of_lt h), ite_eq_right h.ne,
        ite_eq_right (lt_asymm h)]
      rw [prob_of_forall fun L => L.before_of_lt (hS.lt_z h)]
      ring
    · rw [ite_eq_right (fun h => hS.ixy.1 h.le), ite_eq_left rfl, ite_eq_right hS.xy,
        ite_eq_right (fun h => hS.ixy.2 h.le)]
      rw [prob_of_forall fun L => L.before_of_lt hS.xz]
      ring
    · rw [ite_eq_right (lt_irrefl _), ite_eq_right hS.xy.symm, ite_eq_left rfl,
        ite_eq_right (lt_irrefl _)]
      have := prob_before_add (α := α) hS.yz
      linarith
    · rw [ite_eq_right (fun h => hS.iyz.2 h.le), ite_eq_right hS.xz'.symm,
        ite_eq_right hS.yz.symm, ite_eq_right (fun h => hS.iyz.1 h.le)]
      rw [prob_eq_zero_of_forall_not fun L => L.before_irrefl _]
      ring
    · rw [ite_eq_right (lt_asymm h), ite_eq_right (hS.ne_x_of_gt h), ite_eq_right h.ne',
        ite_eq_left h]
      ring
  rw [height_eq_one_add_expBefore]
  unfold expBefore
  rw [Finset.sum_congr rfl fun w _ => hpt w, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq', ite_eq_left (mem_univ _),
    ite_eq_left (mem_univ _), ← Finset.sum_filter, ← Finset.sum_filter, Finset.sum_const,
    nsmul_eq_mul, mul_one]
  ring

end Shape

/-! ### Claims 4.3 and 4.4 -/

/-- `V(t) = (1 - t)(1 - 3t)/(1 - 2t)` (ACPP v2, §4.2). -/
noncomputable def Vfun (t : ℝ) : ℝ :=
  (1 - t) * (1 - 3 * t) / (1 - 2 * t)

/-- The algebra of Claim 4.3: from `t (1 - p - p') = p p'` and `p, p' ≤ a < 1/3`,
`1 - 2p - t ≥ V(a)`. -/
theorem vfun_le {p p' a t : ℝ} (hp : 0 ≤ p) (hpa : p ≤ a) (hp'a : p' ≤ a)
    (ha : a < 1 / 3) (ht : t * (1 - p - p') = p * p') : Vfun a ≤ 1 - 2 * p - t := by
  have hD : 0 < 1 - p - p' := by linarith
  have h2a : 0 < 1 - 2 * a := by linarith
  have hD' : 1 - p - p' ≠ 0 := hD.ne'
  have h2a' : 1 - 2 * a ≠ 0 := h2a.ne'
  have ht' : t = p * p' / (1 - p - p') := by
    field_simp
    linarith
  have e1 : 1 - 2 * p - t = (1 - p) * (1 - p / (1 - p - p')) := by
    rw [ht']
    field_simp
    ring
  have e2 : Vfun a = (1 - a) * (1 - a / (1 - 2 * a)) := by
    unfold Vfun
    rw [one_sub_div h2a', mul_div_assoc']
    congr 1
    ring
  have h1 : p / (1 - p - p') ≤ a / (1 - 2 * a) := by
    rw [div_le_div_iff₀ hD h2a]
    nlinarith
  have h3 : 0 ≤ 1 - a / (1 - 2 * a) := by
    rw [sub_nonneg, div_le_one h2a]
    linarith
  rw [e1, e2]
  exact mul_le_mul (by linarith) (by linarith) h3 (by linarith)

/-- **Claim 4.4**: if `V(a) ≤ a` and `a < 1/3`, then `0 ≤ a - V(a) ≤ 6 (a - C_BFT)`. -/
theorem claim44 {a : ℝ} (ha : a < 1 / 3) (hV : Vfun a ≤ a) : a - Vfun a ≤ 6 * (a - c0) := by
  have h2a : 0 < 1 - 2 * a := by linarith
  have hc0 : 5 * c0 ^ 2 - 5 * c0 + 1 = 0 := by
    unfold c0
    have := sqrt5_sq
    nlinarith
  have hc0lo := c0_gt
  have hc0hi := c0_lt
  unfold Vfun at hV ⊢
  rw [div_le_iff₀ h2a] at hV
  -- `5a - 5a² - 1 ≥ 0`, so `a ≥ C_BFT`
  have hq : 0 ≤ 5 * a - 5 * a ^ 2 - 1 := by nlinarith
  have hfac : 5 * a - 5 * a ^ 2 - 1 = 5 * (a - c0) * (1 - c0 - a) := by nlinarith
  have hac : 0 ≤ a - c0 := by
    by_contra h
    replace h := not_le.mp h
    have : 5 * (a - c0) * (1 - c0 - a) < 0 := by
      have : 0 < 1 - c0 - a := by linarith
      nlinarith
    linarith
  rw [sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ h2a]
  -- `(1 - a)(1 - 3a) - (6C - 5a)(1 - 2a) = 7(a - C)(1/3 - a) + (5C - 4/3)(a - C) + (5C² - 5C + 1)`
  nlinarith [mul_nonneg hac (sub_nonneg.mpr ha.le),
    mul_nonneg (show (0 : ℝ) ≤ 5 * c0 - 4 / 3 by linarith) hac]

/-- **Claims 4.3 and 4.4 combined**: if `V(a) - a ≤ d₂ ≤ d₁ ≤ a - V(a)` and `a < 1/3`, then
`max{|d₁|, |d₂|} ≤ 6 (a - C_BFT)`. -/
theorem claims43_44 {a d₁ d₂ : ℝ} (ha : a < 1 / 3) (h1 : Vfun a - a ≤ d₂) (h12 : d₂ ≤ d₁)
    (h2 : d₁ ≤ a - Vfun a) : max |d₁| |d₂| ≤ 6 * (a - c0) := by
  have hV : Vfun a ≤ a := by linarith
  have h44 := claim44 ha hV
  refine max_le (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩)


/-! ### Lemma 4.2 -/

section Lemma42

variable {α : Type} [PartialOrder α] [Fintype α]

/-- In the height order `v`, with `(x, y, z) = (v_k, v_{k+1}, v_{k+2})`, the elements below `y`
are exactly `v_0, …, v_{k-1}` (ACPP v2, proof of Lemma 4.2: "every element of `L` occurs before
`x` in that order, and every element of `U` occurs after `z`"). -/
theorem TripleShape.lt_y_iff {x y z : α} (hS : TripleShape x y z) (v : Fin (Fintype.card α) ≃ α)
    (hmono : Monotone fun i => height (v i)) {k : ℕ} (hk : k + 2 < Fintype.card α)
    (hx : v ⟨k, by omega⟩ = x) (hy : v ⟨k + 1, by omega⟩ = y) (hz : v ⟨k + 2, hk⟩ = z)
    (w : α) : w < y ↔ ((v.symm w : Fin (Fintype.card α)) : ℕ) < k := by
  have hw : v (v.symm w) = w := v.apply_symm_apply w
  have hidx : ∀ (j : ℕ) (hj : j < Fintype.card α), v ⟨j, hj⟩ = w →
      ((v.symm w : Fin (Fintype.card α)) : ℕ) = j := fun j hj h => by
    rw [← h, Equiv.symm_apply_apply]
  have hle : ∀ (j : ℕ) (hj : j < Fintype.card α), j ≤ ((v.symm w : Fin (Fintype.card α)) : ℕ) →
      height (v ⟨j, hj⟩) ≤ height w := fun j hj h => by
    have := hmono (show (⟨j, hj⟩ : Fin (Fintype.card α)) ≤ v.symm w from h)
    simpa only [hw] using this
  have hge : ∀ (j : ℕ) (hj : j < Fintype.card α), ((v.symm w : Fin (Fintype.card α)) : ℕ) ≤ j →
      height w ≤ height (v ⟨j, hj⟩) := fun j hj h => by
    have := hmono (show v.symm w ≤ (⟨j, hj⟩ : Fin (Fintype.card α)) from h)
    simpa only [hw] using this
  constructor
  · intro hwy
    by_contra hnot
    have hki : k ≤ ((v.symm w : Fin (Fintype.card α)) : ℕ) := not_lt.mp hnot
    rcases Nat.eq_or_lt_of_le hki with h | h
    · have hwx : w = x := by
        rw [← hw, ← hx]
        exact congrArg v (Fin.ext h.symm)
      exact hS.ixy.1 (hwx ▸ hwy.le)
    · have h1 := hle (k + 1) (by omega) (by omega)
      rw [hy] at h1
      exact absurd (height_lt_of_lt hwy) (not_lt.mpr h1)
  · intro hi
    rcases hS.cover w with h | h | h | h | h
    · exact h
    · exact absurd (hidx k (by omega) (hx.trans h.symm)) (by omega)
    · exact absurd (hidx (k + 1) (by omega) (hy.trans h.symm)) (by omega)
    · exact absurd (hidx (k + 2) hk (hz.trans h.symm)) (by omega)
    · have h1 := hge (k + 1) (by omega) (by omega)
      rw [hy] at h1
      exact absurd (height_lt_of_lt h) (not_lt.mpr h1)

/-- `|L| = k`: ACPP's `m = |L| + 1` is the index of `x` (ACPP v2, proof of Lemma 4.2:
"Thus `x = v_m`, `y = v_{m+1}`, and `z = v_{m+2}`"). -/
theorem TripleShape.card_lt_y {x y z : α} (hS : TripleShape x y z)
    (v : Fin (Fintype.card α) ≃ α) (hmono : Monotone fun i => height (v i)) {k : ℕ}
    (hk : k + 2 < Fintype.card α) (hx : v ⟨k, by omega⟩ = x) (hy : v ⟨k + 1, by omega⟩ = y)
    (hz : v ⟨k + 2, hk⟩ = z) : (univ.filter fun w => w < y).card = k := by
  have hmap : (univ.filter fun w => w < y).map v.symm.toEmbedding =
      Iio (⟨k, by omega⟩ : Fin (Fintype.card α)) := by
    ext i
    rw [mem_map, mem_Iio]
    constructor
    · rintro ⟨w, hw, rfl⟩
      show ((v.symm w : Fin (Fintype.card α)) : ℕ) < k
      exact (hS.lt_y_iff v hmono hk hx hy hz w).1 (mem_filter.mp hw).2
    · intro hi
      refine ⟨v i, mem_filter.mpr ⟨mem_univ _, (hS.lt_y_iff v hmono hk hx hy hz (v i)).2 ?_⟩,
        by simp⟩
      rw [Equiv.symm_apply_apply]
      exact hi
  rw [← card_map, hmap, Fin.card_Iio]

/-- The core of ACPP v2, Lemma 4.2: for a triple with the structure of Lemma 3.2 at positions
`k, k+1, k+2` of the height order, `max{δ(P; x, y), δ(P; y, z)} ≥ C_BFT + max{|d_k|, |d_{k+2}|}/6`,
given Lemma 2.1 and `δ(P) < 1/3`. -/
theorem TripleShape.lemma42_core (hKL : KahnLinial) {x y z : α} (hS : TripleShape x y z)
    (hT : IsBFTTriple x y z) (hbal : balance α < 1 / 3) (v : Fin (Fintype.card α) ≃ α)
    (hmono : Monotone fun i => height (v i)) {k : ℕ} (hk : k + 2 < Fintype.card α)
    (hx : v ⟨k, by omega⟩ = x) (hy : v ⟨k + 1, by omega⟩ = y) (hz : v ⟨k + 2, hk⟩ = z) :
    c0 + max |disp v ⟨k, by omega⟩| |disp v ⟨k + 2, hk⟩| / 6 ≤
      max (pairBalance x y) (pairBalance y z) := by
  obtain ⟨hxy, -, hyz, -, hhxy, hhyz, hhxz⟩ := hT
  -- Corollary 2.2: `δ(P; x, y) = p` and `δ(P; y, z) = p'`
  have hexp : balance α < Real.exp (-1) := hbal.trans one_third_lt_exp
  have hpb1 := acppCorollary22 hKL α hexp x y hxy hhxy
  have hpb2 := acppCorollary22 hKL α hexp y z hyz hhyz
  have hp0 := prob_nonneg fun L : LinExt α => L.Before y x
  have hp'0 := prob_nonneg fun L : LinExt α => L.Before z y
  -- `a = max{p, p'} < 1/3`
  have ha3 : max (prob fun L : LinExt α => L.Before y x) (prob fun L : LinExt α => L.Before z y)
      < 1 / 3 := by
    rw [← hpb1, ← hpb2]
    exact (max_le (pairBalance_le_balance hxy) (pairBalance_le_balance hyz)).trans_lt hbal
  -- (4.2): `d_m = p - α` and `d_{m+2} = β - p'`
  have hcard := hS.card_lt_y v hmono hk hx hy hz
  have hdk : disp v ⟨k, by omega⟩ = prob (fun L : LinExt α => L.Before y x) -
      ∑ w ∈ univ.filter (fun w => w < y), prob (fun L : LinExt α => L.Before x w) := by
    show height (v ⟨k, by omega⟩) - ((k : ℝ) + 1) = _
    rw [hx, hS.height_x, hcard]
    ring
  have hdk2 : disp v ⟨k + 2, hk⟩ =
      ∑ w ∈ univ.filter (fun w => y < w), prob (fun L : LinExt α => L.Before w z) -
        prob (fun L : LinExt α => L.Before z y) := by
    show height (v ⟨k + 2, hk⟩) - (((k + 2 : ℕ) : ℝ) + 1) = _
    rw [hz, hS.height_z, hcard]
    push_cast
    ring
  -- (4.3): `d_{m+2} ≤ d_m`
  have h43 : disp v ⟨k + 2, hk⟩ ≤ disp v ⟨k, by omega⟩ := by
    show height (v ⟨k + 2, hk⟩) - (((k + 2 : ℕ) : ℝ) + 1) ≤ height (v ⟨k, by omega⟩) - ((k : ℝ) + 1)
    rw [hx, hz]
    push_cast
    linarith
  -- Claim 4.3: `V(a) - a ≤ d_{m+2} ≤ d_m ≤ a - V(a)`
  have hα := hS.alpha_ge
  have hβ := hS.beta_ge
  have ht := hS.prob_t
  have hV1 := vfun_le hp0 (le_max_left _ _) (le_max_right _ _) ha3 ht
  have hV2 := vfun_le (t := prob fun L : LinExt α => InOrder3 x y z L ∧ XLast x y L ∧ ZFirst y z L)
    hp'0 (le_max_right _ _) (le_max_left _ _) ha3 (by linear_combination ht)
  have hpa := le_max_left (prob fun L : LinExt α => L.Before y x)
    (prob fun L : LinExt α => L.Before z y)
  have hp'a := le_max_right (prob fun L : LinExt α => L.Before y x)
    (prob fun L : LinExt α => L.Before z y)
  -- Claim 4.4
  have hfin := claims43_44 ha3 (d₁ := disp v ⟨k, by omega⟩) (d₂ := disp v ⟨k + 2, hk⟩)
    (by rw [hdk2]; linarith) h43 (by rw [hdk]; linarith)
  rw [hpb1, hpb2]
  linarith

end Lemma42

/-- **ACPP v2, Lemma 4.2** with `η_D` and `q₃` replaced by parameters `η`, `q` as in
`bft_structure`. -/
theorem lemma42_param (hKL : KahnLinial) (hAB : BFTCasesAB) (hBFT : BFTCaseDIneq)
    (h23 : ACPPLemma23) {α : Type} [PartialOrder α] [Fintype α] {q η : ℝ}
    (hq : ∀ a b c : α, (∃ L : LinExt α, L.Before a b ∧ L.Before b c) →
      q ≤ prob fun L : LinExt α => L.Before a b ∧ L.Before b c)
    (hη : c0 + η < 67 / 242) (hηq : (5 + 3 * Real.sqrt 5) * η < q)
    (hbal : balance α ≤ c0 + η) (v : Fin (Fintype.card α) ≃ α)
    (hmono : Monotone fun i => height (v i)) (k : ℕ) (hk : k + 2 < Fintype.card α)
    (hT : IsBFTTriple (v ⟨k, by omega⟩) (v ⟨k + 1, by omega⟩) (v ⟨k + 2, hk⟩))
    (hM : max |disp v ⟨k, by omega⟩| |disp v ⟨k + 2, hk⟩| = maxDisp v) :
    c0 + maxDisp v / 6 ≤
      max (pairBalance (v ⟨k, by omega⟩) (v ⟨k + 1, by omega⟩))
        (pairBalance (v ⟨k + 1, by omega⟩) (v ⟨k + 2, hk⟩)) := by
  obtain ⟨hD, -, -, -, -, h35, h36⟩ := bft_structure hKL hAB hBFT h23 hq hη hηq hbal hT
  have hS : TripleShape (v ⟨k, by omega⟩) (v ⟨k + 1, by omega⟩) (v ⟨k + 2, hk⟩) :=
    ⟨hD, h35, h36⟩
  have h13 : balance α < 1 / 3 := by linarith
  have := hS.lemma42_core hKL hT h13 v hmono hk rfl rfl rfl
  rwa [hM] at this

/-- **ACPP v2, Lemma 4.2**, as stated, from the cited inputs and Lemma 2.3. -/
theorem acppLemma42 (h : CitedInputs) (h23 : ACPPLemma23) : ACPPLemma42 := by
  obtain ⟨hKL, hAB, hBFT⟩ := h
  intro D hD α _ _ hthin hbal v hmono k hk hT hM
  exact lemma42_param hKL hAB hBFT h23 (q3_le_chain3 hD hthin) (c0_add_etaD_lt D hD)
    (mul_etaD_lt_q3 D) hbal v hmono k hk hT hM

end PosetSharedMiddle
