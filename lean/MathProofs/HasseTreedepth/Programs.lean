import MathProofs.HasseTreedepth.Parameterized

/-!
# Polynomial-time programs, pointwise

The closure lemmas of `PTS` in pointwise form: each one builds `fun a => op (f a) (g a)` from
`PTS` facts about `f` and `g`, for an operation `op` of the cost model or one derived from it:
projections and pairs, arithmetic, comparisons, Boolean connectives and branching, and the list
operations `map`, `filter`, `flatMap`, `++`, `×ˢ`, `length`, `sum`, `getD` and `List.range`, and
powers with a constant exponent.

The tactic `pts` proves `PTS M F` for an explicit `F` written with these operations, by applying
the lemmas along the syntax of `F`. Functions are written with Boolean connectives and `bif`, so
that no decidability instance has to be matched. Other files add closure lemmas for their own
functions through the extension point `pts_ext`, so that `pts` does not unfold them.
-/

namespace HasseTreedepth

namespace Param

namespace PTS

variable {M : CostModel} {α β γ δ : Type} [Code α] [Code β] [Code γ] [Code δ]

theorem fst' {f : α → β × γ} (h : PTS M f) : PTS M fun a => (f a).1 := h.comp fst

theorem snd' {f : α → β × γ} (h : PTS M f) : PTS M fun a => (f a).2 := h.comp snd

theorem sub {f g : α → ℕ} (hf : PTS M f) (hg : PTS M g) : PTS M fun a => f a - g a :=
  (arith₂ Op.sub hf hg).of_eq fun _ => rfl

theorem div {f g : α → ℕ} (hf : PTS M f) (hg : PTS M g) : PTS M fun a => f a / g a :=
  (arith₂ Op.div hf hg).of_eq fun _ => rfl

theorem mod {f g : α → ℕ} (hf : PTS M f) (hg : PTS M g) : PTS M fun a => f a % g a :=
  (arith₂ Op.mod hf hg).of_eq fun _ => rfl

theorem pow' {f : α → ℕ} (hf : PTS M f) (e : ℕ) : PTS M fun a => f a ^ e := by
  induction e with
  | zero => exact (const 1).of_eq fun _ => pow_zero _
  | succ e ih => exact (mul ih hf).of_eq fun _ => pow_succ _ _

theorem eq' {f g : α → ℕ} (hf : PTS M f) (hg : PTS M g) : PTS M fun a => decide (f a = g a) :=
  of_bool (beq hf hg)

theorem lt' {f g : α → ℕ} (hf : PTS M f) (hg : PTS M g) : PTS M fun a => decide (f a < g a) :=
  of_bool (lt hf hg)

theorem le' {f g : α → ℕ} (hf : PTS M f) (hg : PTS M g) : PTS M fun a => decide (f a ≤ g a) :=
  of_bool (le hf hg)

theorem and' {p q : α → Bool} (hp : PTS M p) (hq : PTS M q) : PTS M fun a => p a && q a :=
  of_bool (PT.and hp.1 hq.1)

theorem or' {p q : α → Bool} (hp : PTS M p) (hq : PTS M q) : PTS M fun a => p a || q a :=
  of_bool (PT.or hp.1 hq.1)

theorem not' {p : α → Bool} (hp : PTS M p) : PTS M fun a => !p a := of_bool (PT.not hp.1)

theorem cond' {c : α → Bool} {f g : α → β} (hc : PTS M c) (hf : PTS M f) (hg : PTS M g) :
    PTS M fun a => bif c a then f a else g a :=
  branch hc.1 hf hg

theorem map₂ {L : α → List β} {F : α → β → γ} (hL : PTS M L)
    (hF : PTS M fun q : α × β => F q.1 q.2) : PTS M fun a => (L a).map (F a) :=
  ((ident.pair hL).comp (map hF)).of_eq fun _ => rfl

theorem filter₂ {L : α → List β} {P : α → β → Bool} (hL : PTS M L)
    (hP : PTS M fun q : α × β => P q.1 q.2) : PTS M fun a => (L a).filter (P a) :=
  ((ident.pair hL).comp (filter hP.1)).of_eq fun _ => rfl

theorem flatMap₂ {L : α → List β} {F : α → β → List γ} (hL : PTS M L)
    (hF : PTS M fun q : α × β => F q.1 q.2) : PTS M fun a => (L a).flatMap (F a) :=
  ((ident.pair hL).comp (flatMap hF)).of_eq fun _ => rfl

theorem length' {L : α → List β} (hL : PTS M L) : PTS M fun a => (L a).length := hL.comp length

theorem append' {L L' : α → List β} (hL : PTS M L) (hL' : PTS M L') :
    PTS M fun a => L a ++ L' a :=
  (hL.pair hL').comp append

theorem range' {n : α → ℕ} (h : PTS M n) : PTS M fun a => List.range (n a) := h.comp range

theorem sum' {L : α → List ℕ} (h : PTS M L) : PTS M fun a => (L a).sum := h.comp sum

theorem getD' {L : α → List β} {I : α → ℕ} (hL : PTS M L) (hI : PTS M I) (d : β) :
    PTS M fun a => (L a).getD (I a) d :=
  getD₂ hL hI d

theorem cons' {f : α → β} {L : α → List β} (hf : PTS M f) (hL : PTS M L) :
    PTS M fun a => f a :: L a :=
  (hf.pair hL).recode fun _ => rfl

theorem product' {L : α → List β} {L' : α → List γ} (hL : PTS M L) (hL' : PTS M L') :
    PTS M fun a => L a ×ˢ L' a := by
  have h : PTS M fun a => (L a).flatMap fun b => (L' a).map fun c => (b, c) :=
    flatMap₂ hL (map₂ (fst.comp hL') ((fst.comp snd).pair snd))
  refine h.of_eq fun a => ?_
  induction L a with
  | nil => rfl
  | cons b l ih => rw [List.flatMap_cons, ← ih]; rfl

end PTS

/-- Extension point of `pts`: later files add closure lemmas for their own functions with
`macro_rules | `(tactic| pts_ext) => `(tactic| apply ...)`. -/
syntax "pts_ext" : tactic

macro_rules | `(tactic| pts_ext) => `(tactic| fail "pts: no closure lemma applies")

/-- `pts` proves `PTS M F` for an explicit `F`, following the syntax of `F`: at each step it
tries the closure lemmas in a fixed order, then the extensions, and pairs last. Unification is
reducible, so that a lemma that does not match fails without unfolding definitions; pairs come
last because a pair matches every term of a product type by eta. -/
macro "pts" : tactic => `(tactic| repeat' with_reducible (first
  | exact PTS.ident
  | exact PTS.const _
  | apply PTS.fst'
  | apply PTS.snd'
  | apply PTS.cond'
  | apply PTS.add
  | apply PTS.mul
  | apply PTS.sub
  | apply PTS.div
  | apply PTS.mod
  | apply PTS.pow'
  | apply PTS.eq'
  | apply PTS.lt'
  | apply PTS.le'
  | apply PTS.and'
  | apply PTS.or'
  | apply PTS.not'
  | apply PTS.map₂
  | apply PTS.filter₂
  | apply PTS.flatMap₂
  | apply PTS.length'
  | apply PTS.append'
  | apply PTS.range'
  | apply PTS.sum'
  | apply PTS.getD'
  | apply PTS.cons'
  | apply PTS.product'
  | pts_ext
  | apply PTS.pair))

end Param

end HasseTreedepth
