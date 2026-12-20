import MathProofs.HasseJump.Codes
import MathProofs.HasseTreedepth.Hardness

/-!
# The hardness corollary: counting minimum-jump extensions at height two

`heightTwoTd` is the problem of the posets of height at most two, with the treedepth of the
Hasse diagram as parameter. Its instances are coded along `Poset`.

**Corollary.** In every cost model: if the number of minimum-jump extensions of a height-two
poset is computable in time `f(t) · (|P| + 1)^c`, with `t` the treedepth of its Hasse diagram,
then the number of linear extensions of every poset is computable in time
`g(t + h) · (|P| + 1)^{c'}`, with `t` the treedepth of its Hasse diagram and `h` its height; so
every problem of W[1] is FPT (`fpt_of_w1_of_minJump`). The lift of a poset is computed in
polynomial time, doubles the treedepth, has height two, and its minimum-jump extensions are as
many as the extensions of the poset. On the tree machine: `fpt_of_w1_of_minJump_tree`.
-/

namespace HasseJump

open Finset
open HasseTreedepth Param

/-- The number of minimum-jump extensions of a coded poset. -/
noncomputable def minJumpCountCode (P : PosetCode) : ℕ := minJumpCount (R := P.rel) univ

theorem minJumpCountCode_lift (P : PosetCode) (hP : P.IsPoset) :
    minJumpCountCode (liftCode P) = P.count := count_liftCode P hP

instance : Code {Q : Poset // Q.code.height ≤ 2} :=
  Code.via (fun q : {Q : Poset // Q.code.height ≤ 2} => q.1) Subtype.val_injective

/-- Posets of height at most two, with the treedepth of the Hasse diagram as the parameter. -/
noncomputable def heightTwoTd : Parameterized where
  I := {Q : Poset // Q.code.height ≤ 2}
  size q := q.1.code.N
  param q := q.1.code.td

/-- The lift of a poset, as a height-two poset. -/
noncomputable def liftPoset (P : Poset) : {Q : Poset // Q.code.height ≤ 2} :=
  ⟨⟨liftCode P.code, liftCode_isPoset P.code P.isPoset⟩, height_liftCode P.code⟩

theorem liftPoset_code (P : Poset) : (liftPoset P).1.code = liftCode P.code := rfl

theorem heightTwoTd_param (P : Poset) : heightTwoTd.param (liftPoset P) ≤ 2 * (posets.param P) := by
  show (liftCode P.code).td ≤ 2 * (P.code.td + P.code.height)
  exact (td_liftCode P.code P.isPoset).trans (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))

theorem heightTwoTd_size (P : Poset) :
    heightTwoTd.size (liftPoset P) ≤ 2 * (posets.size P + 1) ^ 1 := by
  show (liftCode P.code).N ≤ 2 * (P.code.N + 1) ^ 1
  rw [liftCode_N, pow_one]
  omega

/-- The code of a poset, read from the poset. -/
theorem pts_posetCode : PTS M (fun P : Poset => P.code) :=
  PTS.ident.recode (g := Poset.code) fun _ => rfl

/-- **The lift is computed in polynomial time**, in every cost model. -/
theorem pts_liftPoset (M : CostModel) : PTS M liftPoset :=
  (pts_posetCode.comp pts_liftCode).recode (fun _ => rfl)

theorem polyIn_csize_posets : PolyIn (fun P : Poset => csize P) posets.size :=
  ⟨10, 2, fun P => by
    show csize P ≤ 10 * (P.code.N + 1) ^ 2
    exact (PosetCode.csize_le P.code).trans (by nlinarith)⟩

/-- **The corollary.** If the minimum-jump extensions of height-two posets are countable in
FPT time in the Hasse treedepth, the linear extensions of all posets are countable in FPT time
in the Hasse treedepth plus the height; hence every problem of W[1] is FPT. -/
theorem fpt_of_w1_of_minJump (M : CostModel)
    (hmin : FPTComputable M heightTwoTd fun q : {Q : Poset // Q.code.height ≤ 2} =>
      minJumpCountCode q.1.code) :
    FPTComputable M posets (fun P : Poset => P.code.count) := by
  obtain ⟨t, ht, f, e, hf⟩ := hmin
  obtain ⟨⟨tm, htm, C, em, htm'⟩, -⟩ := pts_liftPoset M
  obtain ⟨C', em', hC'⟩ :=
    PolyIn.comp (τ := csize) (f := fun P : Poset => P) ⟨C, em, htm'⟩ polyIn_csize_posets
  refine ⟨fun P => tm P + t (liftPoset P), ?_, fun k => C' + sup f (2 * k) * 3 ^ e, em' + e,
    fun P => ?_⟩
  · refine M.recode (M.comp htm ht) fun P => ?_
    refine congrArg enc ?_
    show (show Poset from P).code.count = minJumpCountCode (liftCode (show Poset from P).code)
    rw [minJumpCountCode_lift (show Poset from P).code (show _ from P.isPoset)]
  · have h1 := hC' P
    have h2 := (hf (liftPoset P)).trans
      (query_bound f e (heightTwoTd_param P) (heightTwoTd_size P))
    have h3 := succ_pow_le (s := posets.size P) (Nat.le_add_right em' e)
    have h4 := succ_pow_le (s := posets.size P) (Nat.le_add_left e em')
    show tm P + t (liftPoset P) ≤
      (C' + sup f (2 * posets.param P) * 3 ^ e) * (posets.size P + 1) ^ (em' + e)
    have e1 : (posets.size P + 1) ^ em' ≤ (posets.size P + 1) ^ (em' + e) := h3
    rw [one_mul] at h2
    have e2 : Param.sup f (2 * posets.param P) * 3 ^ e * (posets.size P + 1) ^ e ≤
        (Param.sup f (2 * posets.param P) * 3 ^ e) * (posets.size P + 1) ^ (em' + e) :=
      Nat.mul_le_mul_left _ h4
    calc tm P + t (liftPoset P)
        ≤ C' * (posets.size P + 1) ^ em' +
            Param.sup f (2 * posets.param P) * 3 ^ e * (posets.size P + 1) ^ e :=
          Nat.add_le_add h1 h2
      _ ≤ C' * (posets.size P + 1) ^ (em' + e) +
          (Param.sup f (2 * posets.param P) * 3 ^ e) * (posets.size P + 1) ^ (em' + e) :=
        Nat.add_le_add (Nat.mul_le_mul_left _ e1) e2
      _ = _ := by ring

/-- **Corollary on the tree machine.** -/
theorem fpt_of_w1_of_minJump_tree
    (hmin : FPTComputable treeModel heightTwoTd fun q : {Q : Poset // Q.code.height ≤ 2} =>
      minJumpCountCode q.1.code) :
    ∀ P, W1 treeModel P → FPT treeModel P :=
  fpt_of_w1 treeModel (fpt_of_w1_of_minJump treeModel hmin)

end HasseJump
