import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring
import MathProofs.ErdosGyarfas.LinearC3.Collision
import MathProofs.ErdosGyarfas.LinearC3.Base

/-!
# Regular voltage lifts by `A ⋊_T C₃` and gauge/symmetry reductions

Defines:
- `C3Action A`: an additive automorphism `T : A →+ A` with `T³ = id`;
- `SemidirectC3 act`: the semidirect product group `A ⋊_T C₃`;
- `voltageLift G α hα`: the regular voltage lift of a base `SimpleGraph` by any group;
- spanning-tree gauge normalization for `K₃,₃` and `Q₃`;
- affine conjugation by `(t, 0)` preserving tree gauges;
- quotient-inversion symmetry `(A, T) ≃ (A, T²)` reducing every lift to a canonical
  quotient vector (`IsCanonicalQ`);
- pullback of simple dyadic cycles along any injective group homomorphism (and hence
  along any injective equivariant `C₃`-homomorphism).
-/

namespace EGLinearC3

/-- An action of `C₃` by additive automorphisms on an additive abelian group `A`. -/
structure C3Action (A : Type*) [AddCommGroup A] where
  toFun : A →+ A
  cube : ∀ a : A, toFun (toFun (toFun a)) = a

namespace C3Action

variable {A : Type*} [AddCommGroup A]

/-- Iterate the `C₃` generator `e` times (`e ∈ ZMod 3`). -/
def pow (act : C3Action A) (e : ZMod 3) : A →+ A :=
  if e = 0 then AddMonoidHom.id A
  else if e = 1 then act.toFun
  else act.toFun.comp act.toFun

theorem pow_zero (act : C3Action A) (a : A) : act.pow 0 a = a := by
  simp [pow]

theorem pow_one (act : C3Action A) (a : A) : act.pow 1 a = act.toFun a := by
  simp [pow]

theorem pow_two (act : C3Action A) (a : A) : act.pow 2 a = act.toFun (act.toFun a) := by
  have h20 : (2 : ZMod 3) ≠ 0 := by decide
  have h21 : (2 : ZMod 3) ≠ 1 := by decide
  simp [pow, h20, h21]

private theorem zmod3_cases (e : ZMod 3) : e = 0 ∨ e = 1 ∨ e = 2 := by
  rcases e with ⟨v, hv⟩
  interval_cases v
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

theorem pow_add (act : C3Action A) (e₁ e₂ : ZMod 3) (a : A) :
    act.pow (e₁ + e₂) a = act.pow e₁ (act.pow e₂ a) := by
  rcases zmod3_cases e₁ with rfl | rfl | rfl <;> rcases zmod3_cases e₂ with rfl | rfl | rfl
  · simp [pow_zero]
  · simp [pow_zero, pow_one]
  · simp [pow_zero, pow_two]
  · simp [pow_zero, pow_one]
  · simp [show (1 : ZMod 3) + 1 = 2 by decide, pow_one, pow_two]
  · simp [show (1 : ZMod 3) + 2 = 0 by decide, pow_zero, pow_one, pow_two, act.cube]
  · simp [pow_zero, pow_two]
  · simp [show (2 : ZMod 3) + 1 = 0 by decide, pow_zero, pow_one, pow_two, act.cube]
  · simp [show (2 : ZMod 3) + 2 = 1 by decide, pow_one, pow_two, act.cube]

theorem pow_neg_pow (act : C3Action A) (e : ZMod 3) (a : A) :
    act.pow (-e) (act.pow e a) = a := by
  rw [← act.pow_add, neg_add_cancel, act.pow_zero]

theorem pow_pow_neg (act : C3Action A) (e : ZMod 3) (a : A) :
    act.pow e (act.pow (-e) a) = a := by
  rw [← act.pow_add, add_neg_cancel, act.pow_zero]

/-- The inverse `C₃` action given by `T²`. -/
def invAction (act : C3Action A) : C3Action A where
  toFun := act.toFun.comp act.toFun
  cube a := by
    simp only [AddMonoidHom.coe_comp, Function.comp_apply]
    rw [act.cube, act.cube]

theorem invAction_pow (act : C3Action A) (e : ZMod 3) (a : A) :
    act.invAction.pow e a = act.pow (-e) a := by
  rcases zmod3_cases e with rfl | rfl | rfl
  · simp [pow_zero]
  · simp [show -(1 : ZMod 3) = 2 by decide, pow_one, pow_two, invAction]
  · simp [show -(2 : ZMod 3) = 1 by decide, pow_one, pow_two, invAction, act.cube]

/-- Equivariant additive homomorphism between two `C₃`-modules. -/
structure Hom {A₁ A₂ : Type*} [AddCommGroup A₁] [AddCommGroup A₂]
    (act₁ : C3Action A₁) (act₂ : C3Action A₂) where
  toAddMonoidHom : A₁ →+ A₂
  map_action : ∀ a : A₁, toAddMonoidHom (act₁.toFun a) = act₂.toFun (toAddMonoidHom a)

theorem Hom.map_pow {A₁ A₂ : Type*} [AddCommGroup A₁] [AddCommGroup A₂]
    {act₁ : C3Action A₁} {act₂ : C3Action A₂} (f : Hom act₁ act₂) (e : ZMod 3) (a : A₁) :
    f.toAddMonoidHom (act₁.pow e a) = act₂.pow e (f.toAddMonoidHom a) := by
  rcases zmod3_cases e with rfl | rfl | rfl
  · simp [pow_zero]
  · simp [pow_one, f.map_action]
  · simp [pow_two, f.map_action]

end C3Action

/-- The semidirect product `A ⋊_T C₃` with multiplication
`(a₁, e₁) * (a₂, e₂) = (a₁ + T^{e₁}(a₂), e₁ + e₂)`. -/
@[ext]
structure SemidirectC3 {A : Type*} [AddCommGroup A] (act : C3Action A) where
  trans : A
  exp : ZMod 3

namespace SemidirectC3

variable {A : Type*} [AddCommGroup A] {act : C3Action A}

instance : Group (SemidirectC3 act) where
  one := ⟨0, 0⟩
  mul x y := ⟨x.trans + act.pow x.exp y.trans, x.exp + y.exp⟩
  inv x := ⟨-(act.pow (-x.exp) x.trans), -x.exp⟩
  mul_assoc x y z := by
    ext
    · change x.trans + act.pow x.exp y.trans + act.pow (x.exp + y.exp) z.trans =
        x.trans + act.pow x.exp (y.trans + act.pow y.exp z.trans)
      rw [map_add, act.pow_add, add_assoc]
    · exact add_assoc x.exp y.exp z.exp
  one_mul x := by
    ext
    · change 0 + act.pow 0 x.trans = x.trans
      rw [zero_add, act.pow_zero]
    · exact zero_add x.exp
  mul_one x := by
    ext
    · change x.trans + act.pow x.exp 0 = x.trans
      rw [map_zero, add_zero]
    · exact add_zero x.exp
  inv_mul_cancel x := by
    ext
    · change -(act.pow (-x.exp) x.trans) + act.pow (-x.exp) x.trans = 0
      exact neg_add_cancel _
    · exact neg_add_cancel x.exp

@[simp] theorem one_trans : (1 : SemidirectC3 act).trans = 0 := rfl
@[simp] theorem one_exp : (1 : SemidirectC3 act).exp = 0 := rfl
@[simp] theorem mul_trans (x y : SemidirectC3 act) :
    (x * y).trans = x.trans + act.pow x.exp y.trans := rfl
@[simp] theorem mul_exp (x y : SemidirectC3 act) :
    (x * y).exp = x.exp + y.exp := rfl
@[simp] theorem inv_trans (x : SemidirectC3 act) :
    x⁻¹.trans = -(act.pow (-x.exp) x.trans) := rfl
@[simp] theorem inv_exp (x : SemidirectC3 act) :
    x⁻¹.exp = -x.exp := rfl

/-- Conjugation by a pure translation `(t, 0)` maps `(a, e)` to `(a + t - T^e t, e)`. -/
theorem conj_pure_trans (t a : A) (e : ZMod 3) :
    (⟨t, 0⟩ : SemidirectC3 act) * ⟨a, e⟩ * (⟨t, 0⟩ : SemidirectC3 act)⁻¹ =
      ⟨a + t - act.pow e t, e⟩ := by
  ext
  · simp only [mul_trans, inv_trans, mul_exp, neg_zero, act.pow_zero, zero_add, map_neg]
    abel
  · simp

/-- Group homomorphism `A₁ ⋊ C₃ →* A₂ ⋊ C₃` induced by an equivariant `C₃`-homomorphism. -/
def mapHom {A₁ A₂ : Type*} [AddCommGroup A₁] [AddCommGroup A₂]
    {act₁ : C3Action A₁} {act₂ : C3Action A₂} (f : C3Action.Hom act₁ act₂) :
    SemidirectC3 act₁ →* SemidirectC3 act₂ where
  toFun x := ⟨f.toAddMonoidHom x.trans, x.exp⟩
  map_one' := by ext <;> simp
  map_mul' x y := by
    ext
    · simp [map_add, f.map_pow]
    · rfl

theorem mapHom_injective {A₁ A₂ : Type*} [AddCommGroup A₁] [AddCommGroup A₂]
    {act₁ : C3Action A₁} {act₂ : C3Action A₂} (f : C3Action.Hom act₁ act₂)
    (hf : Function.Injective f.toAddMonoidHom) :
    Function.Injective (mapHom f) := by
  intro x y hxy
  ext
  · exact hf (congrArg (fun z : SemidirectC3 act₂ => z.trans) hxy)
  · exact congrArg (fun z : SemidirectC3 act₂ => z.exp) hxy

/-- Group isomorphism `A ⋊_T C₃ →* A ⋊_{T²} C₃` negating the `C₃` exponent. -/
def negExpHom (act : C3Action A) :
    SemidirectC3 act →* SemidirectC3 act.invAction where
  toFun x := ⟨x.trans, -x.exp⟩
  map_one' := by ext <;> simp
  map_mul' x y := by
    ext
    · simp only [mul_trans, C3Action.invAction_pow, neg_neg]
    · change -(x.exp + y.exp) = -x.exp + -y.exp
      abel

theorem negExpHom_injective (act : C3Action A) : Function.Injective (negExpHom act) := by
  intro x y hxy
  ext
  · exact congrArg (fun z : SemidirectC3 act.invAction => z.trans) hxy
  · exact neg_inj.1 (congrArg (fun z : SemidirectC3 act.invAction => z.exp) hxy)

end SemidirectC3

/-! ## Regular voltage lifts and functoriality -/

/-- The regular voltage lift of a simple graph `G` by a group `H` with symmetric
voltage assignment `α` (`α v u = (α u v)⁻¹` on every edge). -/
def voltageLift {V H : Type*} [Group H] (G : SimpleGraph V) (α : V → V → H)
    (hα : ∀ u v, G.Adj u v → α v u = (α u v)⁻¹) : SimpleGraph (V × H) where
  Adj x y := G.Adj x.1 y.1 ∧ y.2 = x.2 * α x.1 y.1
  symm := ⟨fun x y ⟨hxy, hval⟩ => by
    refine ⟨G.symm.symm _ _ hxy, ?_⟩
    rw [hval, hα _ _ hxy, mul_inv_cancel_right]⟩
  loopless := ⟨fun x ⟨hxx, _⟩ => G.loopless.irrefl _ hxx⟩

/-- Transport `HasSimpleCycle` along an injective adjacency-preserving map. -/
theorem HasSimpleCycle.of_inj_hom {V W : Type*} {adj₁ : V → V → Prop} {adj₂ : W → W → Prop}
    {L : ℕ} (f : V → W) (hf : Function.Injective f)
    (hadj : ∀ u v, adj₁ u v → adj₂ (f u) (f v))
    (h : HasSimpleCycle adj₁ L) : HasSimpleCycle adj₂ L := by
  rcases h with ⟨h3, v, hinj, hstep⟩
  exact ⟨h3, fun i => f (v i), hf.comp hinj, fun i => hadj _ _ (hstep i)⟩

/-- Transport `HasSmallDyadicCycle` along an injective adjacency-preserving map. -/
theorem HasSmallDyadicCycle.of_inj_hom {V W : Type*} {adj₁ : V → V → Prop} {adj₂ : W → W → Prop}
    {b : ℕ} (f : V → W) (hf : Function.Injective f)
    (hadj : ∀ u v, adj₁ u v → adj₂ (f u) (f v))
    (h : HasSmallDyadicCycle adj₁ b) : HasSmallDyadicCycle adj₂ b := by
  rcases h with ⟨k, hk, hkb, v, hinj, hstep⟩
  exact ⟨k, hk, hkb, fun i => f (v i), hf.comp hinj, fun i => hadj _ _ (hstep i)⟩

/-- Gauge transformation of a voltage lift by vertex potential `h : V → H`:
`α'(u, v) = h(u) * α(u, v) * h(v)⁻¹` yields an isomorphic lifted graph. -/
theorem hasSmallDyadicCycle_of_gauge {V H : Type*} [Group H] {G : SimpleGraph V}
    {α : V → V → H} (hα : ∀ u v, G.Adj u v → α v u = (α u v)⁻¹)
    (h : V → H) {b : ℕ}
    (hα' : ∀ u v, G.Adj u v →
      h v * α v u * (h u)⁻¹ = (h u * α u v * (h v)⁻¹)⁻¹ := by
      intro u v huv
      rw [hα u v huv]
      group)
    (hcyc : HasSmallDyadicCycle
      (voltageLift G (fun u v => h u * α u v * (h v)⁻¹) hα').Adj b) :
    HasSmallDyadicCycle (voltageLift G α hα).Adj b := by
  refine hcyc.of_inj_hom (fun x => (x.1, x.2 * h x.1)) ?_ ?_
  · intro x y hxy
    rcases Prod.mk.inj hxy with ⟨h1, h2⟩
    ext
    · exact h1
    · rw [h1] at h2
      exact mul_right_cancel h2
  · intro x y ⟨hxy, hval⟩
    refine ⟨hxy, ?_⟩
    dsimp only
    rw [hval]
    group

/-- Conjugating every voltage by a constant `c ∈ H` yields an isomorphic lifted graph. -/
theorem hasSmallDyadicCycle_of_conj {V H : Type*} [Group H] {G : SimpleGraph V}
    {α : V → V → H} (hα : ∀ u v, G.Adj u v → α v u = (α u v)⁻¹)
    (c : H) {b : ℕ}
    (hα' : ∀ u v, G.Adj u v → c * α v u * c⁻¹ = (c * α u v * c⁻¹)⁻¹ := by
      intro u v huv; rw [hα u v huv]; group)
    (hcyc : HasSmallDyadicCycle
      (voltageLift G (fun u v => c * α u v * c⁻¹) hα').Adj b) :
    HasSmallDyadicCycle (voltageLift G α hα).Adj b :=
  hasSmallDyadicCycle_of_gauge hα (fun _ => c) hα' hcyc

/-- Pull back a simple cycle of exact length `L` along an injective group homomorphism
`φ : H₁ →* H₂`. Because every connected component of `voltageLift G (φ ∘ α)` can be
left-translated to sheet `1`, a simple cycle in the image lift yields a simple cycle
of the same length in the original lift. -/
theorem hasSimpleCycle_of_injective_hom {V H₁ H₂ : Type*} [Group H₁] [Group H₂]
    {G : SimpleGraph V} {α : V → V → H₁}
    (hα : ∀ u v, G.Adj u v → α v u = (α u v)⁻¹)
    (φ : H₁ →* H₂) (hφ : Function.Injective φ) {L : ℕ}
    (hα₂ : ∀ u v, G.Adj u v → φ (α v u) = (φ (α u v))⁻¹ := by
      intro u v huv; rw [hα u v huv, map_inv])
    (hcyc : HasSimpleCycle (voltageLift G (fun u v => φ (α u v)) hα₂).Adj L) :
    HasSimpleCycle (voltageLift G α hα).Adj L := by
  rcases hcyc with ⟨hL3, v, hinj, hstep⟩
  have hLpos : 0 < L := by omega
  let baseV : Fin L → V := fun i => (v i).1
  let g : ℕ → H₁ := fun n =>
    Nat.rec 1 (fun k acc => acc * α (baseV ⟨k % L, Nat.mod_lt _ hLpos⟩)
      (baseV ⟨(k + 1) % L, Nat.mod_lt _ hLpos⟩)) n
  have hshift : ∀ k : ℕ, k ≤ L →
      (v ⟨k % L, Nat.mod_lt _ hLpos⟩).2 = (v ⟨0, hLpos⟩).2 * φ (g k) := by
    intro k
    induction k with
    | zero =>
      intro _
      simp [g]
    | succ k ih =>
      intro hk
      have ih' := ih (by omega)
      have hst := (hstep ⟨k % L, Nat.mod_lt _ hLpos⟩).2
      have hidx : next (⟨k % L, Nat.mod_lt _ hLpos⟩ : Fin L) =
          ⟨(k + 1) % L, Nat.mod_lt _ hLpos⟩ := Fin.ext (Nat.mod_add_mod k L 1)
      rw [hidx] at hst
      rw [hst, ih']
      change (v ⟨0, hLpos⟩).2 * φ (g k) *
          φ (α (baseV ⟨k % L, Nat.mod_lt _ hLpos⟩) (baseV ⟨(k + 1) % L, Nat.mod_lt _ hLpos⟩)) =
        (v ⟨0, hLpos⟩).2 *
          φ (g k * α (baseV ⟨k % L, Nat.mod_lt _ hLpos⟩) (baseV ⟨(k + 1) % L, Nat.mod_lt _ hLpos⟩))
      rw [map_mul, mul_assoc]
  have hgL : g L = 1 := by
    have hL := hshift L (le_refl L)
    have hmodL : (⟨L % L, Nat.mod_lt _ hLpos⟩ : Fin L) = ⟨0, hLpos⟩ := Fin.ext (Nat.mod_self L)
    rw [hmodL] at hL
    have h1 : φ (g L) = 1 := by
      have hmul : (v ⟨0, hLpos⟩).2 * 1 = (v ⟨0, hLpos⟩).2 * φ (g L) := by
        rw [mul_one]; exact hL
      exact (mul_left_cancel hmul).symm
    exact hφ (by rw [h1, map_one])
  refine ⟨hL3, fun i => (baseV i, g i.val), ?_, ?_⟩
  · intro i j hij
    rcases Prod.mk.inj hij with ⟨hb, hg⟩
    apply hinj
    ext
    · exact hb
    · have hi := hshift i.val (by omega)
      have hj := hshift j.val (by omega)
      have hi' : (⟨i.val % L, Nat.mod_lt _ hLpos⟩ : Fin L) = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
      have hj' : (⟨j.val % L, Nat.mod_lt _ hLpos⟩ : Fin L) = j := Fin.ext (Nat.mod_eq_of_lt j.isLt)
      rw [hi'] at hi
      rw [hj'] at hj
      rw [hi, hj, hg]
  · intro i
    refine ⟨(hstep i).1, ?_⟩
    dsimp only
    by_cases hlast : i.val + 1 = L
    · have hnext : next i = ⟨0, hLpos⟩ := Fin.ext (by simp [next, hlast])
      rw [hnext]
      change 1 = g i.val * α (baseV i) (baseV ⟨0, hLpos⟩)
      have hrec : g (i.val + 1) = g i.val * α (baseV ⟨i.val % L, Nat.mod_lt _ hLpos⟩)
          (baseV ⟨(i.val + 1) % L, Nat.mod_lt _ hLpos⟩) := rfl
      have hi' : (⟨i.val % L, Nat.mod_lt _ hLpos⟩ : Fin L) = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
      have hi1' : (⟨(i.val + 1) % L, Nat.mod_lt _ hLpos⟩ : Fin L) = ⟨0, hLpos⟩ :=
        Fin.ext (by simp [hlast])
      rw [hi', hi1', hlast, hgL] at hrec
      exact hrec
    · have hnext : next i = ⟨i.val + 1, by omega⟩ :=
        Fin.ext (Nat.mod_eq_of_lt (by omega))
      rw [hnext]
      change g (i.val + 1) = g i.val * α (baseV i) (baseV ⟨i.val + 1, by omega⟩)
      have hrec : g (i.val + 1) = g i.val * α (baseV ⟨i.val % L, Nat.mod_lt _ hLpos⟩)
          (baseV ⟨(i.val + 1) % L, Nat.mod_lt _ hLpos⟩) := rfl
      have hi' : (⟨i.val % L, Nat.mod_lt _ hLpos⟩ : Fin L) = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
      have hi1' : (⟨(i.val + 1) % L, Nat.mod_lt _ hLpos⟩ : Fin L) = ⟨i.val + 1, by omega⟩ :=
        Fin.ext (Nat.mod_eq_of_lt (by omega))
      rw [hi', hi1'] at hrec
      exact hrec

/-- Pull back `HasSmallDyadicCycle` along an injective group homomorphism. -/
theorem hasSmallDyadicCycle_of_injective_hom {V H₁ H₂ : Type*} [Group H₁] [Group H₂]
    {G : SimpleGraph V} {α : V → V → H₁}
    (hα : ∀ u v, G.Adj u v → α v u = (α u v)⁻¹)
    (φ : H₁ →* H₂) (hφ : Function.Injective φ) {b : ℕ}
    (hα₂ : ∀ u v, G.Adj u v → φ (α v u) = (φ (α u v))⁻¹ := by
      intro u v huv; rw [hα u v huv, map_inv])
    (hcyc : HasSmallDyadicCycle (voltageLift G (fun u v => φ (α u v)) hα₂).Adj b) :
    HasSmallDyadicCycle (voltageLift G α hα).Adj b := by
  obtain ⟨k, hk, hkb, hsc⟩ := hcyc.exists_hasSimpleCycle
  obtain ⟨_, v, hinj, hstep⟩ := hasSimpleCycle_of_injective_hom hα φ hφ hα₂ hsc
  exact ⟨k, hk, hkb, v, hinj, hstep⟩

/-! ## Explicit spanning-tree gauge for `K₃,₃` and `Q₃` -/

/-- A voltage assignment on `B.graph` gauged to `1` on the fixed spanning tree,
taking value `c i` on oriented chord `i` (`u < v`) and `(c i)⁻¹` on the reverse edge. -/
def gaugedVoltage (B : BaseKind) {H : Type*} [Group H] (c : Fin B.numChords → H)
    (u v : Fin B.numVerts) : H :=
  if u.val < v.val then
    match B.chordIdxFin u.val v.val with
    | some i => c i
    | none => 1
  else
    match B.chordIdxFin v.val u.val with
    | some i => (c i)⁻¹
    | none => 1

theorem gaugedVoltage_symm (B : BaseKind) {H : Type*} [Group H] (c : Fin B.numChords → H)
    (u v : Fin B.numVerts) (huv : B.graph.Adj u v) :
    gaugedVoltage B c v u = (gaugedVoltage B c u v)⁻¹ := by
  have hne : u ≠ v := fun heq => B.graph.loopless.irrefl u (heq ▸ huv)
  have hvalne : u.val ≠ v.val := Fin.val_ne_of_ne hne
  unfold gaugedVoltage
  by_cases hlt : u.val < v.val
  · have hgt : ¬ (v.val < u.val) := by omega
    simp only [hlt, hgt, ite_true, ite_false]
    cases B.chordIdxFin u.val v.val <;> simp
  · have hgt : v.val < u.val := by omega
    simp only [hlt, hgt, ite_true, ite_false]
    cases B.chordIdxFin v.val u.val <;> simp

/-- Explicit spanning-tree potential for `K₃,₃` (root `0`, tree edges
`(0,3), (0,4), (0,5), (1,3), (2,3)`). -/
def treePotentialK33 {H : Type*} [Group H] (α : Fin 6 → Fin 6 → H) : Fin 6 → H
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => α 0 3 * α 3 1
  | ⟨2, _⟩ => α 0 3 * α 3 2
  | ⟨3, _⟩ => α 0 3
  | ⟨4, _⟩ => α 0 4
  | ⟨5, _⟩ => α 0 5

/-- Explicit spanning-tree potential for `Q₃` (root `0`, tree edges
`(0,1), (0,2), (0,4), (1,3), (1,5), (2,6), (3,7)`). -/
def treePotentialQ3 {H : Type*} [Group H] (α : Fin 8 → Fin 8 → H) : Fin 8 → H
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => α 0 1
  | ⟨2, _⟩ => α 0 2
  | ⟨3, _⟩ => α 0 1 * α 1 3
  | ⟨4, _⟩ => α 0 4
  | ⟨5, _⟩ => α 0 1 * α 1 5
  | ⟨6, _⟩ => α 0 2 * α 2 6
  | ⟨7, _⟩ => α 0 1 * α 1 3 * α 3 7

/-- Every regular voltage lift of `K₃,₃` is isomorphic to a tree-gauged lift. -/
theorem gauge_reduction_K33 {H : Type*} [Group H] (α : Fin 6 → Fin 6 → H)
    (hα : ∀ u v, K33.Adj u v → α v u = (α u v)⁻¹) {b : ℕ}
    (hc : ∀ c : Fin 4 → H,
      HasSmallDyadicCycle (voltageLift K33 (gaugedVoltage .k33 c) (gaugedVoltage_symm .k33 c)).Adj b) :
    HasSmallDyadicCycle (voltageLift K33 α hα).Adj b := by
  let h := treePotentialK33 α
  let α' : Fin 6 → Fin 6 → H := fun u v => h u * α u v * (h v)⁻¹
  let c : Fin 4 → H := fun i =>
    match i with
    | ⟨0, _⟩ => α' 1 4
    | ⟨1, _⟩ => α' 1 5
    | ⟨2, _⟩ => α' 2 4
    | ⟨3, _⟩ => α' 2 5
  have hα' : ∀ u v, K33.Adj u v → α' v u = (α' u v)⁻¹ := by
    intro u v huv; simp only [α', hα u v huv]; group
  have heq_lt : ∀ u v : Fin 6, u.val < v.val → K33.Adj u v → gaugedVoltage .k33 c u v = α' u v := by
    intro u v hlt huv
    have h13 : α 3 1 = (α 1 3)⁻¹ := hα 1 3 (show (1 : Fin 6).val / 3 ≠ (3 : Fin 6).val / 3 by decide)
    have h23 : α 3 2 = (α 2 3)⁻¹ := hα 2 3 (show (2 : Fin 6).val / 3 ≠ (3 : Fin 6).val / 3 by decide)
    rcases u with ⟨u, hu⟩; rcases v with ⟨v, hv⟩
    have huv' : u / 3 ≠ v / 3 := huv
    have hlt' : u < v := hlt
    -- Enumerate the 9 ordered edges `(u, v)` with `u < v`:
    match u, v with
    | 0, 3 => show (1 : H) = 1 * α 0 3 * (α 0 3)⁻¹; group
    | 0, 4 => show (1 : H) = 1 * α 0 4 * (α 0 4)⁻¹; group
    | 0, 5 => show (1 : H) = 1 * α 0 5 * (α 0 5)⁻¹; group
    | 1, 3 => show (1 : H) = (α 0 3 * α 3 1) * α 1 3 * (α 0 3)⁻¹; rw [h13]; group
    | 1, 4 => rfl
    | 1, 5 => rfl
    | 2, 3 => show (1 : H) = (α 0 3 * α 3 2) * α 2 3 * (α 0 3)⁻¹; rw [h23]; group
    | 2, 4 => rfl
    | 2, 5 => rfl
    | 0, 0 | 0, 1 | 0, 2 | 1, 0 | 1, 1 | 1, 2 | 2, 0 | 2, 1 | 2, 2
    | 3, _ | 4, _ | 5, _ => omega
  have heq : ∀ u v : Fin 6, K33.Adj u v → gaugedVoltage .k33 c u v = α' u v := by
    intro u v huv
    have hne : u.val ≠ v.val := fun heq => K33.loopless.irrefl u (Fin.ext heq ▸ huv)
    by_cases hlt : u.val < v.val
    · exact heq_lt u v hlt huv
    · have hgt : v.val < u.val := by omega
      have hvu : K33.Adj v u := K33.symm.symm _ _ huv
      rw [gaugedVoltage_symm .k33 c v u hvu, heq_lt v u hgt hvu, hα' v u hvu]
  refine hasSmallDyadicCycle_of_gauge hα h hα' ?_
  have hlift : voltageLift K33 α' hα' =
      voltageLift K33 (gaugedVoltage .k33 c) (gaugedVoltage_symm .k33 c) := by
    ext x y
    constructor
    · rintro ⟨hxy, hval⟩; exact ⟨hxy, by rw [hval, heq _ _ hxy]⟩
    · rintro ⟨hxy, hval⟩; exact ⟨hxy, by rw [hval, heq _ _ hxy]⟩
  rw [hlift]
  exact hc c

/-- Every regular voltage lift of `Q₃` is isomorphic to a tree-gauged lift. -/
theorem gauge_reduction_Q3 {H : Type*} [Group H] (α : Fin 8 → Fin 8 → H)
    (hα : ∀ u v, Q3.Adj u v → α v u = (α u v)⁻¹) {b : ℕ}
    (hc : ∀ c : Fin 5 → H,
      HasSmallDyadicCycle (voltageLift Q3 (gaugedVoltage .q3 c) (gaugedVoltage_symm .q3 c)).Adj b) :
    HasSmallDyadicCycle (voltageLift Q3 α hα).Adj b := by
  let h := treePotentialQ3 α
  let α' : Fin 8 → Fin 8 → H := fun u v => h u * α u v * (h v)⁻¹
  let c : Fin 5 → H := fun i =>
    match i with
    | ⟨0, _⟩ => α' 2 3
    | ⟨1, _⟩ => α' 4 5
    | ⟨2, _⟩ => α' 4 6
    | ⟨3, _⟩ => α' 5 7
    | ⟨4, _⟩ => α' 6 7
  have hα' : ∀ u v, Q3.Adj u v → α' v u = (α' u v)⁻¹ := by
    intro u v huv; simp only [α', hα u v huv]; group
  have heq_lt : ∀ u v : Fin 8, u.val < v.val → Q3.Adj u v → gaugedVoltage .q3 c u v = α' u v := by
    intro u v hlt huv
    rcases u with ⟨u, hu⟩; rcases v with ⟨v, hv⟩
    have huv' : u ^^^ v = 1 ∨ u ^^^ v = 2 ∨ u ^^^ v = 4 := huv
    have hlt' : u < v := hlt
    match u, v with
    | 0, 1 => show (1 : H) = 1 * α 0 1 * (α 0 1)⁻¹; group
    | 0, 2 => show (1 : H) = 1 * α 0 2 * (α 0 2)⁻¹; group
    | 0, 4 => show (1 : H) = 1 * α 0 4 * (α 0 4)⁻¹; group
    | 1, 3 => show (1 : H) = α 0 1 * α 1 3 * (α 0 1 * α 1 3)⁻¹; group
    | 1, 5 => show (1 : H) = α 0 1 * α 1 5 * (α 0 1 * α 1 5)⁻¹; group
    | 2, 3 => rfl
    | 2, 6 => show (1 : H) = α 0 2 * α 2 6 * (α 0 2 * α 2 6)⁻¹; group
    | 3, 7 => show (1 : H) = (α 0 1 * α 1 3) * α 3 7 * (α 0 1 * α 1 3 * α 3 7)⁻¹; group
    | 4, 5 => rfl
    | 4, 6 => rfl
    | 5, 7 => rfl
    | 6, 7 => rfl
    | 0, 0 | 0, 3 | 0, 5 | 0, 6 | 0, 7
    | 1, 0 | 1, 1 | 1, 2 | 1, 4 | 1, 6 | 1, 7
    | 2, 0 | 2, 1 | 2, 2 | 2, 4 | 2, 5 | 2, 7
    | 3, 0 | 3, 1 | 3, 2 | 3, 3 | 3, 4 | 3, 5 | 3, 6
    | 4, 0 | 4, 1 | 4, 2 | 4, 3 | 4, 4 | 4, 7
    | 5, 0 | 5, 1 | 5, 2 | 5, 3 | 5, 4 | 5, 5 | 5, 6
    | 6, 0 | 6, 1 | 6, 2 | 6, 3 | 6, 4 | 6, 5 | 6, 6
    | 7, _ =>
      first | omega | exact absurd huv' (by decide)
  have heq : ∀ u v : Fin 8, Q3.Adj u v → gaugedVoltage .q3 c u v = α' u v := by
    intro u v huv
    have hne : u.val ≠ v.val := fun heq => Q3.loopless.irrefl u (Fin.ext heq ▸ huv)
    by_cases hlt : u.val < v.val
    · exact heq_lt u v hlt huv
    · have hgt : v.val < u.val := by omega
      have hvu : Q3.Adj v u := Q3.symm.symm _ _ huv
      rw [gaugedVoltage_symm .q3 c v u hvu, heq_lt v u hgt hvu, hα' v u hvu]
  refine hasSmallDyadicCycle_of_gauge hα h hα' ?_
  have hlift : voltageLift Q3 α' hα' =
      voltageLift Q3 (gaugedVoltage .q3 c) (gaugedVoltage_symm .q3 c) := by
    ext x y
    constructor
    · rintro ⟨hxy, hval⟩; exact ⟨hxy, by rw [hval, heq _ _ hxy]⟩
    · rintro ⟨hxy, hval⟩; exact ⟨hxy, by rw [hval, heq _ _ hxy]⟩
  rw [hlift]
  exact hc c

/-- Conjugating a tree-gauged `SemidirectC3` lift by a pure translation `(t, 0)`
keeps the tree gauge and shifts chord `i`'s translation by `t - T^{b i} t`. -/
theorem hasSmallDyadicCycle_of_gauged_conj (B : BaseKind) {A : Type*} [AddCommGroup A]
    (act : C3Action A) (a : Fin B.numChords → A) (e : Fin B.numChords → ZMod 3) (t : A) {b : ℕ}
    (hcyc : HasSmallDyadicCycle
      (voltageLift B.graph
        (gaugedVoltage B (fun i => (⟨a i + t - act.pow (e i) t, e i⟩ : SemidirectC3 act)))
        (gaugedVoltage_symm B _)).Adj b) :
    HasSmallDyadicCycle
      (voltageLift B.graph
        (gaugedVoltage B (fun i => (⟨a i, e i⟩ : SemidirectC3 act)))
        (gaugedVoltage_symm B _)).Adj b := by
  let c : SemidirectC3 act := ⟨t, 0⟩
  refine hasSmallDyadicCycle_of_conj (gaugedVoltage_symm B _) c ?_ ?_
  · intro u v huv; rw [gaugedVoltage_symm B _ u v huv]; group
  · have hlift :
        voltageLift B.graph
          (fun u v => c * gaugedVoltage B (fun i => (⟨a i, e i⟩ : SemidirectC3 act)) u v * c⁻¹)
          (by intro u v huv; rw [gaugedVoltage_symm B _ u v huv]; group) =
        voltageLift B.graph
          (gaugedVoltage B (fun i => (⟨a i + t - act.pow (e i) t, e i⟩ : SemidirectC3 act)))
          (gaugedVoltage_symm B _) := by
      ext x y
      have hpoint : ∀ u v : Fin B.numVerts,
          c * gaugedVoltage B (fun i => (⟨a i, e i⟩ : SemidirectC3 act)) u v * c⁻¹ =
          gaugedVoltage B (fun i => (⟨a i + t - act.pow (e i) t, e i⟩ : SemidirectC3 act)) u v := by
        intro u v
        unfold gaugedVoltage
        split_ifs
        · cases B.chordIdxFin u.val v.val with
          | none => simp
          | some i => exact SemidirectC3.conj_pure_trans t (a i) (e i)
        · cases B.chordIdxFin v.val u.val with
          | none => simp
          | some i =>
            dsimp only [c]
            rw [← SemidirectC3.conj_pure_trans t (a i) (e i)]
            group
      simp [voltageLift, hpoint]
    rw [hlift]
    exact hcyc

/-- Encode an exponent vector `e : Fin r → ZMod 3` as a base-3 code `q < 3^r`. -/
def encodeQ {r : ℕ} (e : Fin r → ZMod 3) : ℕ :=
  (List.finRange r).foldl (fun acc i => acc + (e i).val * 3 ^ i.val) 0

/-- Decode a base-3 code `q` into an exponent vector `Fin r → ZMod 3`. -/
def decodeQ (r q : ℕ) : Fin r → ZMod 3 :=
  fun i => (BaseKind.qDigit q i.val : ZMod 3)

theorem decodeQ_encodeQ {r : ℕ} (e : Fin r → ZMod 3) : decodeQ r (encodeQ e) = e := by
  have hfold : ∀ (l : List (Fin r)) (init : ℕ),
      l.foldl (fun acc i => acc + (e i).val * 3 ^ i.val) init =
        init + (l.map (fun i => (e i).val * 3 ^ i.val)).sum := by
    intro l
    induction l with
    | nil => intro init; simp
    | cons x xs ih =>
      intro init
      simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
      omega
  have hsum_val : encodeQ e = ((List.finRange r).map (fun i => (e i).val * 3 ^ i.val)).sum := by
    simp [encodeQ, hfold]
  have hdigit : ∀ (k : ℕ) (f : ℕ → ℕ), (∀ i, f i < 3) → ∀ j < k,
      (((List.range k).map (fun i => f i * 3 ^ i)).sum / 3 ^ j) % 3 = f j := by
    intro k
    induction k with
    | zero => intro _ _ j hj; omega
    | succ k ih =>
      intro f hf j hj
      rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
      by_cases hjk : j = k
      · subst hjk
        have hlt : ((List.range j).map (fun i => f i * 3 ^ i)).sum < 3 ^ j := by
          clear ih hj
          induction j with
          | zero => simp
          | succ m ihm =>
            rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
            have hm := hf m
            have hmul : f m * 3 ^ m ≤ 2 * 3 ^ m := Nat.mul_le_mul_right _ (by omega)
            have hpow : 3 ^ (m + 1) = 3 * 3 ^ m := by ring
            omega
        have hdiv : (((List.range j).map (fun i => f i * 3 ^ i)).sum + f j * 3 ^ j) / 3 ^ j = f j := by
          rw [Nat.add_mul_div_right _ _ (Nat.pow_pos (by omega)), Nat.div_eq_of_lt hlt, zero_add]
        rw [hdiv, Nat.mod_eq_of_lt (hf j)]
      · have hjlt : j < k := by omega
        have hpow : 3 ^ k = 3 ^ (k - j) * 3 ^ j := by
          rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
        have hdvd : 3 ^ j ∣ f k * 3 ^ k := ⟨f k * 3 ^ (k - j), by rw [hpow]; ring⟩
        rw [Nat.add_div_of_dvd_left hdvd, hpow]
        have hdiv2 : f k * (3 ^ (k - j) * 3 ^ j) / 3 ^ j = f k * 3 ^ (k - j) := by
          rw [← mul_assoc, Nat.mul_div_cancel _ (Nat.pow_pos (by omega))]
        rw [hdiv2]
        have h3dvd : 3 ∣ f k * 3 ^ (k - j) := by
          have hpos : 1 ≤ k - j := by omega
          have h3 : 3 ^ (k - j) = 3 * 3 ^ (k - j - 1) := by
            conv_lhs => rw [show k - j = (k - j - 1) + 1 by omega, Nat.pow_succ, mul_comm]
          rw [h3]
          exact ⟨f k * 3 ^ (k - j - 1), by ring⟩
        rcases h3dvd with ⟨m, hm⟩
        rw [hm, Nat.add_mul_mod_self_left]
        exact ih f hf j hjlt
  ext i
  have hmap : ((List.finRange r).map (fun j => (e j).val * 3 ^ j.val)) =
      ((List.range r).map (fun j => (if hj : j < r then (e ⟨j, hj⟩).val else 0) * 3 ^ j)) := by
    apply List.ext_getElem
    · simp
    · intro k hk1 hk2
      simp only [List.getElem_map, List.getElem_finRange, List.getElem_range]
      have hk : k < r := by simpa using hk1
      simp only [hk, dite_true, Fin.cast_mk]
  change ((BaseKind.qDigit (encodeQ e) i.val : ℕ) : ZMod 3) = e i
  unfold BaseKind.qDigit
  rw [hsum_val, hmap]
  have hd := hdigit r (fun j => if hj : j < r then (e ⟨j, hj⟩).val else 0) (by
    intro j; split_ifs with hj
    · exact ZMod.val_lt (e ⟨j, hj⟩)
    · omega) i.val i.isLt
  simp only [i.isLt, dite_true] at hd
  rw [hd, ZMod.natCast_zmod_val]

theorem encodeQ_lt {r : ℕ} (e : Fin r → ZMod 3) : encodeQ e < 3 ^ r := by
  have hfold : ∀ (l : List (Fin r)) (init : ℕ),
      l.foldl (fun acc i => acc + (e i).val * 3 ^ i.val) init =
        init + (l.map (fun i => (e i).val * 3 ^ i.val)).sum := by
    intro l
    induction l with
    | nil => intro init; simp
    | cons x xs ih =>
      intro init
      simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
      omega
  rw [encodeQ, hfold, zero_add]
  have hmap : ((List.finRange r).map (fun j => (e j).val * 3 ^ j.val)) =
      ((List.range r).map (fun j => (if hj : j < r then (e ⟨j, hj⟩).val else 0) * 3 ^ j)) := by
    apply List.ext_getElem
    · simp
    · intro k hk1 hk2
      simp only [List.getElem_map, List.getElem_finRange, List.getElem_range]
      have hk : k < r := by simpa using hk1
      simp only [hk, dite_true, Fin.cast_mk]
  rw [hmap]
  have hbd : ∀ (k : ℕ) (f : ℕ → ℕ), (∀ i, f i < 3) →
      ((List.range k).map (fun i => f i * 3 ^ i)).sum < 3 ^ k := by
    intro k
    induction k with
    | zero => intro _ _; simp
    | succ k ih =>
      intro f hf
      rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
      have h1 := ih f hf
      have h2 := hf k
      have hmul : f k * 3 ^ k ≤ 2 * 3 ^ k := Nat.mul_le_mul_right _ (by omega)
      have hpow : 3 ^ (k + 1) = 3 * 3 ^ k := by ring
      omega
  exact hbd r _ (fun j => by split_ifs with hj; exact ZMod.val_lt _; omega)

/-- Quotient-inversion reduction: if a family of actions closed under `invAction`
admits a dyadic cycle for every canonical quotient code `q` (`IsCanonicalQ`), then it
admits a dyadic cycle for every tree-gauged lift. -/
theorem reduce_to_canonicalQ (B : BaseKind) {A : Type*} [AddCommGroup A]
    (act : C3Action A) {b : ℕ}
    (hcanon : ∀ (act' : C3Action A), (act' = act ∨ act' = act.invAction) →
      ∀ (q : ℕ), BaseKind.IsCanonicalQ B.numChords q →
        ∀ a : Fin B.numChords → A,
          HasSmallDyadicCycle
            (voltageLift B.graph
              (gaugedVoltage B (fun i => (⟨a i, decodeQ B.numChords q i⟩ : SemidirectC3 act')))
              (gaugedVoltage_symm B _)).Adj b) :
    ∀ c : Fin B.numChords → SemidirectC3 act,
      HasSmallDyadicCycle
        (voltageLift B.graph (gaugedVoltage B c) (gaugedVoltage_symm B c)).Adj b := by
  intro c
  let a : Fin B.numChords → A := fun i => (c i).trans
  let e : Fin B.numChords → ZMod 3 := fun i => (c i).exp
  have hc_eq : c = fun i => ⟨a i, e i⟩ := funext fun i => rfl
  rw [hc_eq]
  let q := encodeQ e
  have hq_lt : q < 3 ^ B.numChords := encodeQ_lt e
  have hdec : decodeQ B.numChords q = e := decodeQ_encodeQ e
  cases hfind : BaseKind.firstNonzeroDigit B.numChords q with
  | none =>
    rw [← hdec]
    exact hcanon act (Or.inl rfl) q ⟨hq_lt, fun _ h => by rw [hfind] at h; cases h⟩ a
  | some idx =>
    have hmem : idx ∈ List.range B.numChords ∧ (BaseKind.qDigit q idx != 0) = true := by
      have h1 := List.find?_some hfind
      have h2 := List.mem_of_find?_eq_some hfind
      exact ⟨h2, h1⟩
    have hlt_dig : BaseKind.qDigit q idx < 3 := Nat.mod_lt _ (by omega)
    have hnz_dig : BaseKind.qDigit q idx ≠ 0 := by
      have := hmem.2; simpa using this
    by_cases h1 : BaseKind.qDigit q idx = 1
    · rw [← hdec]
      exact hcanon act (Or.inl rfl) q ⟨hq_lt, fun j hj => by
        rw [hfind] at hj; cases hj; exact h1⟩ a
    · have h2 : BaseKind.qDigit q idx = 2 := by omega
      let e' : Fin B.numChords → ZMod 3 := fun i => -(e i)
      let q' := encodeQ e'
      have hq'_lt : q' < 3 ^ B.numChords := encodeQ_lt e'
      have hdec' : decodeQ B.numChords q' = e' := decodeQ_encodeQ e'
      have hdig' : ∀ j : Fin B.numChords, BaseKind.qDigit q' j.val = (-(e j)).val := by
        intro j
        have h := congrFun hdec' j
        simp only [decodeQ, e'] at h
        have hlt1 : BaseKind.qDigit q' j.val < 3 := Nat.mod_lt _ (by omega)
        have hv := congrArg ZMod.val h
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt1] at hv
        exact hv
      have hdig : ∀ j : Fin B.numChords, BaseKind.qDigit q j.val = (e j).val := by
        intro j
        have h := congrFun hdec j
        simp only [decodeQ] at h
        have hlt1 : BaseKind.qDigit q j.val < 3 := Nat.mod_lt _ (by omega)
        have hv := congrArg ZMod.val h
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt1] at hv
        exact hv
      have hcanon' : BaseKind.IsCanonicalQ B.numChords q' := by
        refine ⟨hq'_lt, fun j hj => ?_⟩
        have hpred_eq : ∀ k ∈ List.range B.numChords,
            (BaseKind.qDigit q' k != 0) = (BaseKind.qDigit q k != 0) := by
          intro k hk
          rw [List.mem_range] at hk
          rw [hdig' ⟨k, hk⟩, hdig ⟨k, hk⟩]
          have hfin : e ⟨k, hk⟩ = 0 ∨ e ⟨k, hk⟩ = 1 ∨ e ⟨k, hk⟩ = 2 :=
            C3Action.zmod3_cases (e ⟨k, hk⟩)
          rcases hfin with h0 | h1' | h2'
          · rw [h0]; decide
          · rw [h1']; decide
          · rw [h2']; decide
        have hfind_eq : BaseKind.firstNonzeroDigit B.numChords q' =
            BaseKind.firstNonzeroDigit B.numChords q := by
          unfold BaseKind.firstNonzeroDigit
          have hcongr : ∀ (l : List ℕ) (p₁ p₂ : ℕ → Bool),
              (∀ x ∈ l, p₁ x = p₂ x) → l.find? p₁ = l.find? p₂ := by
            intro l p₁ p₂ h
            induction l with
            | nil => rfl
            | cons x xs ih =>
              simp only [List.find?_cons]
              rw [h x (List.mem_cons_self ..)]
              cases p₂ x
              · exact ih (fun y hy => h y (List.mem_cons_of_mem x hy))
              · rfl
          exact hcongr _ _ _ hpred_eq
        rw [hfind_eq, hfind] at hj
        cases hj
        have hidx_lt : idx < B.numChords := List.mem_range.1 hmem.1
        rw [hdig' ⟨idx, hidx_lt⟩]
        have he_val : (e ⟨idx, hidx_lt⟩).val = 2 := by rw [← hdig ⟨idx, hidx_lt⟩, h2]
        have he_eq : e ⟨idx, hidx_lt⟩ = 2 := by
          have : e ⟨idx, hidx_lt⟩ = 0 ∨ e ⟨idx, hidx_lt⟩ = 1 ∨ e ⟨idx, hidx_lt⟩ = 2 :=
            C3Action.zmod3_cases (e ⟨idx, hidx_lt⟩)
          rcases this with h0 | h1' | h2'
          · rw [h0] at he_val; exact absurd he_val (by decide)
          · rw [h1'] at he_val; exact absurd he_val (by decide)
          · exact h2'
        rw [he_eq]
        decide
      have hcyc' := hcanon act.invAction (Or.inr rfl) q' hcanon' a
      rw [hdec'] at hcyc'
      refine hasSmallDyadicCycle_of_injective_hom (gaugedVoltage_symm B _)
        (SemidirectC3.negExpHom act) (SemidirectC3.negExpHom_injective act) ?_ ?_
      · intro u v huv; rw [gaugedVoltage_symm B _ u v huv, map_inv]
      · have hlift :
            voltageLift B.graph
              (fun u v => SemidirectC3.negExpHom act
                (gaugedVoltage B (fun i => (⟨a i, e i⟩ : SemidirectC3 act)) u v))
              (by intro u v huv; rw [gaugedVoltage_symm B _ u v huv, map_inv]) =
            voltageLift B.graph
              (gaugedVoltage B (fun i => (⟨a i, e' i⟩ : SemidirectC3 act.invAction)))
              (gaugedVoltage_symm B _) := by
          ext x y
          have hpoint : ∀ u v : Fin B.numVerts,
              SemidirectC3.negExpHom act
                (gaugedVoltage B (fun i => (⟨a i, e i⟩ : SemidirectC3 act)) u v) =
              gaugedVoltage B (fun i => (⟨a i, e' i⟩ : SemidirectC3 act.invAction)) u v := by
            intro u v
            unfold gaugedVoltage
            split_ifs
            · cases B.chordIdxFin u.val v.val with
              | none => exact map_one _
              | some i => rfl
            · cases B.chordIdxFin v.val u.val with
              | none => exact map_one _
              | some i =>
                dsimp only
                rw [map_inv]
                rfl
          simp [voltageLift, hpoint]
        rw [hlift]
        exact hcyc'

end EGLinearC3
