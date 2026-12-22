import MathProofs.URMTreewidth.DP
import MathProofs.URMTreewidth.Counting

/-!
# End-to-End Signed Treewidth DP for Exact URM Counting

Formalizes the companion exact-counting theorem of PR #145 unconditionally at the repo pin:
1. `dpCountTable`, `dpSpectrumTable`, `urmCounter`, `urmSpectrum`, `urmMaxCount`: completely
   computable signed integer treewidth dynamic programs reusing the exact same canonical bag
   state space `BagState td.bag`, transitions (`IntroVStep`, `ForgetVStep`, `IntroEStep`,
   `JoinStep`), and `2^{O(t log(t+1))} · |T|` transition structure (`dpWork_le`) as `dpTable`.
2. `Deriv` and `ordSpace`: explicit derivation trees and inductive bottom-up pinned global
   weak-order witnesses, proving `sum_ordWitness_eq_derivSign` via `signed_sum_jointOrder2_pinned`.
3. Root bijection at `NiceTD.RootValid G t td` between derivation-witness pairs `(d, w)` and
   valid bridge-peeling weak-order pairs `(M, ω)` via `AgreesAt`, `extractRank`, `projDeriv`,
   `projOrdWitness`, and `agreesAt_unique`.
4. Unconditional headline counting theorems:
   - `urmSpectrum_eq_card_urm_size`: exact count of `k`-edge URMs for every `k : ℕ`,
   - `urmCounter_eq_card_urm`: exact total number of URMs of `G`,
   - `urmMaxCount_eq_card_max_urm`: exact number of maximum-cardinality URMs of `G`.
-/

namespace URMTreewidth

open Finset

section CountDPDefs

variable {V : Type*} [LinearOrder V]

/-- Computable signed treewidth DP table returning the exact integer signed-peeling sum over
subtree `td` at canonical bag state `s`. Its transition loops mirror `dpTable` identically
(total transition evaluations = `dpWork td ≤ td.nodeCount * dpStepBound t`). -/
def dpCountTable : (td : NiceTD V) → BagState td.bag → ℤ
  | .leaf => fun _ => 1
  | .introV v c => fun (s_p : BagState (insert v c.bag)) =>
      ∑ s_c : BagState c.bag, ∑ ι : MonoEmb s_c.numLevels s_p.numLevels,
        if IntroVStep v s_p s_c ι.1 then dpCountTable c s_c else 0
  | .forgetV v c => fun (s_p : BagState (c.bag.erase v)) =>
      if hv : v ∈ c.bag then
        ∑ s_c : BagState c.bag, ∑ ι : MonoEmb s_p.numLevels s_c.numLevels,
          if ForgetVStep v hv s_p s_c ι.1 then
            (-1 : ℤ) ^ (s_c.numLevels - s_p.numLevels) * dpCountTable c s_c
          else 0
      else 0
  | .introE u v c => fun (s_p : BagState c.bag) =>
      if hu : u ∈ c.bag then
        if hv : v ∈ c.bag then
          ∑ s_c : BagState c.bag, ∑ jo : JointOrder2 s_p.numLevels s_c.numLevels,
            ((if IntroEStep ⟨u, hu⟩ ⟨v, hv⟩ false s_p s_c jo then
                (-1 : ℤ) ^ ((jo.L : ℕ) - s_p.numLevels) * dpCountTable c s_c
              else 0) +
             (if IntroEStep ⟨u, hu⟩ ⟨v, hv⟩ true s_p s_c jo then
                (-1 : ℤ) ^ ((jo.L : ℕ) - s_p.numLevels + 1) * dpCountTable c s_c
              else 0))
        else 0
      else 0
  | .join a b => fun (s_p : BagState a.bag) =>
      if hbag : a.bag = b.bag then
        ∑ s_a : BagState a.bag, ∑ s_b : BagState b.bag,
          ∑ jo : JointOrder3 s_p.numLevels s_a.numLevels (s_b.cast hbag.symm).numLevels,
            if JoinStep s_p s_a (s_b.cast hbag.symm) jo then
              (-1 : ℤ) ^ ((jo.L : ℕ) - s_p.numLevels) *
                dpCountTable a s_a * dpCountTable b s_b
            else 0
      else 0

/-- Computable cardinality-indexed signed treewidth DP table returning the exact signed-peeling
sum restricted to matchings of size `k` in subtree `td` at bag state `s`. -/
def dpSpectrumTable : (td : NiceTD V) → BagState td.bag → ℕ → ℤ
  | .leaf => fun _ k => if k = 0 then 1 else 0
  | .introV v c => fun (s_p : BagState (insert v c.bag)) k =>
      ∑ s_c : BagState c.bag, ∑ ι : MonoEmb s_c.numLevels s_p.numLevels,
        if IntroVStep v s_p s_c ι.1 then dpSpectrumTable c s_c k else 0
  | .forgetV v c => fun (s_p : BagState (c.bag.erase v)) k =>
      if hv : v ∈ c.bag then
        ∑ s_c : BagState c.bag, ∑ ι : MonoEmb s_p.numLevels s_c.numLevels,
          if ForgetVStep v hv s_p s_c ι.1 then
            (-1 : ℤ) ^ (s_c.numLevels - s_p.numLevels) * dpSpectrumTable c s_c k
          else 0
      else 0
  | .introE u v c => fun (s_p : BagState c.bag) k =>
      if hu : u ∈ c.bag then
        if hv : v ∈ c.bag then
          ∑ s_c : BagState c.bag, ∑ jo : JointOrder2 s_p.numLevels s_c.numLevels,
            ((if IntroEStep ⟨u, hu⟩ ⟨v, hv⟩ false s_p s_c jo then
                (-1 : ℤ) ^ ((jo.L : ℕ) - s_p.numLevels) * dpSpectrumTable c s_c k
              else 0) +
             (if IntroEStep ⟨u, hu⟩ ⟨v, hv⟩ true s_p s_c jo then
                (-1 : ℤ) ^ ((jo.L : ℕ) - s_p.numLevels + 1) *
                  (if k = 0 then 0 else dpSpectrumTable c s_c (k - 1))
              else 0))
        else 0
      else 0
  | .join a b => fun (s_p : BagState a.bag) k =>
      if hbag : a.bag = b.bag then
        ∑ s_a : BagState a.bag, ∑ s_b : BagState b.bag,
          ∑ jo : JointOrder3 s_p.numLevels s_a.numLevels (s_b.cast hbag.symm).numLevels,
            if JoinStep s_p s_a (s_b.cast hbag.symm) jo then
              (-1 : ℤ) ^ ((jo.L : ℕ) - s_p.numLevels) *
                ∑ i ∈ Finset.range (k + 1),
                  dpSpectrumTable a s_a i * dpSpectrumTable b s_b (k - i)
            else 0
      else 0

/-- Computable exact total URM counter on a nice tree decomposition `td`. -/
def urmCounter (td : NiceTD V) : ℤ :=
  if h : td.bag = ∅ then dpCountTable td (BagState.empty.cast h.symm) else 0

/-- Computable exact `k`-edge URM counter on a nice tree decomposition `td`. -/
def urmSpectrum (td : NiceTD V) (k : ℕ) : ℤ :=
  if h : td.bag = ∅ then dpSpectrumTable td (BagState.empty.cast h.symm) k else 0

/-- Computable exact maximum-cardinality URM counter on a nice tree decomposition `td`. -/
def urmMaxCount (td : NiceTD V) : ℤ :=
  urmSpectrum td (urmOptimizer (fun _ => 1) td)

end CountDPDefs

section DerivAndOrd

universe u

variable {V : Type u} [LinearOrder V]

/-- Explicit valid local derivation tree rooted at `(td, s)`. -/
def Deriv : (td : NiceTD V) → BagState td.bag → Type u
  | .leaf => fun _ => PUnit.{u + 1}
  | .introV v c => fun (s_p : BagState (insert v c.bag)) =>
      Σ (s_c : BagState c.bag) (ι : MonoEmb s_c.numLevels s_p.numLevels),
        PLift (IntroVStep v s_p s_c ι.1) × Deriv c s_c
  | .forgetV v c => fun (s_p : BagState (c.bag.erase v)) =>
      Σ (hv : PLift (v ∈ c.bag)) (s_c : BagState c.bag)
        (ι : MonoEmb s_p.numLevels s_c.numLevels),
        PLift (ForgetVStep v hv.down s_p s_c ι.1) × Deriv c s_c
  | .introE u v c => fun (s_p : BagState c.bag) =>
      Σ (huv : PLift (u ∈ c.bag ∧ v ∈ c.bag)) (s_c : BagState c.bag)
        (jo : JointOrder2 s_p.numLevels s_c.numLevels) (pick : Bool),
        PLift (IntroEStep ⟨u, huv.down.1⟩ ⟨v, huv.down.2⟩ pick s_p s_c jo) × Deriv c s_c
  | .join a b => fun (s_p : BagState a.bag) =>
      Σ (hbag : PLift (a.bag = b.bag)) (s_a : BagState a.bag) (s_b : BagState b.bag)
        (jo : JointOrder3 s_p.numLevels s_a.numLevels (s_b.cast hbag.down.symm).numLevels),
        PLift (JoinStep s_p s_a (s_b.cast hbag.down.symm) jo) × Deriv a s_a × Deriv b s_b

instance instFintypeDeriv : (td : NiceTD V) → (s : BagState td.bag) →
    Fintype (Deriv td s)
  | .leaf => fun (_ : BagState ∅) => inferInstanceAs (Fintype PUnit.{u + 1})
  | .introV v c => fun (s_p : BagState (insert v c.bag)) =>
      @Sigma.instFintype _ _ (fun s_c =>
        @Sigma.instFintype _ _ (fun ι =>
          @instFintypeProd _ _ (PLift.fintypeProp (IntroVStep v s_p s_c ι.1))
            (instFintypeDeriv c s_c)) inferInstance) inferInstance
  | .forgetV v c => fun (s_p : BagState (c.bag.erase v)) =>
      @Sigma.instFintype _ _ (fun hv =>
        @Sigma.instFintype _ _ (fun s_c =>
          @Sigma.instFintype _ _ (fun ι =>
            @instFintypeProd _ _ (PLift.fintypeProp (ForgetVStep v hv.down s_p s_c ι.1))
              (instFintypeDeriv c s_c)) inferInstance) inferInstance)
        (PLift.fintypeProp (v ∈ c.bag))
  | .introE u v c => fun (s_p : BagState c.bag) =>
      @Sigma.instFintype _ _ (fun huv =>
        @Sigma.instFintype _ _ (fun s_c =>
          @Sigma.instFintype _ _ (fun jo =>
            @Sigma.instFintype _ _ (fun pick =>
              @instFintypeProd _ _
                (PLift.fintypeProp (IntroEStep ⟨u, huv.down.1⟩ ⟨v, huv.down.2⟩ pick s_p s_c jo))
                (instFintypeDeriv c s_c)) inferInstance) inferInstance) inferInstance)
        (PLift.fintypeProp (u ∈ c.bag ∧ v ∈ c.bag))
  | .join a b => fun (s_p : BagState a.bag) =>
      @Sigma.instFintype _ _ (fun hbag =>
        @Sigma.instFintype _ _ (fun s_a =>
          @Sigma.instFintype _ _ (fun s_b =>
            @Sigma.instFintype _ _ (fun jo =>
              @instFintypeProd _ _
                (PLift.fintypeProp (JoinStep s_p s_a (s_b.cast hbag.down.symm) jo))
                (@instFintypeProd _ _ (instFintypeDeriv a s_a) (instFintypeDeriv b s_b)))
              inferInstance) inferInstance) inferInstance)
        (PLift.fintypeProp (a.bag = b.bag))

/-- Number of edges chosen (`pick = true`) in a derivation `d`. -/
def derivEdgeCount : (td : NiceTD V) → {s : BagState td.bag} → Deriv td s → ℕ
  | .leaf, _, _ => 0
  | .introV _ c, _, ⟨_, _, _, dc⟩ => derivEdgeCount c dc
  | .forgetV _ c, _, ⟨_, _, _, _, dc⟩ => derivEdgeCount c dc
  | .introE _ _ c, _, ⟨_, _, _, pick, _, dc⟩ => derivEdgeCount c dc + if pick then 1 else 0
  | .join a b, _, ⟨_, _, _, _, _, da, db⟩ => derivEdgeCount a da + derivEdgeCount b db

/-- Product of local transition signs along a derivation `d`. -/
def derivSign : (td : NiceTD V) → {s : BagState td.bag} → Deriv td s → ℤ
  | .leaf, _, _ => 1
  | .introV _ c, _, ⟨_, _, _, dc⟩ => derivSign c dc
  | .forgetV _v c, (s_p : BagState (c.bag.erase _v)), ⟨_, s_c, _, _, dc⟩ =>
      (-1 : ℤ) ^ (s_c.numLevels - s_p.numLevels) * derivSign c dc
  | .introE _ _ c, (s_p : BagState c.bag), ⟨_, _, jo, pick, _, dc⟩ =>
      (-1 : ℤ) ^ ((jo.L : ℕ) - s_p.numLevels + if pick then 1 else 0) * derivSign c dc
  | .join a b, (s_p : BagState a.bag), ⟨_, _, _, jo, _, da, db⟩ =>
      (-1 : ℤ) ^ ((jo.L : ℕ) - s_p.numLevels) * derivSign a da * derivSign b db

private lemma sum_plift_prop {P : Prop} [Decidable P] {f : PLift P → ℤ}
    [Fintype (PLift P)] :
    ∑ h : PLift P, f h = if hp : P then f ⟨hp⟩ else 0 := by
  by_cases hp : P
  · simp only [hp, ↓reduceDIte]
    rw [Finset.sum_eq_single ⟨hp⟩]
    · intro x _ hne; exact False.elim (hne (by cases x; rfl))
    · intro h; exact False.elim (h (mem_univ _))
  · simp only [hp, ↓reduceDIte]
    exact Finset.sum_eq_zero fun x _ => False.elim (hp x.down)

private lemma sum_plift_prod {P : Prop} [Decidable P] {α : Type*} [Fintype α]
    [Fintype (PLift P)] (g : α → ℤ) :
    ∑ x : PLift P × α, g x.2 = if P then ∑ a : α, g a else 0 := by
  rw [Fintype.sum_prod_type, sum_plift_prop]
  by_cases hp : P <;> simp [hp]

private lemma sum_subtype_ite {α : Type*} [Fintype α] [DecidableEq α] (P : α → Prop)
    [DecidablePred P] (f : α → ℤ) :
    ∑ x : { a : α // P a }, f x.1 = ∑ a : α, if P a then f a else 0 := by
  rw [← Finset.sum_filter]
  exact Finset.sum_bij (fun x _ => x.1) (fun x _ => mem_filter.2 ⟨mem_univ _, x.2⟩)
    (fun _ _ _ _ h => Subtype.ext h)
    (fun a ha => ⟨⟨a, (mem_filter.1 ha).2⟩, mem_univ _, rfl⟩)
    (fun _ _ => rfl)

/-- Exact expansion of `dpCountTable` as the sum of `derivSign` over all derivations. -/
theorem dpCountTable_eq_sum_deriv : (td : NiceTD V) → (s : BagState td.bag) →
    dpCountTable td s = ∑ d : Deriv td s, derivSign td d
  | .leaf, _ => by
    change (1 : ℤ) = ∑ _d : PUnit.{u + 1}, (1 : ℤ)
    rw [Finset.sum_eq_single PUnit.unit]
    · intro x _ hne; exact False.elim (hne (by cases x; rfl))
    · intro h; exact False.elim (h (mem_univ _))
  | .introV v c, (s : BagState (insert v c.bag)) => by
    change (∑ s_c : BagState c.bag, ∑ ι : MonoEmb s_c.numLevels s.numLevels,
        if IntroVStep v s s_c ι.1 then dpCountTable c s_c else 0) =
      ∑ d : Σ (s_c : BagState c.bag) (ι : MonoEmb s_c.numLevels s.numLevels),
        PLift (IntroVStep v s s_c ι.1) × Deriv c s_c, derivSign c d.2.2.2
    simp only [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun s_c _ => Finset.sum_congr rfl fun ι _ => ?_
    rw [sum_plift_prod (g := fun dc => derivSign c dc), dpCountTable_eq_sum_deriv c s_c]
  | .forgetV v c, (s : BagState (c.bag.erase v)) => by
    change (if hv : v ∈ c.bag then
        ∑ s_c : BagState c.bag, ∑ ι : MonoEmb s.numLevels s_c.numLevels,
          if ForgetVStep v hv s s_c ι.1 then
            (-1 : ℤ) ^ (s_c.numLevels - s.numLevels) * dpCountTable c s_c
          else 0
      else 0) =
      ∑ d : Σ (hv : PLift (v ∈ c.bag)) (s_c : BagState c.bag)
        (ι : MonoEmb s.numLevels s_c.numLevels),
        PLift (ForgetVStep v hv.down s s_c ι.1) × Deriv c s_c,
        (-1 : ℤ) ^ (d.2.1.numLevels - s.numLevels) * derivSign c d.2.2.2.2
    simp only [Fintype.sum_sigma]
    rw [sum_plift_prop]
    split_ifs with hv
    · refine Finset.sum_congr rfl fun s_c _ => Finset.sum_congr rfl fun ι _ => ?_
      rw [sum_plift_prod (g := fun dc => (-1 : ℤ) ^ (s_c.numLevels - s.numLevels) * derivSign c dc)]
      rw [← Finset.mul_sum, dpCountTable_eq_sum_deriv c s_c]
    · rfl
  | .introE u v c, (s : BagState c.bag) => by
    change (if hu : u ∈ c.bag then
        if hv : v ∈ c.bag then
          ∑ s_c : BagState c.bag, ∑ jo : JointOrder2 s.numLevels s_c.numLevels,
            ((if IntroEStep ⟨u, hu⟩ ⟨v, hv⟩ false s s_c jo then
                (-1 : ℤ) ^ ((jo.L : ℕ) - s.numLevels) * dpCountTable c s_c
              else 0) +
             (if IntroEStep ⟨u, hu⟩ ⟨v, hv⟩ true s s_c jo then
                (-1 : ℤ) ^ ((jo.L : ℕ) - s.numLevels + 1) * dpCountTable c s_c
              else 0))
        else 0
      else 0) =
      ∑ d : Σ (huv : PLift (u ∈ c.bag ∧ v ∈ c.bag)) (s_c : BagState c.bag)
        (jo : JointOrder2 s.numLevels s_c.numLevels) (pick : Bool),
        PLift (IntroEStep ⟨u, huv.down.1⟩ ⟨v, huv.down.2⟩ pick s s_c jo) × Deriv c s_c,
        (-1 : ℤ) ^ ((d.2.2.1.L : ℕ) - s.numLevels + if d.2.2.2.1 then 1 else 0) *
          derivSign c d.2.2.2.2.2
    simp only [Fintype.sum_sigma]
    rw [sum_plift_prop]
    by_cases huv : u ∈ c.bag ∧ v ∈ c.bag
    · simp only [huv, ↓reduceDIte]
      refine Finset.sum_congr rfl fun s_c _ => Finset.sum_congr rfl fun jo _ => ?_
      rw [Fintype.sum_bool, add_comm]
      congr 1
      · simp only [↓reduceIte]
        rw [sum_plift_prod (g := fun dc =>
          (-1 : ℤ) ^ ((jo.L : ℕ) - s.numLevels + 1) * derivSign c dc)]
        rw [← Finset.mul_sum, dpCountTable_eq_sum_deriv c s_c]
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [sum_plift_prod (g := fun dc =>
          (-1 : ℤ) ^ ((jo.L : ℕ) - s.numLevels + 0) * derivSign c dc)]
        split_ifs
        · simp only [Nat.add_zero, ← Finset.mul_sum, dpCountTable_eq_sum_deriv c s_c]
        · rfl
    · simp only [huv, ↓reduceDIte]
      by_cases hu : u ∈ c.bag
      · have hv : v ∉ c.bag := fun hv => huv ⟨hu, hv⟩
        simp only [hu, hv, ↓reduceDIte]
      · simp only [hu, ↓reduceDIte]
  | .join a b, (s : BagState a.bag) => by
    change (if hbag : a.bag = b.bag then
        ∑ s_a : BagState a.bag, ∑ s_b : BagState b.bag,
          ∑ jo : JointOrder3 s.numLevels s_a.numLevels (s_b.cast hbag.symm).numLevels,
            if JoinStep s s_a (s_b.cast hbag.symm) jo then
              (-1 : ℤ) ^ ((jo.L : ℕ) - s.numLevels) *
                dpCountTable a s_a * dpCountTable b s_b
            else 0
      else 0) =
      ∑ d : Σ (hbag : PLift (a.bag = b.bag)) (s_a : BagState a.bag) (s_b : BagState b.bag)
        (jo : JointOrder3 s.numLevels s_a.numLevels (s_b.cast hbag.down.symm).numLevels),
        PLift (JoinStep s s_a (s_b.cast hbag.down.symm) jo) × Deriv a s_a × Deriv b s_b,
        (-1 : ℤ) ^ ((d.2.2.2.1.L : ℕ) - s.numLevels) *
          derivSign a d.2.2.2.2.2.1 * derivSign b d.2.2.2.2.2.2
    simp only [Fintype.sum_sigma]
    rw [sum_plift_prop]
    split_ifs with hbag
    · refine Finset.sum_congr rfl fun s_a _ => Finset.sum_congr rfl fun s_b _ =>
        Finset.sum_congr rfl fun jo _ => ?_
      rw [sum_plift_prod (g := fun p : Deriv a s_a × Deriv b s_b =>
        (-1 : ℤ) ^ ((jo.L : ℕ) - s.numLevels) * derivSign a p.1 * derivSign b p.2)]
      split_ifs with hstep
      · rw [Fintype.sum_prod_type, dpCountTable_eq_sum_deriv a s_a, dpCountTable_eq_sum_deriv b s_b]
        rw [Finset.mul_sum (a := (-1 : ℤ) ^ ((jo.L : ℕ) - s.numLevels)), Finset.sum_mul]
        refine Finset.sum_congr rfl fun da _ => ?_
        rw [Finset.mul_sum]
      · rfl
    · rfl

/-- Exact expansion of `dpSpectrumTable` as the cardinality-filtered sum over all derivations. -/
theorem dpSpectrumTable_eq_sum_deriv : (td : NiceTD V) → (s : BagState td.bag) → (k : ℕ) →
    dpSpectrumTable td s k =
      ∑ d : Deriv td s, if derivEdgeCount td d = k then derivSign td d else 0
  | .leaf, _, k => by
    change (if k = 0 then (1 : ℤ) else 0) = ∑ _d : PUnit.{u + 1}, if 0 = k then (1 : ℤ) else 0
    rw [Finset.sum_eq_single PUnit.unit]
    · simp only [eq_comm]
    · intro x _ hne; exact False.elim (hne (by cases x; rfl))
    · intro h; exact False.elim (h (mem_univ _))
  | .introV v c, (s : BagState (insert v c.bag)), k => by
    change (∑ s_c : BagState c.bag, ∑ ι : MonoEmb s_c.numLevels s.numLevels,
        if IntroVStep v s s_c ι.1 then dpSpectrumTable c s_c k else 0) =
      ∑ d : Σ (s_c : BagState c.bag) (ι : MonoEmb s_c.numLevels s.numLevels),
        PLift (IntroVStep v s s_c ι.1) × Deriv c s_c,
        if derivEdgeCount c d.2.2.2 = k then derivSign c d.2.2.2 else 0
    simp only [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun s_c _ => Finset.sum_congr rfl fun ι _ => ?_
    rw [sum_plift_prod (g := fun dc =>
      if derivEdgeCount c dc = k then derivSign c dc else 0), dpSpectrumTable_eq_sum_deriv c s_c k]
  | .forgetV v c, (s : BagState (c.bag.erase v)), k => by
    change (if hv : v ∈ c.bag then
        ∑ s_c : BagState c.bag, ∑ ι : MonoEmb s.numLevels s_c.numLevels,
          if ForgetVStep v hv s s_c ι.1 then
            (-1 : ℤ) ^ (s_c.numLevels - s.numLevels) * dpSpectrumTable c s_c k
          else 0
      else 0) =
      ∑ d : Σ (hv : PLift (v ∈ c.bag)) (s_c : BagState c.bag)
        (ι : MonoEmb s.numLevels s_c.numLevels),
        PLift (ForgetVStep v hv.down s s_c ι.1) × Deriv c s_c,
        if derivEdgeCount c d.2.2.2.2 = k then
          (-1 : ℤ) ^ (d.2.1.numLevels - s.numLevels) * derivSign c d.2.2.2.2
        else 0
    simp only [Fintype.sum_sigma]
    rw [sum_plift_prop]
    split_ifs with hv
    · refine Finset.sum_congr rfl fun s_c _ => Finset.sum_congr rfl fun ι _ => ?_
      rw [sum_plift_prod (g := fun dc =>
        if derivEdgeCount c dc = k then
          (-1 : ℤ) ^ (s_c.numLevels - s.numLevels) * derivSign c dc
        else 0)]
      split_ifs with hstep
      · rw [dpSpectrumTable_eq_sum_deriv c s_c k, Finset.mul_sum]
        refine Finset.sum_congr rfl fun dc _ => ?_
        split_ifs <;> ring
      · rfl
    · rfl
  | .introE u v c, (s : BagState c.bag), k => by
    change (if hu : u ∈ c.bag then
        if hv : v ∈ c.bag then
          ∑ s_c : BagState c.bag, ∑ jo : JointOrder2 s.numLevels s_c.numLevels,
            ((if IntroEStep ⟨u, hu⟩ ⟨v, hv⟩ false s s_c jo then
                (-1 : ℤ) ^ ((jo.L : ℕ) - s.numLevels) * dpSpectrumTable c s_c k
              else 0) +
             (if IntroEStep ⟨u, hu⟩ ⟨v, hv⟩ true s s_c jo then
                (-1 : ℤ) ^ ((jo.L : ℕ) - s.numLevels + 1) *
                  (if k = 0 then 0 else dpSpectrumTable c s_c (k - 1))
              else 0))
        else 0
      else 0) =
      ∑ d : Σ (huv : PLift (u ∈ c.bag ∧ v ∈ c.bag)) (s_c : BagState c.bag)
        (jo : JointOrder2 s.numLevels s_c.numLevels) (pick : Bool),
        PLift (IntroEStep ⟨u, huv.down.1⟩ ⟨v, huv.down.2⟩ pick s s_c jo) × Deriv c s_c,
        if derivEdgeCount c d.2.2.2.2.2 + (if d.2.2.2.1 then 1 else 0) = k then
          (-1 : ℤ) ^ ((d.2.2.1.L : ℕ) - s.numLevels + if d.2.2.2.1 then 1 else 0) *
            derivSign c d.2.2.2.2.2
        else 0
    simp only [Fintype.sum_sigma]
    rw [sum_plift_prop]
    by_cases huv : u ∈ c.bag ∧ v ∈ c.bag
    · simp only [huv, ↓reduceDIte]
      refine Finset.sum_congr rfl fun s_c _ => Finset.sum_congr rfl fun jo _ => ?_
      rw [Fintype.sum_bool, add_comm]
      congr 1
      · simp only [↓reduceIte]
        rw [sum_plift_prod (g := fun dc =>
          if derivEdgeCount c dc + 1 = k then
            (-1 : ℤ) ^ ((jo.L : ℕ) - s.numLevels + 1) * derivSign c dc
          else 0)]
        by_cases hstep : IntroEStep ⟨u, huv.1⟩ ⟨v, huv.2⟩ true s s_c jo
        · simp only [hstep, ↓reduceIte]
          cases k with
          | zero =>
            simp only [↓reduceIte, mul_zero]
            symm
            refine Finset.sum_eq_zero fun dc _ => ?_
            have hne : derivEdgeCount c dc + 1 ≠ 0 := Nat.succ_ne_zero _
            simp only [hne, ↓reduceIte]
          | succ m =>
            simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel,
              dpSpectrumTable_eq_sum_deriv c s_c m, Finset.mul_sum]
            refine Finset.sum_congr rfl fun dc _ => ?_
            have hiff : derivEdgeCount c dc + 1 = m + 1 ↔ derivEdgeCount c dc = m :=
              Nat.add_right_cancel_iff
            by_cases hm : derivEdgeCount c dc = m
            · simp only [hm, ↓reduceIte]
            · have hm' : derivEdgeCount c dc + 1 ≠ m + 1 := fun h => hm (hiff.1 h)
              simp only [hm, hm', ↓reduceIte, mul_zero]
        · simp only [hstep, ↓reduceIte]
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [sum_plift_prod (g := fun dc =>
          if derivEdgeCount c dc + 0 = k then
            (-1 : ℤ) ^ ((jo.L : ℕ) - s.numLevels + 0) * derivSign c dc
          else 0)]
        split_ifs with hstep
        · rw [dpSpectrumTable_eq_sum_deriv c s_c k, Finset.mul_sum]
          refine Finset.sum_congr rfl fun dc _ => ?_
          simp only [Nat.add_zero]
          split_ifs <;> ring
        · rfl
    · simp only [huv, ↓reduceDIte]
      by_cases hu : u ∈ c.bag
      · have hv : v ∉ c.bag := fun hv => huv ⟨hu, hv⟩
        simp only [hu, hv, ↓reduceDIte]
      · simp only [hu, ↓reduceDIte]
  | .join a b, (s : BagState a.bag), k => by
    change (if hbag : a.bag = b.bag then
        ∑ s_a : BagState a.bag, ∑ s_b : BagState b.bag,
          ∑ jo : JointOrder3 s.numLevels s_a.numLevels (s_b.cast hbag.symm).numLevels,
            if JoinStep s s_a (s_b.cast hbag.symm) jo then
              (-1 : ℤ) ^ ((jo.L : ℕ) - s.numLevels) *
                ∑ i ∈ Finset.range (k + 1),
                  dpSpectrumTable a s_a i * dpSpectrumTable b s_b (k - i)
            else 0
      else 0) =
      ∑ d : Σ (hbag : PLift (a.bag = b.bag)) (s_a : BagState a.bag) (s_b : BagState b.bag)
        (jo : JointOrder3 s.numLevels s_a.numLevels (s_b.cast hbag.down.symm).numLevels),
        PLift (JoinStep s s_a (s_b.cast hbag.down.symm) jo) × Deriv a s_a × Deriv b s_b,
        if derivEdgeCount a d.2.2.2.2.2.1 + derivEdgeCount b d.2.2.2.2.2.2 = k then
          (-1 : ℤ) ^ ((d.2.2.2.1.L : ℕ) - s.numLevels) *
            derivSign a d.2.2.2.2.2.1 * derivSign b d.2.2.2.2.2.2
        else 0
    simp only [Fintype.sum_sigma]
    rw [sum_plift_prop]
    split_ifs with hbag
    · refine Finset.sum_congr rfl fun s_a _ => Finset.sum_congr rfl fun s_b _ =>
        Finset.sum_congr rfl fun jo _ => ?_
      rw [sum_plift_prod (g := fun p : Deriv a s_a × Deriv b s_b =>
        if derivEdgeCount a p.1 + derivEdgeCount b p.2 = k then
          (-1 : ℤ) ^ ((jo.L : ℕ) - s.numLevels) * derivSign a p.1 * derivSign b p.2
        else 0)]
      split_ifs with hstep
      · rw [Fintype.sum_prod_type]
        have hconv :
            ∑ i ∈ Finset.range (k + 1), dpSpectrumTable a s_a i * dpSpectrumTable b s_b (k - i) =
            ∑ da : Deriv a s_a, ∑ db : Deriv b s_b,
              if derivEdgeCount a da + derivEdgeCount b db = k then
                derivSign a da * derivSign b db
              else 0 := by
          have h1 :
              ∑ i ∈ Finset.range (k + 1),
                dpSpectrumTable a s_a i * dpSpectrumTable b s_b (k - i) =
              ∑ i ∈ Finset.range (k + 1),
                ∑ da : Deriv a s_a, ∑ db : Deriv b s_b,
                  (if derivEdgeCount a da = i then derivSign a da else 0) *
                  (if derivEdgeCount b db = k - i then derivSign b db else 0) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [dpSpectrumTable_eq_sum_deriv a s_a i, dpSpectrumTable_eq_sum_deriv b s_b (k - i),
              Finset.sum_mul]
            refine Finset.sum_congr rfl fun da _ => Finset.mul_sum _ _ _
          rw [h1, Finset.sum_comm]
          refine Finset.sum_congr rfl fun da _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun db _ => ?_
          by_cases hsum : derivEdgeCount a da + derivEdgeCount b db = k
          · simp only [hsum, ↓reduceIte]
            have hmem : derivEdgeCount a da ∈ Finset.range (k + 1) :=
              Finset.mem_range.2 (by omega)
            rw [Finset.sum_eq_single (derivEdgeCount a da)]
            · have hsub : k - derivEdgeCount a da = derivEdgeCount b db := by omega
              simp only [hsub, ↓reduceIte]
            · intro i _ hne
              have hne' : derivEdgeCount a da ≠ i := hne.symm
              simp only [hne', ↓reduceIte, zero_mul]
            · intro h; exact False.elim (h hmem)
          · simp only [hsum, ↓reduceIte]
            refine Finset.sum_eq_zero fun i hi => ?_
            have hik : i ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
            by_cases ha : derivEdgeCount a da = i
            · have hb : derivEdgeCount b db ≠ k - i := by omega
              simp only [ha, hb, ↓reduceIte, mul_zero]
            · simp only [ha, ↓reduceIte, zero_mul]
        rw [hconv, Finset.mul_sum]
        refine Finset.sum_congr rfl fun da _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun db _ => ?_
        split_ifs <;> ring
      · rfl
    · rfl

/-- Bundled finite witness space of global weak orders over a derivation whose boundary has `m`
canonical levels. -/
structure OrdSpace (m : ℕ) where
  Carrier : Type
  len : Carrier → ℕ
  rho : (x : Carrier) → Fin m → Fin (len x)
  rho_mono : ∀ x, StrictMono (rho x)
  fintype : Fintype Carrier

/-- Inductive space of pinned global weak-order interleavings over a derivation `d`. -/
noncomputable def ordSpace : (td : NiceTD V) → {s : BagState td.bag} → Deriv td s →
    OrdSpace s.numLevels
  | .leaf, (s : BagState ∅), _ =>
      have h0 : s.numLevels = 0 := by
        change s.1.1.val = 0
        have := s.1.1.isLt; simp only [card_empty] at this; omega
      { Carrier := Unit
        len := fun _ => 0
        rho := fun _ i => Fin.elim0 (h0 ▸ i)
        rho_mono := fun _ i => Fin.elim0 (h0 ▸ i)
        fintype := inferInstance }
  | .introV v c, (s_p : BagState (insert v c.bag)), ⟨_, ι, _, dc⟩ =>
      let oc := ordSpace c dc
      { Carrier := Σ wc : oc.Carrier,
          { jo : JointOrder2 (oc.len wc) s_p.numLevels // IsPinned (oc.rho wc) ι.1 jo }
        len := fun w => w.2.1.L.val
        rho := fun w => w.2.1.ι₂
        rho_mono := fun w => w.2.1.mono₂
        fintype := @Sigma.instFintype _ _
          (fun _ => @Subtype.fintype _ _ (instDecidableIsPinned _ _) _) oc.fintype }
  | .forgetV v c, (_ : BagState (c.bag.erase v)), ⟨_, _, ι, _, dc⟩ =>
      let oc := ordSpace c dc
      { Carrier := oc.Carrier
        len := oc.len
        rho := fun w => oc.rho w ∘ ι.1
        rho_mono := fun w => (oc.rho_mono w).comp ι.2
        fintype := oc.fintype }
  | .introE _ _ c, (_ : BagState c.bag), ⟨_, _, jo, _, _, dc⟩ =>
      let oc := ordSpace c dc
      { Carrier := Σ wc : oc.Carrier,
          { jog : JointOrder2 (oc.len wc) jo.L.val // IsPinned (oc.rho wc) jo.ι₂ jog }
        len := fun w => w.2.1.L.val
        rho := fun w => w.2.1.ι₂ ∘ jo.ι₁
        rho_mono := fun w => w.2.1.mono₂.comp jo.mono₁
        fintype := @Sigma.instFintype _ _
          (fun _ => @Subtype.fintype _ _ (instDecidableIsPinned _ _) _) oc.fintype }
  | .join a b, (_ : BagState a.bag), ⟨⟨hbag⟩, _, s_b, jo, _, da, db⟩ =>
      let oa := ordSpace a da
      let ob := ordSpace b db
      let hLb : s_b.numLevels = (s_b.cast hbag.symm).numLevels :=
        (BagState.cast_numLevels hbag.symm s_b).symm
      { Carrier := Σ (wa : oa.Carrier) (wb : ob.Carrier)
          (jo1 : { j : JointOrder2 (oa.len wa) jo.L.val //
              IsPinned (oa.rho wa) jo.ι₂ j }),
          { j : JointOrder2 jo1.1.L.val (ob.len wb) //
              IsPinned (jo1.1.ι₂ ∘ jo.ι₃ ∘ Fin.cast hLb) (ob.rho wb) j }
        len := fun w => w.2.2.2.1.L.val
        rho := fun w => w.2.2.2.1.ι₁ ∘ w.2.2.1.1.ι₂ ∘ jo.ι₁
        rho_mono := fun w => (w.2.2.2.1.mono₁.comp w.2.2.1.1.mono₂).comp jo.mono₁
        fintype := @Sigma.instFintype _ _ (fun _ =>
          @Sigma.instFintype _ _ (fun _ =>
            @Sigma.instFintype _ _ (fun _ => @Subtype.fintype _ _ (instDecidableIsPinned _ _) _)
              (@Subtype.fintype _ _ (instDecidableIsPinned _ _) _)) ob.fintype) oa.fintype }

private lemma le_of_strictMono_fin {m n : ℕ} {f : Fin m → Fin n} (hf : StrictMono f) : m ≤ n := by
  have := Fintype.card_le_of_injective f hf.injective
  simpa only [Fintype.card_fin] using this

/-- Join-node step of `sum_ordWitness_eq_derivSign`, factored abstractly over `OrdSpace`. -/
private lemma sum_ordWitness_eq_derivSign_join {m_p m_a m_b m_b' : ℕ}
    (e_a e_b : ℕ) (sig_a sig_b : ℤ) (oa : OrdSpace m_a) (ob : OrdSpace m_b)
    (hLb : m_b = m_b') (jo : JointOrder3 m_p m_a m_b')
    (iha : let _ : Fintype oa.Carrier := oa.fintype
      ∑ w : oa.Carrier, (-1 : ℤ) ^ (e_a + oa.len w + m_a) = sig_a)
    (ihb : let _ : Fintype ob.Carrier := ob.fintype
      ∑ w : ob.Carrier, (-1 : ℤ) ^ (e_b + ob.len w + m_b) = sig_b) :
    let _ : Fintype oa.Carrier := oa.fintype
    let _ : Fintype ob.Carrier := ob.fintype
    ∑ w : (Σ (wa : oa.Carrier) (wb : ob.Carrier)
      (jo1 : { j : JointOrder2 (oa.len wa) jo.L.val // IsPinned (oa.rho wa) jo.ι₂ j }),
      { j : JointOrder2 jo1.1.L.val (ob.len wb) //
          IsPinned (jo1.1.ι₂ ∘ jo.ι₃ ∘ Fin.cast hLb) (ob.rho wb) j }),
      (-1 : ℤ) ^ (e_a + e_b + w.2.2.2.1.L.val + m_p) =
    (-1 : ℤ) ^ ((jo.L : ℕ) - m_p) * sig_a * sig_b := by
  let _ : Fintype oa.Carrier := oa.fintype
  let _ : Fintype ob.Carrier := ob.fintype
  dsimp only at iha ihb ⊢
  rw [Fintype.sum_sigma, ← iha, ← ihb,
    Finset.mul_sum (a := (-1 : ℤ) ^ ((jo.L : ℕ) - m_p)), Finset.sum_mul]
  refine Finset.sum_congr rfl fun wa _ => ?_
  rw [Fintype.sum_sigma, Finset.mul_sum]
  refine Finset.sum_congr rfl fun wb _ => ?_
  rw [Fintype.sum_sigma]
  have hinner : ∀ jo1 : { j : JointOrder2 (oa.len wa) jo.L.val //
      IsPinned (oa.rho wa) jo.ι₂ j },
      ∑ jo2 : { j : JointOrder2 jo1.1.L.val (ob.len wb) //
          IsPinned (jo1.1.ι₂ ∘ jo.ι₃ ∘ Fin.cast hLb) (ob.rho wb) j },
        (-1 : ℤ) ^ (e_a + e_b + jo2.1.L.val + m_p) =
      (-1 : ℤ) ^ (e_a + e_b + m_p + ob.len wb + m_b) * (-1 : ℤ) ^ (jo1.1.L : ℕ) := by
    intro jo1
    have hpull :
        ∑ jo2 : { j : JointOrder2 jo1.1.L.val (ob.len wb) //
            IsPinned (jo1.1.ι₂ ∘ jo.ι₃ ∘ Fin.cast hLb) (ob.rho wb) j },
          (-1 : ℤ) ^ (e_a + e_b + jo2.1.L.val + m_p) =
        (-1 : ℤ) ^ (e_a + e_b + m_p) *
          ∑ jo2 : { j : JointOrder2 jo1.1.L.val (ob.len wb) //
              IsPinned (jo1.1.ι₂ ∘ jo.ι₃ ∘ Fin.cast hLb) (ob.rho wb) j },
            (-1 : ℤ) ^ (jo2.1.L : ℕ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun jo2 _ => ?_
      have hexp : e_a + e_b + jo2.1.L.val + m_p = (e_a + e_b + m_p) + jo2.1.L.val := by omega
      rw [hexp, pow_add]
    have hmono_pin : StrictMono (jo1.1.ι₂ ∘ jo.ι₃ ∘ Fin.cast hLb) :=
      jo1.1.mono₂.comp (jo.mono₃.comp fun _ _ h => h)
    rw [hpull, sum_subtype_ite (P := IsPinned (jo1.1.ι₂ ∘ jo.ι₃ ∘ Fin.cast hLb) (ob.rho wb))
        (f := fun j => (-1 : ℤ) ^ (j.L : ℕ)),
      signed_sum_jointOrder2_pinned m_b _ (ob.rho wb) hmono_pin (ob.rho_mono wb)]
    have hle_b : m_b ≤ jo1.1.L.val + ob.len wb :=
      (le_of_strictMono_fin (ob.rho_mono wb)).trans (Nat.le_add_left _ _)
    rw [neg_one_pow_sub hle_b, ← pow_add, ← pow_add]
    congr 1; omega
  have hrewrite :
      ∑ jo1 : { j : JointOrder2 (oa.len wa) jo.L.val // IsPinned (oa.rho wa) jo.ι₂ j },
        ∑ jo2 : { j : JointOrder2 jo1.1.L.val (ob.len wb) //
            IsPinned (jo1.1.ι₂ ∘ jo.ι₃ ∘ Fin.cast hLb) (ob.rho wb) j },
          (-1 : ℤ) ^ (e_a + e_b + jo2.1.L.val + m_p) =
      (-1 : ℤ) ^ (e_a + e_b + m_p + ob.len wb + m_b) *
        ∑ jo1 : { j : JointOrder2 (oa.len wa) jo.L.val // IsPinned (oa.rho wa) jo.ι₂ j },
          (-1 : ℤ) ^ (jo1.1.L : ℕ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun jo1 _ => hinner jo1
  rw [hrewrite, sum_subtype_ite (P := IsPinned (oa.rho wa) jo.ι₂)
      (f := fun j => (-1 : ℤ) ^ (j.L : ℕ)),
    signed_sum_jointOrder2_pinned m_a (oa.rho wa) jo.ι₂ (oa.rho_mono wa) jo.mono₂]
  have hle_a : m_a ≤ oa.len wa + jo.L.val :=
    (le_of_strictMono_fin (oa.rho_mono wa)).trans (Nat.le_add_right _ _)
  have hle_p : m_p ≤ jo.L.val := le_of_strictMono_fin jo.mono₁
  rw [neg_one_pow_sub hle_a, neg_one_pow_sub hle_p, ← pow_add, ← pow_add, ← pow_add]
  congr 1; omega

/-- **Signed Order-Witness Contraction**: for every derivation `d : Deriv td s`, summing
`(-1)^(derivEdgeCount td d + w.len + s.numLevels)` over all pinned global order witnesses
`w : (ordSpace td d).Carrier` collapses exactly to `derivSign td d`. -/
theorem sum_ordWitness_eq_derivSign : (td : NiceTD V) → (s : BagState td.bag) → (d : Deriv td s) →
    let _ := (ordSpace td d).fintype
    ∑ w : (ordSpace td d).Carrier,
      (-1 : ℤ) ^ (derivEdgeCount td d + (ordSpace td d).len w + s.numLevels) =
    derivSign td d
  | .leaf, (s : BagState ∅), _ => by
    have h0 : s.numLevels = 0 := by
      change s.1.1.val = 0
      have := s.1.1.isLt; simp only [card_empty] at this; omega
    change (∑ _w : Unit, (-1 : ℤ) ^ (0 + 0 + s.numLevels)) = 1
    rw [h0]; simp
  | .introV v c, (s : BagState (insert v c.bag)), ⟨s_c, ι, _, dc⟩ => by
    let oc := ordSpace c dc
    let _ : Fintype oc.Carrier := oc.fintype
    change (∑ w : Σ wc : oc.Carrier,
        { jo : JointOrder2 (oc.len wc) s.numLevels // IsPinned (oc.rho wc) ι.1 jo },
      (-1 : ℤ) ^ (derivEdgeCount c dc + w.2.1.L.val + s.numLevels)) = derivSign c dc
    rw [Fintype.sum_sigma, ← sum_ordWitness_eq_derivSign c s_c dc]
    refine Finset.sum_congr rfl fun wc _ => ?_
    have hpull :
        ∑ jo : { j : JointOrder2 (oc.len wc) s.numLevels // IsPinned (oc.rho wc) ι.1 j },
          (-1 : ℤ) ^ (derivEdgeCount c dc + jo.1.L.val + s.numLevels) =
        (-1 : ℤ) ^ (derivEdgeCount c dc + s.numLevels) *
          ∑ jo : { j : JointOrder2 (oc.len wc) s.numLevels // IsPinned (oc.rho wc) ι.1 j },
            (-1 : ℤ) ^ (jo.1.L : ℕ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun jo _ => ?_
      have hexp : derivEdgeCount c dc + jo.1.L.val + s.numLevels =
          (derivEdgeCount c dc + s.numLevels) + jo.1.L.val := by omega
      rw [hexp, pow_add]
    rw [hpull, sum_subtype_ite (P := IsPinned (oc.rho wc) ι.1)
        (f := fun j => (-1 : ℤ) ^ (j.L : ℕ)),
      signed_sum_jointOrder2_pinned s_c.numLevels (oc.rho wc) ι.1 (oc.rho_mono wc) ι.2]
    have hle : s_c.numLevels ≤ oc.len wc + s.numLevels :=
      (le_of_strictMono_fin (oc.rho_mono wc)).trans (Nat.le_add_right _ _)
    rw [neg_one_pow_sub hle, ← pow_add]
    have h2 : derivEdgeCount c dc + s.numLevels + (oc.len wc + s.numLevels + s_c.numLevels) =
        (derivEdgeCount c dc + oc.len wc + s_c.numLevels) + 2 * s.numLevels := by omega
    rw [h2, pow_add, pow_mul]; norm_num; rfl
  | .forgetV v c, (s : BagState (c.bag.erase v)), ⟨_, s_c, ι, _, dc⟩ => by
    let oc := ordSpace c dc
    let _ : Fintype oc.Carrier := oc.fintype
    change (∑ w : oc.Carrier, (-1 : ℤ) ^ (derivEdgeCount c dc + oc.len w + s.numLevels)) =
      (-1 : ℤ) ^ (s_c.numLevels - s.numLevels) * derivSign c dc
    rw [← sum_ordWitness_eq_derivSign c s_c dc, Finset.mul_sum]
    have hle : s.numLevels ≤ s_c.numLevels := le_of_strictMono_fin ι.2
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [neg_one_pow_sub hle, ← pow_add]
    have h2 : s_c.numLevels + s.numLevels + (derivEdgeCount c dc + oc.len w + s_c.numLevels) =
        (derivEdgeCount c dc + oc.len w + s.numLevels) + 2 * s_c.numLevels := by omega
    rw [h2, pow_add _ (derivEdgeCount c dc + oc.len w + s.numLevels) (2 * s_c.numLevels), pow_mul]
    norm_num
  | .introE _ _ c, (s : BagState c.bag), ⟨_, s_c, jo, pick, _, dc⟩ => by
    let oc := ordSpace c dc
    let _ : Fintype oc.Carrier := oc.fintype
    let ep := if pick then 1 else 0
    change (∑ w : Σ wc : oc.Carrier,
        { jog : JointOrder2 (oc.len wc) jo.L.val // IsPinned (oc.rho wc) jo.ι₂ jog },
      (-1 : ℤ) ^ (derivEdgeCount c dc + ep + w.2.1.L.val + s.numLevels)) =
      (-1 : ℤ) ^ ((jo.L : ℕ) - s.numLevels + ep) * derivSign c dc
    rw [Fintype.sum_sigma, ← sum_ordWitness_eq_derivSign c s_c dc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun wc _ => ?_
    have hpull :
        ∑ jog : { j : JointOrder2 (oc.len wc) jo.L.val // IsPinned (oc.rho wc) jo.ι₂ j },
          (-1 : ℤ) ^ (derivEdgeCount c dc + ep + jog.1.L.val + s.numLevels) =
        (-1 : ℤ) ^ (derivEdgeCount c dc + ep + s.numLevels) *
          ∑ jog : { j : JointOrder2 (oc.len wc) jo.L.val // IsPinned (oc.rho wc) jo.ι₂ j },
            (-1 : ℤ) ^ (jog.1.L : ℕ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun jog _ => ?_
      have hexp : derivEdgeCount c dc + ep + jog.1.L.val + s.numLevels =
          (derivEdgeCount c dc + ep + s.numLevels) + jog.1.L.val := by omega
      rw [hexp, pow_add]
    rw [hpull, sum_subtype_ite (P := IsPinned (oc.rho wc) jo.ι₂)
        (f := fun j => (-1 : ℤ) ^ (j.L : ℕ)),
      signed_sum_jointOrder2_pinned s_c.numLevels (oc.rho wc) jo.ι₂ (oc.rho_mono wc) jo.mono₂]
    have hle1 : s_c.numLevels ≤ oc.len wc + jo.L.val :=
      (le_of_strictMono_fin (oc.rho_mono wc)).trans (Nat.le_add_right _ _)
    have hle2 : s.numLevels ≤ jo.L.val := le_of_strictMono_fin jo.mono₁
    rw [neg_one_pow_sub hle1, pow_add _ (jo.L.val - s.numLevels) ep, neg_one_pow_sub hle2,
      ← pow_add, ← pow_add, ← pow_add]
    have h2 : derivEdgeCount c dc + ep + s.numLevels + (oc.len wc + jo.L.val + s_c.numLevels) =
        jo.L.val + s.numLevels + ep + (derivEdgeCount c dc + oc.len wc + s_c.numLevels) := by
      omega
    rw [h2]
  | .join a b, (_ : BagState a.bag), ⟨⟨hbag⟩, s_a, s_b, jo, _, da, db⟩ =>
    sum_ordWitness_eq_derivSign_join (derivEdgeCount a da) (derivEdgeCount b db)
      (derivSign a da) (derivSign b db) (ordSpace a da) (ordSpace b db)
      (BagState.cast_numLevels hbag.symm s_b).symm jo
      (sum_ordWitness_eq_derivSign a s_a da) (sum_ordWitness_eq_derivSign b s_b db)

end DerivAndOrd

section UniqueHelpers

/-- Two strictly monotone maps from `Fin m` and `Fin n` to `ℚ` with equal ranges have `m = n`
and agree up to `Fin.cast`. -/
lemma strictMono_rat_unique {m n : ℕ} {f : Fin m → ℚ} {g : Fin n → ℚ}
    (hf : StrictMono f) (hg : StrictMono g)
    (hr : ∀ q : ℚ, (∃ i, f i = q) ↔ (∃ j, g j = q)) :
    ∃ hmn : m = n, ∀ i : Fin m, f i = g (i.cast hmn) := by
  have himg : Finset.univ.image f = Finset.univ.image g := by
    ext q; simp only [mem_image, mem_univ, true_and]; exact hr q
  have hmn : m = n := by
    have h1 := card_image_of_injective (Finset.univ : Finset (Fin m)) hf.injective
    have h2 := card_image_of_injective (Finset.univ : Finset (Fin n)) hg.injective
    rw [Finset.card_univ, Fintype.card_fin] at h1 h2
    have hcard := congrArg Finset.card himg
    rw [h1, h2] at hcard
    exact hcard
  refine ⟨hmn, ?_⟩
  subst hmn
  suffices h : ∀ (r : ℕ) (i : Fin m), i.val = r → f i = g i from fun i => h i.val i rfl
  intro r
  induction r using Nat.strong_induction_on with
  | h r ih =>
    intro i hi
    obtain ⟨j, hj⟩ := (hr (f i)).1 ⟨i, rfl⟩
    rcases lt_trichotomy j i with hlt | rfl | hgt
    · have := (ih j.val (hi ▸ hlt) j rfl).trans hj
      exact False.elim ((ne_of_lt (hf hlt)) this)
    · exact hj.symm
    · obtain ⟨k, hk⟩ := (hr (g i)).2 ⟨i, rfl⟩
      rcases lt_trichotomy k i with hklt | rfl | hkgt
      · have := (ih k.val (hi ▸ hklt) k rfl).symm.trans hk
        exact False.elim ((ne_of_lt (hg hklt)) this)
      · exact hk
      · exact False.elim ((not_lt_of_gt (hf hkgt)) (hk.symm ▸ hj ▸ hg hgt))

/-- Two canonical `BagState B` sharing `sat`, `matchedIn`, and rational images of `rank`, `inTab`,
and `outTab` under strictly monotone maps `Φ₁, Φ₂ → ℚ` are equal (and `Φ₁, Φ₂` agree). -/
lemma bagState_eq_of_strictMono_map {V : Type*} [LinearOrder V] {B : Finset V}
    {s₁ s₂ : BagState B} {Φ₁ : Fin s₁.numLevels → ℚ} {Φ₂ : Fin s₂.numLevels → ℚ}
    (hΦ₁ : StrictMono Φ₁) (hΦ₂ : StrictMono Φ₂)
    (hsat : ∀ u : B, s₁.sat u = s₂.sat u)
    (hm : ∀ u : B, s₁.matchedIn u = s₂.matchedIn u)
    (hr : ∀ u : B, WithBot.map Φ₁ (s₁.rank u) = WithBot.map Φ₂ (s₂.rank u))
    (hin : ∀ u v : B, WithBot.map Φ₁ (s₁.inTab u v) = WithBot.map Φ₂ (s₂.inTab u v))
    (hout : ∀ u v : B, WithBot.map Φ₁ (s₁.outTab u v) = WithBot.map Φ₂ (s₂.outTab u v)) :
    ∃ (hs : s₁ = s₂), ∀ i : Fin s₁.numLevels,
      Φ₁ i = Φ₂ (i.cast (congrArg BagState.numLevels hs)) := by
  have hrange : ∀ q : ℚ, (∃ i, Φ₁ i = q) ↔ (∃ j, Φ₂ j = q) := by
    intro q
    constructor
    · rintro ⟨i, rfl⟩
      rcases s₁.valid.active i with ⟨u, hu⟩ | ⟨u, v, huv⟩ | ⟨u, v, huv⟩
      · have h := hr u
        change s₁.rank u = ↑i at hu
        rw [hu, WithBot.map_coe] at h
        cases h2 : s₂.rank u with
        | bot => rw [h2, WithBot.map_bot] at h; cases h
        | coe j => rw [h2, WithBot.map_coe] at h; exact ⟨j, (WithBot.coe_injective h).symm⟩
      · have h := hin u v
        change s₁.inTab u v = ↑i at huv
        rw [huv, WithBot.map_coe] at h
        cases h2 : s₂.inTab u v with
        | bot => rw [h2, WithBot.map_bot] at h; cases h
        | coe j => rw [h2, WithBot.map_coe] at h; exact ⟨j, (WithBot.coe_injective h).symm⟩
      · have h := hout u v
        change s₁.outTab u v = ↑i at huv
        rw [huv, WithBot.map_coe] at h
        cases h2 : s₂.outTab u v with
        | bot => rw [h2, WithBot.map_bot] at h; cases h
        | coe j => rw [h2, WithBot.map_coe] at h; exact ⟨j, (WithBot.coe_injective h).symm⟩
    · rintro ⟨j, rfl⟩
      rcases s₂.valid.active j with ⟨u, hu⟩ | ⟨u, v, huv⟩ | ⟨u, v, huv⟩
      · have h := hr u
        change s₂.rank u = ↑j at hu
        rw [hu, WithBot.map_coe] at h
        cases h1 : s₁.rank u with
        | bot => rw [h1, WithBot.map_bot] at h; cases h
        | coe i => rw [h1, WithBot.map_coe] at h; exact ⟨i, WithBot.coe_injective h⟩
      · have h := hin u v
        change s₂.inTab u v = ↑j at huv
        rw [huv, WithBot.map_coe] at h
        cases h1 : s₁.inTab u v with
        | bot => rw [h1, WithBot.map_bot] at h; cases h
        | coe i => rw [h1, WithBot.map_coe] at h; exact ⟨i, WithBot.coe_injective h⟩
      · have h := hout u v
        change s₂.outTab u v = ↑j at huv
        rw [huv, WithBot.map_coe] at h
        cases h1 : s₁.outTab u v with
        | bot => rw [h1, WithBot.map_bot] at h; cases h
        | coe i => rw [h1, WithBot.map_coe] at h; exact ⟨i, WithBot.coe_injective h⟩
  obtain ⟨hL, hΦeq⟩ := strictMono_rat_unique hΦ₁ hΦ₂ hrange
  rcases s₁ with ⟨⟨L₁, raw₁⟩, hp₁⟩
  rcases s₂ with ⟨⟨L₂, raw₂⟩, hp₂⟩
  have hLfin : L₁ = L₂ := Fin.ext hL
  subst hLfin
  have hΦfun : Φ₁ = Φ₂ := funext hΦeq
  subst hΦfun
  have hinj := withBot_map_injective hΦ₁.injective
  have hsat' : raw₁.sat = raw₂.sat := funext hsat
  have hm' : raw₁.matchedIn = raw₂.matchedIn := funext hm
  have hr' : raw₁.rank = raw₂.rank := funext fun u => hinj (hr u)
  have hin' : raw₁.inTab = raw₂.inTab := funext fun u => funext fun v => hinj (hin u v)
  have hout' : raw₁.outTab = raw₂.outTab := funext fun u => funext fun v => hinj (hout u v)
  have hraw : raw₁ = raw₂ := by
    cases raw₁; cases raw₂
    simp only at hsat' hm' hr' hin' hout'
    subst hsat'; subst hm'; subst hr'; subst hin'; subst hout'; rfl
  subst hraw
  exact ⟨rfl, fun _ => rfl⟩

/-- Two `JointOrder2 a b` realized by strictly monotone maps into `ℚ` with equal left and right
factorizations are equal (and their realizations agree). -/
lemma jointOrder2_eq_of_strictMono {a b : ℕ} {jo₁ jo₂ : JointOrder2 a b}
    {φ₁ : Fin jo₁.L.val → ℚ} {φ₂ : Fin jo₂.L.val → ℚ}
    (hφ₁ : StrictMono φ₁) (hφ₂ : StrictMono φ₂)
    (h1 : ∀ i : Fin a, φ₁ (jo₁.ι₁ i) = φ₂ (jo₂.ι₁ i))
    (h2 : ∀ j : Fin b, φ₁ (jo₁.ι₂ j) = φ₂ (jo₂.ι₂ j)) :
    ∃ (hjo : jo₁ = jo₂), ∀ k : Fin jo₁.L.val,
      φ₁ k = φ₂ (k.cast (congrArg (fun j => j.L.val) hjo)) := by
  have hrange : ∀ q : ℚ, (∃ k, φ₁ k = q) ↔ (∃ k, φ₂ k = q) := by
    intro q
    constructor
    · rintro ⟨k, rfl⟩
      rcases jo₁.surj k with ⟨i, rfl⟩ | ⟨j, rfl⟩
      · exact ⟨jo₂.ι₁ i, (h1 i).symm⟩
      · exact ⟨jo₂.ι₂ j, (h2 j).symm⟩
    · rintro ⟨k, rfl⟩
      rcases jo₂.surj k with ⟨i, rfl⟩ | ⟨j, rfl⟩
      · exact ⟨jo₁.ι₁ i, h1 i⟩
      · exact ⟨jo₁.ι₂ j, h2 j⟩
  obtain ⟨hL, hφeq⟩ := strictMono_rat_unique hφ₁ hφ₂ hrange
  rcases jo₁ with ⟨L₁, ι₁a, ι₂a, m₁a, m₂a, sa⟩
  rcases jo₂ with ⟨L₂, ι₁b, ι₂b, m₁b, m₂b, sb⟩
  have hLfin : L₁ = L₂ := Fin.ext hL
  subst hLfin
  have hφfun : φ₁ = φ₂ := funext hφeq
  subst hφfun
  have hι₁ : ι₁a = ι₁b := funext fun i => hφ₁.injective (h1 i)
  have hι₂ : ι₂a = ι₂b := funext fun j => hφ₁.injective (h2 j)
  subst hι₁; subst hι₂
  exact ⟨rfl, fun _ => rfl⟩

/-- Two `JointOrder3 a b c` realized by strictly monotone maps into `ℚ` with equal 3-way
factorizations are equal (and their realizations agree). -/
lemma jointOrder3_eq_of_strictMono {a b c : ℕ} {jo₁ jo₂ : JointOrder3 a b c}
    {φ₁ : Fin jo₁.L.val → ℚ} {φ₂ : Fin jo₂.L.val → ℚ}
    (hφ₁ : StrictMono φ₁) (hφ₂ : StrictMono φ₂)
    (h1 : ∀ i : Fin a, φ₁ (jo₁.ι₁ i) = φ₂ (jo₂.ι₁ i))
    (h2 : ∀ j : Fin b, φ₁ (jo₁.ι₂ j) = φ₂ (jo₂.ι₂ j))
    (h3 : ∀ k : Fin c, φ₁ (jo₁.ι₃ k) = φ₂ (jo₂.ι₃ k)) :
    ∃ (hjo : jo₁ = jo₂), ∀ k : Fin jo₁.L.val,
      φ₁ k = φ₂ (k.cast (congrArg (fun j => j.L.val) hjo)) := by
  have hrange : ∀ q : ℚ, (∃ k, φ₁ k = q) ↔ (∃ k, φ₂ k = q) := by
    intro q
    constructor
    · rintro ⟨k, rfl⟩
      rcases jo₁.surj k with ⟨i, rfl⟩ | ⟨j, rfl⟩ | ⟨l, rfl⟩
      · exact ⟨jo₂.ι₁ i, (h1 i).symm⟩
      · exact ⟨jo₂.ι₂ j, (h2 j).symm⟩
      · exact ⟨jo₂.ι₃ l, (h3 l).symm⟩
    · rintro ⟨k, rfl⟩
      rcases jo₂.surj k with ⟨i, rfl⟩ | ⟨j, rfl⟩ | ⟨l, rfl⟩
      · exact ⟨jo₁.ι₁ i, h1 i⟩
      · exact ⟨jo₁.ι₂ j, h2 j⟩
      · exact ⟨jo₁.ι₃ l, h3 l⟩
  obtain ⟨hL, hφeq⟩ := strictMono_rat_unique hφ₁ hφ₂ hrange
  rcases jo₁ with ⟨L₁, ι₁a, ι₂a, ι₃a, m₁a, m₂a, m₃a, sa⟩
  rcases jo₂ with ⟨L₂, ι₁b, ι₂b, ι₃b, m₁b, m₂b, m₃b, sb⟩
  have hLfin : L₁ = L₂ := Fin.ext hL
  subst hLfin
  have hφfun : φ₁ = φ₂ := funext hφeq
  subst hφfun
  have hι₁ : ι₁a = ι₁b := funext fun i => hφ₁.injective (h1 i)
  have hι₂ : ι₂a = ι₂b := funext fun j => hφ₁.injective (h2 j)
  have hι₃ : ι₃a = ι₃b := funext fun l => hφ₁.injective (h3 l)
  subst hι₁; subst hι₂; subst hι₃
  exact ⟨rfl, fun _ => rfl⟩

/-- `bottleneckVal G E S r` depends on `r` only on the saturated set `S`. -/
lemma bottleneckVal_congr_on_sat {V : Type*} [Fintype V] [LinearOrder V]
    {G : SimpleGraph V} {E : Set (Sym2 V)} {S : Finset V} {r₁ r₂ : V → ℚ}
    (h : ∀ x ∈ S, r₁ x = r₂ x) (u v : V) :
    bottleneckVal G E S r₁ u v = bottleneckVal G E S r₂ u v := by
  refine bottleneckVal_congr_reachStep (fun τ a b => ?_) u v
  simp only [ReachStep]
  constructor
  · rintro ⟨ha, hb, he, hadj, hra, hrb⟩
    exact ⟨ha, hb, he, hadj, h a ha ▸ hra, h b hb ▸ hrb⟩
  · rintro ⟨ha, hb, he, hadj, hra, hrb⟩
    exact ⟨ha, hb, he, hadj, (h a ha).symm ▸ hra, (h b hb).symm ▸ hrb⟩

/-- Cast endpoints of a `JointOrder2` along index equalities without changing `L.val`. -/
def jointOrder2Cast {a a' b b' : ℕ} (ha : a' = a) (hb : b' = b) (jo : JointOrder2 a b) :
    JointOrder2 a' b' where
  L := ⟨jo.L.val, by have := jo.L.isLt; omega⟩
  ι₁ := jo.ι₁ ∘ Fin.cast ha
  ι₂ := jo.ι₂ ∘ Fin.cast hb
  mono₁ := jo.mono₁.comp fun _ _ h => h
  mono₂ := jo.mono₂.comp fun _ _ h => h
  surj := fun k => by
    rcases jo.surj k with ⟨i, hi⟩ | ⟨j, hj⟩
    · exact Or.inl ⟨i.cast ha.symm, by simpa using hi⟩
    · exact Or.inr ⟨j.cast hb.symm, by simpa using hj⟩

end UniqueHelpers

section ForwardExtraction

variable {V : Type*} [Fintype V] [LinearOrder V]

/-- The set of graph edges picked (`pick = true`) in a derivation `d`. -/
def derivEdges : (td : NiceTD V) → {s : BagState td.bag} → Deriv td s → Finset (Sym2 V)
  | .leaf, _, _ => ∅
  | .introV _ c, _, ⟨_, _, _, dc⟩ => derivEdges c dc
  | .forgetV _ c, _, ⟨_, _, _, _, dc⟩ => derivEdges c dc
  | .introE u v c, _, ⟨_, _, _, pick, _, dc⟩ =>
      if pick then insert s(u, v) (derivEdges c dc) else derivEdges c dc
  | .join a b, _, ⟨_, _, _, _, _, da, db⟩ => derivEdges a da ∪ derivEdges b db

omit [Fintype V] in
lemma derivEdges_subset_introEdges : (td : NiceTD V) → {s : BagState td.bag} →
    (d : Deriv td s) → derivEdges td d ⊆ td.introEdges
  | .leaf, _, _ => subset_refl _
  | .introV _ c, _, ⟨_, _, _, dc⟩ => derivEdges_subset_introEdges c dc
  | .forgetV _ c, _, ⟨_, _, _, _, dc⟩ => derivEdges_subset_introEdges c dc
  | .introE u v c, _, ⟨_, _, _, pick, _, dc⟩ => by
      dsimp only [derivEdges, NiceTD.introEdges]
      split_ifs
      · exact insert_subset_insert _ (derivEdges_subset_introEdges c dc)
      · exact (derivEdges_subset_introEdges c dc).trans (subset_insert _ _)
  | .join a b, _, ⟨_, _, _, _, _, da, db⟩ =>
      union_subset_union (derivEdges_subset_introEdges a da) (derivEdges_subset_introEdges b db)

omit [Fintype V] in
lemma derivEdges_card_eq {G : SimpleGraph V} {t : ℕ} :
    ∀ (td : NiceTD V) {s : BagState td.bag} (d : Deriv td s),
      NiceTD.SubtreeValid G t td → (derivEdges td d).card = derivEdgeCount td d
  | .leaf, _, _, _ => by simp [derivEdges, derivEdgeCount]
  | .introV _ c, _, ⟨_, _, _, dc⟩, hsub => derivEdges_card_eq c dc hsub.2.2
  | .forgetV _ c, _, ⟨_, _, _, _, dc⟩, hsub => derivEdges_card_eq c dc hsub.2
  | .introE u v c, _, ⟨_, _, _, pick, _, dc⟩, hsub => by
      dsimp only [derivEdges, derivEdgeCount]
      have hnot : s(u, v) ∉ derivEdges c dc :=
        fun h => hsub.2.2.2.1 (derivEdges_subset_introEdges c dc h)
      cases pick <;> simp [hnot, derivEdges_card_eq c dc hsub.2.2.2.2]
  | .join a b, _, ⟨_, _, _, _, _, da, db⟩, hsub => by
      dsimp only [derivEdges, derivEdgeCount]
      have hdisj : Disjoint (derivEdges a da) (derivEdges b db) :=
        hsub.2.2.1.mono (derivEdges_subset_introEdges a da) (derivEdges_subset_introEdges b db)
      rw [card_union_of_disjoint hdisj,
        derivEdges_card_eq a da hsub.2.2.2.1, derivEdges_card_eq b db hsub.2.2.2.2]

/-- Bottom-up matching and `matchedIn` invariant for any derivation on a valid subtree. -/
lemma deriv_isMatching_and_matchedIn {G : SimpleGraph V} {t : ℕ} :
    ∀ (td : NiceTD V) {s : BagState td.bag} (d : Deriv td s),
      NiceTD.SubtreeValid G t td →
      IsMatching G (derivEdges td d) ∧
      (∀ x : td.bag, s.matchedIn x = decide (x.1 ∈ satVerts (derivEdges td d)))
  | .leaf, _, _, _ =>
      ⟨⟨fun _ h => False.elim (notMem_empty _ h), fun _ h => False.elim (notMem_empty _ h)⟩,
       fun x => False.elim (notMem_empty x.1 x.2)⟩
  | .introV v c, (s_p : BagState (insert v c.bag)), ⟨s_c, ι, ⟨hstep⟩, dc⟩, hsub => by
      dsimp only [NiceTD.bag]
      obtain ⟨hm_c, hmi_c⟩ := deriv_isMatching_and_matchedIn c dc hsub.2.2
      refine ⟨hm_c, fun x => ?_⟩
      by_cases hxv : x.1 = v
      · have hx_eq : x = ⟨v, mem_insert_self v c.bag⟩ := Subtype.ext hxv
        rw [hx_eq, hstep.2.1]
        symm; refine decide_eq_false fun hv => ?_
        obtain ⟨e, he, hve⟩ := mem_satVerts.1 hv
        induction e using Sym2.ind with
        | _ a b =>
          have ⟨ha, hb⟩ := NiceTD.endpoints_mem_allVerts hsub.2.2
            (derivEdges_subset_introEdges c dc he)
          rcases Sym2.mem_iff.1 hve with rfl | rfl
          · exact hsub.1 ha
          · exact hsub.1 hb
      · have hxc : x.1 ∈ c.bag := (mem_insert.1 x.2).resolve_left hxv
        have hx_eq : x = ⟨x.1, mem_insert_of_mem hxc⟩ := Subtype.ext rfl
        rw [hx_eq, (hstep.2.2.2.1 ⟨x.1, hxc⟩).2.1, hmi_c ⟨x.1, hxc⟩]; rfl
  | .forgetV v c, (s_p : BagState (c.bag.erase v)), ⟨⟨hv⟩, s_c, ι, ⟨hstep⟩, dc⟩, hsub => by
      dsimp only [NiceTD.bag]
      obtain ⟨hm_c, hmi_c⟩ := deriv_isMatching_and_matchedIn c dc hsub.2
      refine ⟨hm_c, fun x => ?_⟩
      rw [← (hstep.2.2.2.1 x).2.1, hmi_c ⟨x.1, erase_subset v c.bag x.2⟩]; rfl
  | .introE u v c, (s_p : BagState c.bag), ⟨⟨⟨hu, hv⟩⟩, s_c, jo, pick, ⟨hstep⟩, dc⟩, hsub => by
      dsimp only [NiceTD.bag]
      obtain ⟨hm_c, hmi_c⟩ := deriv_isMatching_and_matchedIn c dc hsub.2.2.2.2
      cases pick with
      | false =>
        refine ⟨hm_c, fun x => ?_⟩
        have hm_eq : s_p.matchedIn = s_c.matchedIn := by
          have h := hstep.2.2.2; simp only [Bool.false_eq_true, ↓reduceIte] at h; exact h
        rw [hm_eq, hmi_c x]; rfl
      | true =>
        have hpick := hstep.2.2.2
        simp only [↓reduceIte] at hpick
        have hu_not : u ∉ satVerts (derivEdges c dc) := by
          have := hpick.2.2.1; rw [hmi_c ⟨u, hu⟩] at this; exact of_decide_eq_false this
        have hv_not : v ∉ satVerts (derivEdges c dc) := by
          have := hpick.2.2.2.1; rw [hmi_c ⟨v, hv⟩] at this; exact of_decide_eq_false this
        refine ⟨⟨?_, ?_⟩, fun x => ?_⟩
        · intro e he
          rcases mem_insert.1 he with rfl | hec
          · exact hsub.1
          · exact hm_c.1 e hec
        · intro e₁ he₁ e₂ he₂ hne z hz₁ hz₂
          rcases mem_insert.1 he₁ with rfl | h1 <;> rcases mem_insert.1 he₂ with rfl | h2
          · exact hne rfl
          · rcases Sym2.mem_iff.1 hz₁ with rfl | rfl
            · exact hu_not (mem_satVerts.2 ⟨e₂, h2, hz₂⟩)
            · exact hv_not (mem_satVerts.2 ⟨e₂, h2, hz₂⟩)
          · rcases Sym2.mem_iff.1 hz₂ with rfl | rfl
            · exact hu_not (mem_satVerts.2 ⟨e₁, h1, hz₁⟩)
            · exact hv_not (mem_satVerts.2 ⟨e₁, h1, hz₁⟩)
          · exact hm_c.2 e₁ h1 e₂ h2 hne z hz₁ hz₂
        · rw [hpick.2.2.2.2.2.2 x, hmi_c x]
          dsimp only [derivEdges]
          simp only [↓reduceIte]
          apply Bool.eq_iff_iff.2
          simp only [Bool.or_eq_true, decide_eq_true_eq, mem_satVerts, mem_insert, Subtype.ext_iff]
          constructor
          · rintro (⟨e, he, hxe⟩ | (hxu | hxv))
            · exact ⟨e, Or.inr he, hxe⟩
            · exact ⟨s(u, v), Or.inl rfl, hxu ▸ Sym2.mem_mk_left u v⟩
            · exact ⟨s(u, v), Or.inl rfl, hxv ▸ Sym2.mem_mk_right u v⟩
          · rintro ⟨e, rfl | he, hxe⟩
            · exact Or.inr (Sym2.mem_iff.1 hxe)
            · exact Or.inl ⟨e, he, hxe⟩
  | .join a b, (s_p : BagState a.bag), ⟨⟨hbag⟩, s_a, s_b, jo, ⟨hstep⟩, da, db⟩, hsub => by
      dsimp only [NiceTD.bag]
      obtain ⟨hm_a, hmi_a⟩ := deriv_isMatching_and_matchedIn a da hsub.2.2.2.1
      obtain ⟨hm_b, hmi_b⟩ := deriv_isMatching_and_matchedIn b db hsub.2.2.2.2
      refine ⟨⟨?_, ?_⟩, fun x => ?_⟩
      · intro e he
        rcases mem_union.1 he with ha | hb
        · exact hm_a.1 e ha
        · exact hm_b.1 e hb
      · intro e₁ he₁ e₂ he₂ hne z hz₁ hz₂
        have hcross : ∀ e_a ∈ derivEdges a da, ∀ e_b ∈ derivEdges b db,
            z ∈ e_a → z ∈ e_b → False := by
          intro ea hea eb heb hza hzb
          have hza_v : z ∈ a.allVerts := by
            induction ea using Sym2.ind with
            | _ p q =>
              have ⟨hp, hq⟩ := NiceTD.endpoints_mem_allVerts hsub.2.2.2.1
                (derivEdges_subset_introEdges a da hea)
              rcases Sym2.mem_iff.1 hza with rfl | rfl <;> assumption
          have hzb_v : z ∈ b.allVerts := by
            induction eb using Sym2.ind with
            | _ p q =>
              have ⟨hp, hq⟩ := NiceTD.endpoints_mem_allVerts hsub.2.2.2.2
                (derivEdges_subset_introEdges b db heb)
              rcases Sym2.mem_iff.1 hzb with rfl | rfl <;> assumption
          have hzbag : z ∈ a.bag := hsub.2.1 (mem_inter.2 ⟨hza_v, hzb_v⟩)
          have ha_m : s_a.matchedIn ⟨z, hzbag⟩ = true := by
            rw [hmi_a ⟨z, hzbag⟩]; exact decide_eq_true (mem_satVerts.2 ⟨ea, hea, hza⟩)
          have hb_m : (s_b.cast hbag.symm).matchedIn ⟨z, hzbag⟩ = true := by
            rw [BagState.cast_matchedIn, hmi_b ⟨z, hbag ▸ hzbag⟩]
            exact decide_eq_true (mem_satVerts.2 ⟨eb, heb, hzb⟩)
          exact (hstep.1 ⟨z, hzbag⟩).2.2.1 ⟨ha_m, hb_m⟩
        rcases mem_union.1 he₁ with h1 | h1 <;> rcases mem_union.1 he₂ with h2 | h2
        · exact hm_a.2 e₁ h1 e₂ h2 hne z hz₁ hz₂
        · exact hcross e₁ h1 e₂ h2 hz₁ hz₂
        · exact hcross e₂ h2 e₁ h1 hz₂ hz₁
        · exact hm_b.2 e₁ h1 e₂ h2 hne z hz₁ hz₂
      · rw [(hstep.1 x).2.2.2.1, hmi_a x, BagState.cast_matchedIn, hmi_b ⟨x.1, hbag ▸ x.2⟩]
        apply Bool.eq_iff_iff.2
        simp only [Bool.or_eq_true, decide_eq_true_eq, derivEdges, mem_satVerts, mem_union]
        constructor
        · rintro (⟨e, he, hx⟩ | ⟨e, he, hx⟩)
          · exact ⟨e, Or.inl he, hx⟩
          · exact ⟨e, Or.inr he, hx⟩
        · rintro ⟨e, ha | hb, hx⟩
          · exact Or.inl ⟨e, ha, hx⟩
          · exact Or.inr ⟨e, hb, hx⟩

/-- Recursive rank extraction on `satVerts (derivEdges td d)` along global level embedding `ψ`. -/
def extractRank {L_glob : ℕ} : (td : NiceTD V) → {s : BagState td.bag} → (d : Deriv td s) →
    (w : (ordSpace td d).Carrier) → (Fin ((ordSpace td d).len w) → Fin L_glob) →
    V → WithBot (Fin L_glob)
  | .leaf, _, _, _, _ => fun _ => ⊥
  | .introV _ c, (_ : BagState (insert _ c.bag)), ⟨_, _, _, dc⟩, ⟨wc, jog⟩, ψ =>
      extractRank c dc wc (ψ ∘ jog.1.ι₁)
  | .forgetV _ c, (_ : BagState (c.bag.erase _)), ⟨_, _, _, _, dc⟩, wc, ψ =>
      extractRank c dc wc ψ
  | .introE u v c, (s_p : BagState c.bag), ⟨⟨hu, _⟩, _, jo, pick, _, dc⟩, ⟨wc, jog⟩, ψ =>
      if pick then
        fun x =>
          if x = u ∨ x = v then
            WithBot.map (ψ ∘ jog.1.ι₂ ∘ jo.ι₁) (s_p.rank ⟨u, hu⟩)
          else extractRank c dc wc (ψ ∘ jog.1.ι₁) x
      else extractRank c dc wc (ψ ∘ jog.1.ι₁)
  | .join a b, (_ : BagState a.bag), ⟨_, _, _, _, _, da, db⟩, ⟨wa, wb, jo1, jo2⟩, ψ =>
      fun x =>
        match extractRank a da wa (ψ ∘ jo2.1.ι₁ ∘ jo1.1.ι₁) x with
        | (ℓ : Fin L_glob) => ↑ℓ
        | ⊥ => extractRank b db wb (ψ ∘ jo2.1.ι₂) x

lemma extractRank_ne_bot_iff {L_glob : ℕ} :
    ∀ (td : NiceTD V) {s : BagState td.bag} (d : Deriv td s) (w : (ordSpace td d).Carrier)
      (ψ : Fin ((ordSpace td d).len w) → Fin L_glob) (x : V),
      extractRank td d w ψ x ≠ ⊥ ↔ x ∈ satVerts (derivEdges td d)
  | .leaf, _, _, _, _, x => by simp [extractRank, derivEdges]
  | .introV v c, (_ : BagState (insert v c.bag)), ⟨_, _, _, dc⟩, ⟨wc, jog⟩, ψ, x =>
      extractRank_ne_bot_iff c dc wc (ψ ∘ jog.1.ι₁) x
  | .forgetV v c, (_ : BagState (c.bag.erase v)), ⟨_, _, _, _, dc⟩, wc, ψ, x =>
      extractRank_ne_bot_iff c dc wc ψ x
  | .introE u v c, (s_p : BagState c.bag), ⟨⟨hu, hv⟩, s_c, jo, pick, ⟨hstep⟩, dc⟩, ⟨wc, jog⟩,
      ψ, x => by
      cases pick with
      | false =>
        exact extractRank_ne_bot_iff c dc wc (ψ ∘ jog.1.ι₁) x
      | true =>
        dsimp only [extractRank, derivEdges]
        simp only [↓reduceIte]
        have hsat_u : s_p.sat ⟨u, hu⟩ = true := by
          have h1 := (hstep.1 ⟨u, hu⟩).1
          have h2 := hstep.2.2.2
          simp only [↓reduceIte] at h2
          exact h1.trans h2.1
        have hrank_ne : s_p.rank ⟨u, hu⟩ ≠ ⊥ := (s_p.valid.rank_ne_bot ⟨u, hu⟩).2 hsat_u
        by_cases hx : x = u ∨ x = v
        · simp only [hx, ↓reduceIte]
          constructor
          · intro _
            refine mem_satVerts.2 ⟨s(u, v), mem_insert_self _ _, ?_⟩
            rcases hx with rfl | rfl <;> simp
          · intro _
            cases hru : s_p.rank ⟨u, hu⟩ with
            | bot => exact False.elim (hrank_ne hru)
            | coe k => rw [WithBot.map_coe]; exact WithBot.coe_ne_bot
        · simp only [hx, ↓reduceIte]
          rw [extractRank_ne_bot_iff c dc wc (ψ ∘ jog.1.ι₁) x]
          simp only [mem_satVerts, mem_insert]
          constructor
          · rintro ⟨e, he, hxe⟩; exact ⟨e, Or.inr he, hxe⟩
          · rintro ⟨e, rfl | he, hxe⟩
            · exact False.elim (hx (Sym2.mem_iff.1 hxe))
            · exact ⟨e, he, hxe⟩
  | .join a b, (_ : BagState a.bag), ⟨_, _, _, _, _, da, db⟩, ⟨wa, wb, jo1, jo2⟩, ψ, x => by
      dsimp only [extractRank, derivEdges]
      have ha := extractRank_ne_bot_iff a da wa (ψ ∘ jo2.1.ι₁ ∘ jo1.1.ι₁) x
      have hb := extractRank_ne_bot_iff b db wb (ψ ∘ jo2.1.ι₂) x
      cases h : extractRank a da wa (ψ ∘ jo2.1.ι₁ ∘ jo1.1.ι₁) x with
      | coe ℓ =>
        have hxa : x ∈ satVerts (derivEdges a da) := ha.1 (by rw [h]; exact WithBot.coe_ne_bot)
        obtain ⟨e, he, hxe⟩ := mem_satVerts.1 hxa
        simp only [ne_eq, WithBot.coe_ne_bot, not_false_eq_true, true_iff]
        exact mem_satVerts.2 ⟨e, mem_union_left _ he, hxe⟩
      | bot =>
        have hnot_a : x ∉ satVerts (derivEdges a da) := fun hx => ha.2 hx h
        rw [hb]
        simp only [mem_satVerts, mem_union]
        constructor
        · rintro ⟨e, he, hxe⟩; exact ⟨e, Or.inr he, hxe⟩
        · rintro ⟨e, ha' | hb', hxe⟩
          · exact False.elim (hnot_a (mem_satVerts.2 ⟨e, ha', hxe⟩))
          · exact ⟨e, hb', hxe⟩

lemma extractRank_edge_eq {G : SimpleGraph V} {t L_glob : ℕ} :
    ∀ (td : NiceTD V) {s : BagState td.bag} (d : Deriv td s) (w : (ordSpace td d).Carrier)
      (ψ : Fin ((ordSpace td d).len w) → Fin L_glob),
      NiceTD.SubtreeValid G t td →
      ∀ u v : V, s(u, v) ∈ derivEdges td d →
        extractRank td d w ψ u = extractRank td d w ψ v
  | .leaf, _, _, _, _, _, _, _, h => False.elim (notMem_empty _ h)
  | .introV v c, (_ : BagState (insert v c.bag)), ⟨_, _, _, dc⟩, ⟨wc, jog⟩, ψ, hsub, u, v', h =>
      extractRank_edge_eq c dc wc (ψ ∘ jog.1.ι₁) hsub.2.2 u v' h
  | .forgetV v c, (_ : BagState (c.bag.erase v)), ⟨_, _, _, _, dc⟩, wc, ψ, hsub, u, v', h =>
      extractRank_edge_eq c dc wc ψ hsub.2 u v' h
  | .introE u0 v0 c, (s_p : BagState c.bag), ⟨⟨hu0, hv0⟩, s_c, jo, pick, ⟨hstep⟩, dc⟩,
      ⟨wc, jog⟩, ψ, hsub, u, v, h => by
      cases pick with
      | false =>
        exact extractRank_edge_eq c dc wc (ψ ∘ jog.1.ι₁) hsub.2.2.2.2 u v h
      | true =>
        dsimp only [extractRank, derivEdges] at h ⊢
        simp only [↓reduceIte] at h ⊢
        rcases mem_insert.1 h with heq | hc
        · rcases Sym2.eq_iff.1 heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
        · obtain ⟨_, hmi_c⟩ := deriv_isMatching_and_matchedIn c dc hsub.2.2.2.2
          have hpick := hstep.2.2.2; simp only [↓reduceIte] at hpick
          have hu0_not : u0 ∉ satVerts (derivEdges c dc) := by
            have := hpick.2.2.1; rw [hmi_c ⟨u0, hu0⟩] at this; exact of_decide_eq_false this
          have hv0_not : v0 ∉ satVerts (derivEdges c dc) := by
            have := hpick.2.2.2.1; rw [hmi_c ⟨v0, hv0⟩] at this; exact of_decide_eq_false this
          have hu_ne : ¬ (u = u0 ∨ u = v0) := by
            rintro (rfl | rfl)
            · exact hu0_not (mem_satVerts.2 ⟨s(u, v), hc, by simp⟩)
            · exact hv0_not (mem_satVerts.2 ⟨s(u, v), hc, by simp⟩)
          have hv_ne : ¬ (v = u0 ∨ v = v0) := by
            rintro (rfl | rfl)
            · exact hu0_not (mem_satVerts.2 ⟨s(u, v), hc, by simp⟩)
            · exact hv0_not (mem_satVerts.2 ⟨s(u, v), hc, by simp⟩)
          simp only [hu_ne, hv_ne, ↓reduceIte]
          exact extractRank_edge_eq c dc wc (ψ ∘ jog.1.ι₁) hsub.2.2.2.2 u v hc
  | .join a b, (s_p : BagState a.bag), ⟨⟨hbag⟩, s_a, s_b, jo, ⟨hstep⟩, da, db⟩,
      ⟨wa, wb, jo1, jo2⟩, ψ, hsub, u, v, h => by
      have ⟨hm_ab, _⟩ := deriv_isMatching_and_matchedIn (.join a b)
        (⟨⟨hbag⟩, s_a, s_b, jo, ⟨hstep⟩, da, db⟩ : Deriv (.join a b) s_p) hsub
      dsimp only [extractRank, derivEdges] at h hm_ab ⊢
      rcases mem_union.1 h with ha | hb
      · have hua := (extractRank_ne_bot_iff a da wa (ψ ∘ jo2.1.ι₁ ∘ jo1.1.ι₁) u).2
          (mem_satVerts.2 ⟨s(u, v), ha, by simp⟩)
        have hva := (extractRank_ne_bot_iff a da wa (ψ ∘ jo2.1.ι₁ ∘ jo1.1.ι₁) v).2
          (mem_satVerts.2 ⟨s(u, v), ha, by simp⟩)
        have heq := extractRank_edge_eq a da wa (ψ ∘ jo2.1.ι₁ ∘ jo1.1.ι₁) hsub.2.2.2.1 u v ha
        cases hu' : extractRank a da wa (ψ ∘ jo2.1.ι₁ ∘ jo1.1.ι₁) u with
        | bot => exact False.elim (hua hu')
        | coe ℓu =>
          cases hv' : extractRank a da wa (ψ ∘ jo2.1.ι₁ ∘ jo1.1.ι₁) v with
          | bot => exact False.elim (hva hv')
          | coe ℓv => rw [hu', hv'] at heq; exact heq
      · have hnot_a : ∀ z, z ∈ s(u, v) → z ∉ satVerts (derivEdges a da) := by
          intro z hz hza
          obtain ⟨ea, hea, hzea⟩ := mem_satVerts.1 hza
          have hne : ea ≠ s(u, v) := fun eq =>
            Finset.disjoint_left.1 hsub.2.2.1
              (derivEdges_subset_introEdges a da hea)
              (eq ▸ derivEdges_subset_introEdges b db hb)
          exact hm_ab.2 ea (mem_union_left _ hea) s(u, v) (mem_union_right _ hb) hne z hzea hz
        have hua : extractRank a da wa (ψ ∘ jo2.1.ι₁ ∘ jo1.1.ι₁) u = ⊥ := by
          by_contra hne
          exact hnot_a u (by simp)
            ((extractRank_ne_bot_iff a da wa (ψ ∘ jo2.1.ι₁ ∘ jo1.1.ι₁) u).1 hne)
        have hva : extractRank a da wa (ψ ∘ jo2.1.ι₁ ∘ jo1.1.ι₁) v = ⊥ := by
          by_contra hne
          exact hnot_a v (by simp)
            ((extractRank_ne_bot_iff a da wa (ψ ∘ jo2.1.ι₁ ∘ jo1.1.ι₁) v).1 hne)
        rw [hua, hva]
        exact extractRank_edge_eq b db wb (ψ ∘ jo2.1.ι₂) hsub.2.2.2.2 u v hb

/-- On every vertex of `td.bag` already matched inside `td`, `extractRank` agrees with the
bag state's own rank mapped via `ψ ∘ ρ`. -/
lemma extractRank_eq_bag_rank {G : SimpleGraph V} {t L_glob : ℕ} :
    ∀ (td : NiceTD V) {s : BagState td.bag} (d : Deriv td s) (w : (ordSpace td d).Carrier)
      (ψ : Fin ((ordSpace td d).len w) → Fin L_glob),
      NiceTD.SubtreeValid G t td →
      ∀ x : td.bag, x.1 ∈ satVerts (derivEdges td d) →
        extractRank td d w ψ x.1 = WithBot.map (ψ ∘ (ordSpace td d).rho w) (s.rank x)
  | .leaf, _, _, _, _, _, x, _ => False.elim (notMem_empty x.1 x.2)
  | .introV v c, (s_p : BagState (insert v c.bag)), ⟨s_c, ι, ⟨hstep⟩, dc⟩, ⟨wc, jog⟩,
      ψ, hsub, x, hx => by
      dsimp only [NiceTD.bag] at x
      have hxv : x.1 ≠ v := by
        intro h; rw [h] at hx
        obtain ⟨e, he, hve⟩ := mem_satVerts.1 hx
        induction e using Sym2.ind with
        | _ a b =>
          have ⟨ha, hb⟩ := NiceTD.endpoints_mem_allVerts hsub.2.2
            (derivEdges_subset_introEdges c dc he)
          rcases Sym2.mem_iff.1 hve with rfl | rfl
          · exact hsub.1 ha
          · exact hsub.1 hb
      have hxc : x.1 ∈ c.bag := (mem_insert.1 x.2).resolve_left hxv
      have hx_eq : x = ⟨x.1, mem_insert_of_mem hxc⟩ := Subtype.ext rfl
      rw [hx_eq]
      change extractRank c dc wc (ψ ∘ jog.1.ι₁) x.1 =
        WithBot.map (ψ ∘ jog.1.ι₂) (s_p.rank ⟨x.1, mem_insert_of_mem hxc⟩)
      rw [(hstep.2.2.2.1 ⟨x.1, hxc⟩).2.2, withBot_map_comp,
        extractRank_eq_bag_rank c dc wc (ψ ∘ jog.1.ι₁) hsub.2.2 ⟨x.1, hxc⟩ hx]
      congr 1
      funext k
      exact congrArg ψ (jog.2 k)
  | .forgetV v c, (s_p : BagState (c.bag.erase v)), ⟨⟨hv⟩, s_c, ι, ⟨hstep⟩, dc⟩, wc,
      ψ, hsub, x, hx => by
      dsimp only [NiceTD.bag] at x
      change extractRank c dc wc ψ x.1 = WithBot.map (ψ ∘ (ordSpace c dc).rho wc ∘ ι.1) (s_p.rank x)
      rw [extractRank_eq_bag_rank c dc wc ψ hsub.2 ⟨x.1, erase_subset v c.bag x.2⟩ hx,
        (hstep.2.2.2.1 x).2.2, withBot_map_comp]
      rfl
  | .introE u v c, (s_p : BagState c.bag), ⟨⟨hu, hv⟩, s_c, jo, pick, ⟨hstep⟩, dc⟩, ⟨wc, jog⟩,
      ψ, hsub, x, hx => by
      dsimp only [NiceTD.bag] at x
      dsimp only [ordSpace] at ψ
      have hpin_rank : ∀ y : c.bag,
          WithBot.map ((ψ ∘ jog.1.ι₁) ∘ (ordSpace c dc).rho wc) (s_c.rank y) =
          WithBot.map (ψ ∘ jog.1.ι₂ ∘ jo.ι₁) (s_p.rank y) := by
        intro y
        have h1 : (ψ ∘ jog.1.ι₁) ∘ (ordSpace c dc).rho wc = (ψ ∘ jog.1.ι₂) ∘ jo.ι₂ :=
          funext fun k => congrArg ψ (jog.2 k)
        rw [h1, ← withBot_map_comp, ← (hstep.1 y).2, withBot_map_comp]
        rfl
      cases pick with
      | false =>
        change extractRank c dc wc (ψ ∘ jog.1.ι₁) x.1 =
          WithBot.map (ψ ∘ jog.1.ι₂ ∘ jo.ι₁) (s_p.rank x)
        rw [extractRank_eq_bag_rank c dc wc (ψ ∘ jog.1.ι₁) hsub.2.2.2.2 x hx]
        exact hpin_rank x
      | true =>
        dsimp only [extractRank, derivEdges, ordSpace] at hx ⊢
        simp only [↓reduceIte] at hx ⊢
        by_cases hxu : x.1 = u ∨ x.1 = v
        · simp only [hxu, ↓reduceIte]
          have hpick := hstep.2.2.2; simp only [↓reduceIte] at hpick
          have hru_rv : s_p.rank ⟨u, hu⟩ = s_p.rank ⟨v, hv⟩ := by
            apply withBot_map_injective jo.mono₁.injective
            rw [(hstep.1 ⟨u, hu⟩).2, (hstep.1 ⟨v, hv⟩).2, hpick.2.2.2.2.1]
          rcases hxu with h1 | h1
          · rw [show x = ⟨u, hu⟩ from Subtype.ext h1]; rfl
          · rw [show x = ⟨v, hv⟩ from Subtype.ext h1, hru_rv]; rfl
        · simp only [hxu, ↓reduceIte]
          have hxc : x.1 ∈ satVerts (derivEdges c dc) := by
            obtain ⟨e, he, hxe⟩ := mem_satVerts.1 hx
            rcases mem_insert.1 he with rfl | hec
            · exact False.elim (hxu (Sym2.mem_iff.1 hxe))
            · exact mem_satVerts.2 ⟨e, hec, hxe⟩
          rw [extractRank_eq_bag_rank c dc wc (ψ ∘ jog.1.ι₁) hsub.2.2.2.2 x hxc]
          exact hpin_rank x
  | .join a b, (s_p : BagState a.bag), ⟨⟨hbag⟩, s_a, s_b, jo, ⟨hstep⟩, da, db⟩,
      ⟨wa, wb, jo1, jo2⟩, ψ, hsub, x, hx => by
      dsimp only [NiceTD.bag] at x
      dsimp only [ordSpace] at ψ
      change (match extractRank a da wa (ψ ∘ jo2.1.ι₁ ∘ jo1.1.ι₁) x.1 with
          | (ℓ : Fin L_glob) => ↑ℓ
          | ⊥ => extractRank b db wb (ψ ∘ jo2.1.ι₂) x.1) =
        WithBot.map (ψ ∘ jo2.1.ι₁ ∘ jo1.1.ι₂ ∘ jo.ι₁) (s_p.rank x)
      by_cases hxa : x.1 ∈ satVerts (derivEdges a da)
      · have hne := (extractRank_ne_bot_iff a da wa (ψ ∘ jo2.1.ι₁ ∘ jo1.1.ι₁) x.1).2 hxa
        have heq := extractRank_eq_bag_rank a da wa (ψ ∘ jo2.1.ι₁ ∘ jo1.1.ι₁) hsub.2.2.2.1 x hxa
        have hpin : ((ψ ∘ jo2.1.ι₁ ∘ jo1.1.ι₁) ∘ (ordSpace a da).rho wa) =
            (ψ ∘ jo2.1.ι₁ ∘ jo1.1.ι₂) ∘ jo.ι₂ :=
          funext fun k => congrArg (ψ ∘ jo2.1.ι₁) (jo1.2 k)
        cases hval : extractRank a da wa (ψ ∘ jo2.1.ι₁ ∘ jo1.1.ι₁) x.1 with
        | bot => exact False.elim (hne hval)
        | coe ℓ =>
          dsimp only
          rw [← hval, heq, hpin, ← withBot_map_comp, ← (hstep.1 x).2.2.2.2.1, withBot_map_comp]
          rfl
      · have hxb : x.1 ∈ satVerts (derivEdges b db) := by
          obtain ⟨e, he, hxe⟩ := mem_satVerts.1 hx
          rcases mem_union.1 he with ha | hb
          · exact False.elim (hxa (mem_satVerts.2 ⟨e, ha, hxe⟩))
          · exact mem_satVerts.2 ⟨e, hb, hxe⟩
        have ha_bot : extractRank a da wa (ψ ∘ jo2.1.ι₁ ∘ jo1.1.ι₁) x.1 = ⊥ := by
          by_contra hne
          exact hxa ((extractRank_ne_bot_iff a da wa (ψ ∘ jo2.1.ι₁ ∘ jo1.1.ι₁) x.1).1 hne)
        rw [ha_bot]
        dsimp only
        have heq := extractRank_eq_bag_rank b db wb (ψ ∘ jo2.1.ι₂) hsub.2.2.2.2
          ⟨x.1, hbag ▸ x.2⟩ hxb
        rw [heq]
        let hLb : s_b.numLevels = (s_b.cast hbag.symm).numLevels :=
          (BagState.cast_numLevels hbag.symm s_b).symm
        have hpin : ((ψ ∘ jo2.1.ι₂) ∘ (ordSpace b db).rho wb) =
            (ψ ∘ jo2.1.ι₁ ∘ jo1.1.ι₂) ∘ jo.ι₃ ∘ Fin.cast hLb :=
          funext fun k => congrArg ψ (jo2.2 k).symm
        have hcast : WithBot.map (Fin.cast hLb) (s_b.rank ⟨x.1, hbag ▸ x.2⟩) =
            (s_b.cast hbag.symm).rank x := by
          have := BagState.cast_rank hbag.symm s_b x
          rw [← this, withBot_map_comp]
          have hid : Fin.cast hLb ∘ Fin.cast (BagState.cast_numLevels hbag.symm s_b) = id := by
            funext i; ext; rfl
          rw [hid, WithBot.map_id]; rfl
        rw [hpin, ← withBot_map_comp (ψ ∘ jo2.1.ι₁ ∘ jo1.1.ι₂),
          ← withBot_map_comp jo.ι₃ (Fin.cast hLb), hcast, ← (hstep.1 x).2.2.2.2.2,
          withBot_map_comp]
        rfl

/-- Convert a `WithBot (Fin L)` rank map into `V → ℚ` (`⊥ ↦ 0`, `↑ℓ ↦ (ℓ.val : ℚ)`). -/
def toRat {L : ℕ} (f : V → WithBot (Fin L)) (v : V) : ℚ :=
  match f v with
  | ⊥ => 0
  | (ℓ : Fin L) => (ℓ.val : ℚ)

/-- Lift a finite level map `Fin m → Fin L` to `Fin m → ℚ` via `Nat.cast`. -/
def toRatMap {m L : ℕ} (f : Fin m → Fin L) (i : Fin m) : ℚ := ((f i).val : ℚ)

lemma toRatMap_strictMono {m L : ℕ} {f : Fin m → Fin L} (hf : StrictMono f) :
    StrictMono (toRatMap f) :=
  fun _ _ h => Nat.cast_lt.2 (hf h)

lemma withBot_map_toRatMap {m L : ℕ} (f : Fin m → Fin L) (x : WithBot (Fin m)) :
    WithBot.map (toRatMap f) x = WithBot.map (fun ℓ : Fin L => (ℓ.val : ℚ)) (WithBot.map f x) := by
  cases x <;> rfl

/-- Full subtree agreement between a derivation-witness pair `(d, w, ψ)` and `(M, r)` on
`(td, E_out)`: every node in `td` selects `M ∩ u.introEdges` and matches `(M, r)` on `sat`,
`matchedIn`, `rank`, `inTab`, and `outTab` along the strictly monotone map `ψ ∘ ρ`. -/
def AgreesAt (G : SimpleGraph V) (M : Finset (Sym2 V)) (r : V → ℚ) :
    (td : NiceTD V) → (E_out : Set (Sym2 V)) → {s : BagState td.bag} → (d : Deriv td s) →
    (w : (ordSpace td d).Carrier) → (Fin ((ordSpace td d).len w) → ℚ) → Prop
  | .leaf, E_out, (s : BagState ∅), _, _, ψ =>
      StrictMono ψ ∧
      ∅ = M ∩ (NiceTD.leaf : NiceTD V).introEdges ∧
      (∀ x : (∅ : Finset V), s.sat x = decide (x.1 ∈ satVerts M)) ∧
      (∀ x y : (∅ : Finset V),
        WithBot.map (ψ ∘ (ordSpace .leaf (s := s) PUnit.unit).rho ()) (s.outTab x y) =
          bottleneckVal G E_out (satVerts M) r x.1 y.1)
  | .introV v c, E_out, (s_p : BagState (insert v c.bag)), ⟨_, _, _, dc⟩, ⟨wc, jog⟩, ψ =>
      StrictMono ψ ∧
      derivEdges c dc = M ∩ (NiceTD.introV v c).introEdges ∧
      (∀ x : ↥(insert v c.bag),
        s_p.sat x = decide (x.1 ∈ satVerts M) ∧
        s_p.matchedIn x = decide (x.1 ∈ satVerts (M ∩ (NiceTD.introV v c).introEdges)) ∧
        WithBot.map (ψ ∘ jog.1.ι₂) (s_p.rank x) =
          if x.1 ∈ satVerts M then ↑(r x.1) else ⊥) ∧
      (∀ x y : ↥(insert v c.bag),
        WithBot.map (ψ ∘ jog.1.ι₂) (s_p.inTab x y) =
          bottleneckVal G (↑(NiceTD.introV v c).introEdges) (satVerts M) r x.1 y.1 ∧
        WithBot.map (ψ ∘ jog.1.ι₂) (s_p.outTab x y) =
          bottleneckVal G E_out (satVerts M) r x.1 y.1) ∧
      AgreesAt G M r c E_out dc wc (ψ ∘ jog.1.ι₁)
  | .forgetV v c, E_out, (s_p : BagState (c.bag.erase v)), ⟨_, _, ι, _, dc⟩, wc, ψ =>
      StrictMono ψ ∧
      derivEdges c dc = M ∩ (NiceTD.forgetV v c).introEdges ∧
      (∀ x : ↥(c.bag.erase v),
        s_p.sat x = decide (x.1 ∈ satVerts M) ∧
        s_p.matchedIn x = decide (x.1 ∈ satVerts (M ∩ (NiceTD.forgetV v c).introEdges)) ∧
        WithBot.map (ψ ∘ (ordSpace c dc).rho wc ∘ ι.1) (s_p.rank x) =
          if x.1 ∈ satVerts M then ↑(r x.1) else ⊥) ∧
      (∀ x y : ↥(c.bag.erase v),
        WithBot.map (ψ ∘ (ordSpace c dc).rho wc ∘ ι.1) (s_p.inTab x y) =
          bottleneckVal G (↑(NiceTD.forgetV v c).introEdges) (satVerts M) r x.1 y.1 ∧
        WithBot.map (ψ ∘ (ordSpace c dc).rho wc ∘ ι.1) (s_p.outTab x y) =
          bottleneckVal G E_out (satVerts M) r x.1 y.1) ∧
      AgreesAt G M r c E_out dc wc ψ
  | .introE u v c, E_out, (s_p : BagState c.bag), ⟨_, _, jo, pick, _, dc⟩, ⟨wc, jog⟩, ψ =>
      StrictMono ψ ∧
      (if pick then insert s(u, v) (derivEdges c dc) else derivEdges c dc) =
        M ∩ (NiceTD.introE u v c).introEdges ∧
      (∀ x : c.bag,
        s_p.sat x = decide (x.1 ∈ satVerts M) ∧
        s_p.matchedIn x = decide (x.1 ∈ satVerts (M ∩ (NiceTD.introE u v c).introEdges)) ∧
        WithBot.map (ψ ∘ jog.1.ι₂ ∘ jo.ι₁) (s_p.rank x) =
          if x.1 ∈ satVerts M then ↑(r x.1) else ⊥) ∧
      (∀ x y : c.bag,
        WithBot.map (ψ ∘ jog.1.ι₂ ∘ jo.ι₁) (s_p.inTab x y) =
          bottleneckVal G (↑(NiceTD.introE u v c).introEdges) (satVerts M) r x.1 y.1 ∧
        WithBot.map (ψ ∘ jog.1.ι₂ ∘ jo.ι₁) (s_p.outTab x y) =
          bottleneckVal G E_out (satVerts M) r x.1 y.1) ∧
      AgreesAt G M r c (insert s(u, v) E_out) dc wc (ψ ∘ jog.1.ι₁)
  | .join a b, E_out, (s_p : BagState a.bag), ⟨_, _, _, jo, _, da, db⟩, ⟨wa, wb, jo1, jo2⟩, ψ =>
      StrictMono ψ ∧
      (derivEdges a da ∪ derivEdges b db) = M ∩ (NiceTD.join a b).introEdges ∧
      (∀ x : a.bag,
        s_p.sat x = decide (x.1 ∈ satVerts M) ∧
        s_p.matchedIn x = decide (x.1 ∈ satVerts (M ∩ (NiceTD.join a b).introEdges)) ∧
        WithBot.map (ψ ∘ jo2.1.ι₁ ∘ jo1.1.ι₂ ∘ jo.ι₁) (s_p.rank x) =
          if x.1 ∈ satVerts M then ↑(r x.1) else ⊥) ∧
      (∀ x y : a.bag,
        WithBot.map (ψ ∘ jo2.1.ι₁ ∘ jo1.1.ι₂ ∘ jo.ι₁) (s_p.inTab x y) =
          bottleneckVal G (↑(NiceTD.join a b).introEdges) (satVerts M) r x.1 y.1 ∧
        WithBot.map (ψ ∘ jo2.1.ι₁ ∘ jo1.1.ι₂ ∘ jo.ι₁) (s_p.outTab x y) =
          bottleneckVal G E_out (satVerts M) r x.1 y.1) ∧
      AgreesAt G M r a (E_out ∪ ↑b.introEdges) da wa (ψ ∘ jo2.1.ι₁ ∘ jo1.1.ι₁) ∧
      AgreesAt G M r b (E_out ∪ ↑a.introEdges) db wb (ψ ∘ jo2.1.ι₂)

/-- Top-down propagation of vertex saturation, `rank` agreement, and `inTab` on a valid
derivation. -/
private lemma deriv_agrees_inTab {G : SimpleGraph V} {t L_glob : ℕ}
    {M : Finset (Sym2 V)} {r_root : V → WithBot (Fin L_glob)}
    (hr_sat : ∀ x : V, r_root x ≠ ⊥ ↔ x ∈ satVerts M) :
    ∀ (td : NiceTD V) (E_out : Set (Sym2 V)) {s : BagState td.bag} (d : Deriv td s)
      (w : (ordSpace td d).Carrier) (ψ : Fin ((ordSpace td d).len w) → Fin L_glob),
      StrictMono ψ →
      NiceTD.SubtreeValid G t td →
      NiceTD.CtxValid G td E_out →
      (↑td.introEdges : Set (Sym2 V)) ∪ E_out = G.edgeSet →
      IsMatching G M →
      derivEdges td d = M ∩ td.introEdges →
      (∀ x ∈ satVerts (derivEdges td d), extractRank td d w ψ x = r_root x) →
      (∀ x : td.bag,
        s.sat x = decide (x.1 ∈ satVerts M) ∧
        WithBot.map (ψ ∘ (ordSpace td d).rho w) (s.rank x) = r_root x.1) →
      (∀ x y : td.bag,
        WithBot.map (toRatMap (ψ ∘ (ordSpace td d).rho w)) (s.inTab x y) =
          bottleneckVal G (↑td.introEdges) (satVerts M) (toRat r_root) x.1 y.1)
  | .leaf, _, _, _, _, _, _, _, _, _, _, _, _, _, x, _ =>
      False.elim (notMem_empty x.1 x.2)
  | .introV v c, E_out, (s_p : BagState (insert v c.bag)), ⟨s_c, ι, ⟨hstep⟩, dc⟩, ⟨wc, jog⟩,
      ψ, hψ, hsub, hctx, hpart, hM, hME, hre, hbag, x, y => by
      dsimp only [NiceTD.bag] at x y hbag ⊢
      dsimp only [ordSpace] at ψ hbag ⊢
      dsimp only [derivEdges, NiceTD.introEdges, extractRank] at hpart hME hre ⊢
      have hψc : StrictMono (ψ ∘ jog.1.ι₁) := hψ.comp jog.1.mono₁
      have hbag_c : ∀ z : c.bag,
          s_c.sat z = decide (z.1 ∈ satVerts M) ∧
          WithBot.map ((ψ ∘ jog.1.ι₁) ∘ (ordSpace c dc).rho wc) (s_c.rank z) = r_root z.1 := by
        intro z
        have hz := hbag ⟨z.1, mem_insert_of_mem z.2⟩
        refine ⟨(hstep.2.2.2.1 z).1.symm.trans hz.1, ?_⟩
        have hpin : (ψ ∘ jog.1.ι₁) ∘ (ordSpace c dc).rho wc = (ψ ∘ jog.1.ι₂) ∘ ι.1 :=
          funext fun k => congrArg ψ (jog.2 k)
        rw [hpin, ← withBot_map_comp, ← (hstep.2.2.2.1 z).2.2]
        exact hz.2
      have hih := deriv_agrees_inTab hr_sat c E_out dc wc (ψ ∘ jog.1.ι₁) hψc hsub.2.2
        (NiceTD.ctxValid_introV hsub hctx) hpart hM hME hre hbag_c
      have hv_bot : ∀ z : ↥(insert v c.bag),
          bottleneckVal G (↑c.introEdges) (satVerts M) (toRat r_root) v z.1 = ⊥ := by
        intro z
        by_cases hvz : v = z.1
        · rw [← hvz, bottleneckVal_diag]
        · cases hb : bottleneckVal G (↑c.introEdges) (satVerts M) (toRat r_root) v z.1 with
          | bot => rfl
          | coe q =>
            have hreach : ReachAt G (↑c.introEdges) (satVerts M) (toRat r_root) q v z.1 :=
              reachAt_iff_bottleneckVal.2 (Or.inr (le_of_eq hb.symm))
            have hstep' : ∀ a b, a ≠ b →
                ReachAt G (↑c.introEdges) (satVerts M) (toRat r_root) q a b →
                  a ∈ c.allVerts := by
              intro a b hab hr
              induction hr with
              | refl => exact False.elim (hab rfl)
              | @tail p w _ hpw ih' =>
                by_cases hap : a = p
                · subst hap; exact (NiceTD.endpoints_mem_allVerts hsub.2.2 hpw.2.2.1).1
                · exact ih' hap
            exact False.elim (hsub.1 (hstep' v z.1 hvz hreach))
      by_cases hxv : x.1 = v
      · have hx_eq : x = ⟨v, mem_insert_self v c.bag⟩ := Subtype.ext hxv
        rw [hx_eq, hstep.2.2.1 y, WithBot.map_bot]
        exact (hv_bot y).symm
      · by_cases hyv : y.1 = v
        · have hy_eq : y = ⟨v, mem_insert_self v c.bag⟩ := Subtype.ext hyv
          have hsym : s_p.inTab x ⟨v, mem_insert_self v c.bag⟩ =
              s_p.inTab ⟨v, mem_insert_self v c.bag⟩ x := s_p.valid.in_mm.symm x _
          rw [hy_eq, hsym, hstep.2.2.1 x, WithBot.map_bot, bottleneckVal_symm]
          exact (hv_bot x).symm
        · have hxc : x.1 ∈ c.bag := (mem_insert.1 x.2).resolve_left hxv
          have hyc : y.1 ∈ c.bag := (mem_insert.1 y.2).resolve_left hyv
          have hx_eq : x = ⟨x.1, mem_insert_of_mem hxc⟩ := Subtype.ext rfl
          have hy_eq : y = ⟨y.1, mem_insert_of_mem hyc⟩ := Subtype.ext rfl
          rw [hx_eq, hy_eq, (hstep.2.2.2.2 ⟨x.1, hxc⟩ ⟨y.1, hyc⟩).1, withBot_map_comp]
          have hpin : toRatMap (ψ ∘ jog.1.ι₂) ∘ ι.1 =
              toRatMap ((ψ ∘ jog.1.ι₁) ∘ (ordSpace c dc).rho wc) :=
            funext fun k => congrArg (fun z : Fin L_glob => (z.val : ℚ))
              (congrArg ψ (jog.2 k).symm)
          rw [hpin]
          exact hih ⟨x.1, hxc⟩ ⟨y.1, hyc⟩
  | .forgetV v c, E_out, (s_p : BagState (c.bag.erase v)), ⟨⟨hv⟩, s_c, ι, ⟨hstep⟩, dc⟩, wc,
      ψ, hψ, hsub, hctx, hpart, hM, hME, hre, hbag, x, y => by
      dsimp only [NiceTD.bag] at x y hbag ⊢
      dsimp only [ordSpace] at ψ hbag ⊢
      dsimp only [derivEdges, NiceTD.introEdges, extractRank] at hpart hME hre ⊢
      have hbag_c : ∀ z : c.bag,
          s_c.sat z = decide (z.1 ∈ satVerts M) ∧
          WithBot.map (ψ ∘ (ordSpace c dc).rho wc) (s_c.rank z) = r_root z.1 := by
        intro z
        by_cases hzv : z.1 = v
        · have hz_eq : z = ⟨v, hv⟩ := Subtype.ext hzv
          rw [hz_eq]
          have hv_iff : v ∈ satVerts M ↔ v ∈ satVerts (derivEdges c dc) := by
            constructor
            · intro hvM
              obtain ⟨u, hvuM, _⟩ := hM.exists_partner hvM
              have hvuE : s(v, u) ∈ G.edgeSet := hM.1 s(v, u) hvuM
              rw [← hpart] at hvuE
              rcases hvuE with hinE | houtE
              · refine mem_satVerts.2 ⟨s(v, u), ?_, by simp⟩
                rw [hME]; exact mem_inter.2 ⟨hvuM, hinE⟩
              · exact False.elim (NiceTD.forgetV_no_outside_edge hsub hctx u houtE)
            · intro hvc
              obtain ⟨e, he, hve⟩ := mem_satVerts.1 hvc
              rw [hME] at he
              exact mem_satVerts.2 ⟨e, (mem_inter.1 he).1, hve⟩
          have ⟨_, hmi_c⟩ := deriv_isMatching_and_matchedIn c dc hsub.2
          have hsat_eq : s_c.sat ⟨v, hv⟩ = decide (v ∈ satVerts M) := by
            apply Bool.eq_iff_iff.2
            simp only [decide_eq_true_eq, hv_iff]
            constructor
            · intro hs
              have hm := hstep.2.1 hs
              rw [hmi_c ⟨v, hv⟩] at hm; exact of_decide_eq_true hm
            · intro hvc
              have hm : s_c.matchedIn ⟨v, hv⟩ = true := by
                rw [hmi_c ⟨v, hv⟩]; exact decide_eq_true hvc
              exact s_c.valid.matched_sat ⟨v, hv⟩ hm
          refine ⟨hsat_eq, ?_⟩
          by_cases hvc : v ∈ satVerts (derivEdges c dc)
          · rw [← extractRank_eq_bag_rank c dc wc ψ hsub.2 ⟨v, hv⟩ hvc, hre v hvc]
          · have hvM : v ∉ satVerts M := fun h => hvc (hv_iff.1 h)
            have hbot_r : r_root v = ⊥ := by
              by_contra hne; exact hvM ((hr_sat v).1 hne)
            have hbot_s : s_c.rank ⟨v, hv⟩ = ⊥ := by
              by_contra hne
              have hs : s_c.sat ⟨v, hv⟩ = true := (s_c.valid.rank_ne_bot ⟨v, hv⟩).1 hne
              rw [hsat_eq] at hs; exact hvM (of_decide_eq_true hs)
            rw [hbot_s, hbot_r, WithBot.map_bot]
        · have hzp : z.1 ∈ c.bag.erase v := mem_erase.2 ⟨hzv, z.2⟩
          have hz_eq : z = ⟨z.1, erase_subset v c.bag hzp⟩ := Subtype.ext rfl
          have hzp_bag := hbag ⟨z.1, hzp⟩
          rw [hz_eq]
          refine ⟨(hstep.2.2.2.1 ⟨z.1, hzp⟩).1.trans hzp_bag.1, ?_⟩
          rw [(hstep.2.2.2.1 ⟨z.1, hzp⟩).2.2, withBot_map_comp]
          exact hzp_bag.2
      have hih := deriv_agrees_inTab hr_sat c E_out dc wc ψ hψ hsub.2
        (NiceTD.ctxValid_forgetV hctx) hpart hM hME hre hbag_c
      have hxy := hih ⟨x.1, erase_subset v c.bag x.2⟩ ⟨y.1, erase_subset v c.bag y.2⟩
      rw [(hstep.2.2.2.2 x y).1, withBot_map_comp] at hxy
      exact hxy
  | .introE u v c, E_out, (s_p : BagState c.bag), ⟨⟨hu, hv⟩, s_c, jo, pick, ⟨hstep⟩, dc⟩,
      ⟨wc, jog⟩, ψ, hψ, hsub, hctx, hpart, hM, hME, hre, hbag, x, y => by
      dsimp only [NiceTD.bag] at x y hbag ⊢
      dsimp only [ordSpace] at ψ hbag ⊢
      dsimp only [derivEdges, NiceTD.introEdges, extractRank] at hpart hME hre ⊢
      have hψc : StrictMono (ψ ∘ jog.1.ι₁) := hψ.comp jog.1.mono₁
      have hpart_c : (↑c.introEdges : Set (Sym2 V)) ∪ insert s(u, v) E_out = G.edgeSet := by
        rw [← hpart]; ext e; simp; tauto
      have hME_c : derivEdges c dc = M ∩ c.introEdges := by
        ext e
        by_cases hec : e ∈ c.introEdges
        · have hne : e ≠ s(u, v) := fun eq => hsub.2.2.2.1 (eq ▸ hec)
          have he_p := Finset.ext_iff.1 hME e
          cases pick <;> simp only [Bool.false_eq_true, ↓reduceIte, mem_insert, mem_inter,
            hne, false_or, hec, or_true, and_true] at he_p ⊢
          · exact he_p
          · exact he_p
        · simp only [mem_inter, hec, and_false, iff_false]
          exact fun h => hec (derivEdges_subset_introEdges c dc h)
      have hre_c : ∀ z ∈ satVerts (derivEdges c dc),
          extractRank c dc wc (ψ ∘ jog.1.ι₁) z = r_root z := by
        intro z hz
        have hzp : z ∈ satVerts (if pick = true then insert s(u, v) (derivEdges c dc)
            else derivEdges c dc) := by
          obtain ⟨e, he, hze⟩ := mem_satVerts.1 hz
          refine mem_satVerts.2 ⟨e, ?_, hze⟩
          split_ifs
          · exact mem_insert_of_mem he
          · exact he
        have h1 := hre z hzp
        cases pick with
        | false => exact h1
        | true =>
          simp only [↓reduceIte] at h1
          have ⟨_, hmi_c⟩ := deriv_isMatching_and_matchedIn c dc hsub.2.2.2.2
          have hpick := hstep.2.2.2; simp only [↓reduceIte] at hpick
          have hne : ¬ (z = u ∨ z = v) := by
            rintro (rfl | rfl)
            · have := hpick.2.2.1; rw [hmi_c ⟨z, hu⟩] at this; exact of_decide_eq_false this hz
            · have := hpick.2.2.2.1; rw [hmi_c ⟨z, hv⟩] at this; exact of_decide_eq_false this hz
          simp only [hne, ↓reduceIte] at h1
          exact h1
      have hbag_c : ∀ z : c.bag,
          s_c.sat z = decide (z.1 ∈ satVerts M) ∧
          WithBot.map ((ψ ∘ jog.1.ι₁) ∘ (ordSpace c dc).rho wc) (s_c.rank z) = r_root z.1 := by
        intro z
        refine ⟨(hstep.1 z).1.symm.trans (hbag z).1, ?_⟩
        have hpin : (ψ ∘ jog.1.ι₁) ∘ (ordSpace c dc).rho wc = (ψ ∘ jog.1.ι₂) ∘ jo.ι₂ :=
          funext fun k => congrArg ψ (jog.2 k)
        rw [hpin, ← withBot_map_comp, ← (hstep.1 z).2, withBot_map_comp]
        exact (hbag z).2
      have hih := deriv_agrees_inTab hr_sat c (insert s(u, v) E_out) dc wc (ψ ∘ jog.1.ι₁) hψc
        hsub.2.2.2.2 (NiceTD.ctxValid_introE hsub hctx) hpart_c hM hME_c hre_c hbag_c
      let φ_J : Fin jo.L.val → ℚ := toRatMap (ψ ∘ jog.1.ι₂)
      have hφ_J : StrictMono φ_J := toRatMap_strictMono (hψ.comp jog.1.mono₂)
      have hcomp_c : φ_J ∘ jo.ι₂ = toRatMap ((ψ ∘ jog.1.ι₁) ∘ (ordSpace c dc).rho wc) :=
        funext fun k => congrArg (fun z : Fin L_glob => (z.val : ℚ)) (congrArg ψ (jog.2 k).symm)
      have hrank_rat : ∀ z : c.bag,
          WithBot.map φ_J (WithBot.map jo.ι₁ (s_p.rank z)) =
            if z.1 ∈ satVerts M then ↑(toRat r_root z.1) else ⊥ := by
        intro z
        rw [withBot_map_comp]
        change WithBot.map (toRatMap (ψ ∘ jog.1.ι₂ ∘ jo.ι₁)) (s_p.rank z) = _
        have hbz : WithBot.map (ψ ∘ jog.1.ι₂ ∘ jo.ι₁) (s_p.rank z) = r_root z.1 := (hbag z).2
        rw [withBot_map_toRatMap, hbz]
        by_cases hzM : z.1 ∈ satVerts M
        · simp only [hzM, ↓reduceIte]
          cases hr' : r_root z.1 with
          | bot => exact False.elim ((hr_sat z.1).2 hzM hr')
          | coe ℓ => simp [toRat, hr']
        · simp only [hzM, ↓reduceIte]
          have hbot : r_root z.1 = ⊥ := by by_contra hne; exact hzM ((hr_sat z.1).1 hne)
          rw [hbot, WithBot.map_bot]
      have hin_eq := congrFun (congrFun hstep.2.1 x) y
      change WithBot.map (toRatMap (ψ ∘ jog.1.ι₂ ∘ jo.ι₁)) (s_p.inTab x y) = _
      rw [show toRatMap (ψ ∘ jog.1.ι₂ ∘ jo.ι₁) = φ_J ∘ jo.ι₁ from rfl,
        ← withBot_map_comp, hin_eq, ← mmJoinBag_map_mono c.bag φ_J hφ_J.monotone]
      have hsep_e : ∀ {E' : Set (Sym2 V)} {a b z : V}, s(a, b) ∈ E' →
          s(b, z) ∈ ({s(u, v)} : Set (Sym2 V)) → b ∈ c.bag := by
        intro E' a b z _ hbz
        rcases Sym2.eq_iff.1 (Set.mem_singleton_iff.1 hbz) with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact hu
        · exact hv
      have hunion : (↑(insert s(u, v) c.introEdges) : Set (Sym2 V)) =
          (↑c.introEdges : Set (Sym2 V)) ∪ {s(u, v)} := by ext e; simp
      rw [hunion, bottleneckVal_union_eq_mmJoinList hsep_e x.2 y.2]
      symm
      refine mmJoinList_bag_eq_mmJoinBag c.bag _ _ _ _ ?_ ?_ x y
      · intro a b
        rw [withBot_map_comp, hcomp_c]
        exact (hih a b).symm
      · intro a b
        rw [edgeTab_map, (withBot_map_mono hφ_J.monotone).map_min,
          hrank_rat ⟨u, hu⟩, hrank_rat ⟨v, hv⟩]
        exact bottleneckVal_edge_eq_edgeTab (u := ⟨u, hu⟩) (v := ⟨v, hv⟩) hsub.1 a b
  | .join a b, E_out, (s_p : BagState a.bag), ⟨⟨hbag⟩, s_a, s_b, jo, ⟨hstep⟩, da, db⟩,
      ⟨wa, wb, jo1, jo2⟩, ψ, hψ, hsub, hctx, hpart, hM, hME, hre, hbag_p, x, y => by
      dsimp only [NiceTD.bag] at x y hbag_p ⊢
      dsimp only [ordSpace] at ψ hbag_p hre ⊢
      dsimp only [derivEdges, NiceTD.introEdges, extractRank] at hpart hME hre ⊢
      have hψa : StrictMono (ψ ∘ jo2.1.ι₁ ∘ jo1.1.ι₁) := hψ.comp (jo2.1.mono₁.comp jo1.1.mono₁)
      have hψb : StrictMono (ψ ∘ jo2.1.ι₂) := hψ.comp jo2.1.mono₂
      have hpart_a : (↑a.introEdges : Set (Sym2 V)) ∪ (E_out ∪ ↑b.introEdges) = G.edgeSet := by
        rw [← hpart]; ext e; simp; tauto
      have hpart_b : (↑b.introEdges : Set (Sym2 V)) ∪ (E_out ∪ ↑a.introEdges) = G.edgeSet := by
        rw [← hpart]; ext e; simp; tauto
      have hME_a : derivEdges a da = M ∩ a.introEdges := by
        ext e
        constructor
        · intro he
          have hp : e ∈ derivEdges a da ∪ derivEdges b db := mem_union_left _ he
          rw [hME] at hp
          exact mem_inter.2 ⟨(mem_inter.1 hp).1, derivEdges_subset_introEdges a da he⟩
        · intro he
          have hp : e ∈ M ∩ (a.introEdges ∪ b.introEdges) :=
            mem_inter.2 ⟨(mem_inter.1 he).1, mem_union_left _ (mem_inter.1 he).2⟩
          rw [← hME] at hp
          rcases mem_union.1 hp with ha' | hb'
          · exact ha'
          · exact False.elim (Finset.disjoint_left.1 hsub.2.2.1 (mem_inter.1 he).2
              (derivEdges_subset_introEdges b db hb'))
      have hME_b : derivEdges b db = M ∩ b.introEdges := by
        ext e
        constructor
        · intro he
          have hp : e ∈ derivEdges a da ∪ derivEdges b db := mem_union_right _ he
          rw [hME] at hp
          exact mem_inter.2 ⟨(mem_inter.1 hp).1, derivEdges_subset_introEdges b db he⟩
        · intro he
          have hp : e ∈ M ∩ (a.introEdges ∪ b.introEdges) :=
            mem_inter.2 ⟨(mem_inter.1 he).1, mem_union_right _ (mem_inter.1 he).2⟩
          rw [← hME] at hp
          rcases mem_union.1 hp with ha' | hb'
          · exact False.elim (Finset.disjoint_left.1 hsub.2.2.1
              (derivEdges_subset_introEdges a da ha') (mem_inter.1 he).2)
          · exact hb'
      have hre_a : ∀ z ∈ satVerts (derivEdges a da),
          extractRank a da wa (ψ ∘ jo2.1.ι₁ ∘ jo1.1.ι₁) z = r_root z := by
        intro z hz
        have hzp : z ∈ satVerts (derivEdges a da ∪ derivEdges b db) := by
          obtain ⟨e, he, hze⟩ := mem_satVerts.1 hz
          exact mem_satVerts.2 ⟨e, mem_union_left _ he, hze⟩
        have h1 : (match extractRank a da wa (ψ ∘ jo2.1.ι₁ ∘ jo1.1.ι₁) z with
            | (ℓ : Fin L_glob) => ↑ℓ
            | ⊥ => extractRank b db wb (ψ ∘ jo2.1.ι₂) z) = r_root z := hre z hzp
        have hne := (extractRank_ne_bot_iff a da wa (ψ ∘ jo2.1.ι₁ ∘ jo1.1.ι₁) z).2 hz
        cases hv : extractRank a da wa (ψ ∘ jo2.1.ι₁ ∘ jo1.1.ι₁) z with
        | bot => exact False.elim (hne hv)
        | coe ℓ => rw [hv] at h1; exact h1
      have hre_b : ∀ z ∈ satVerts (derivEdges b db),
          extractRank b db wb (ψ ∘ jo2.1.ι₂) z = r_root z := by
        intro z hz
        have hzp : z ∈ satVerts (derivEdges a da ∪ derivEdges b db) := by
          obtain ⟨e, he, hze⟩ := mem_satVerts.1 hz
          exact mem_satVerts.2 ⟨e, mem_union_right _ he, hze⟩
        have h1 : (match extractRank a da wa (ψ ∘ jo2.1.ι₁ ∘ jo1.1.ι₁) z with
            | (ℓ : Fin L_glob) => ↑ℓ
            | ⊥ => extractRank b db wb (ψ ∘ jo2.1.ι₂) z) = r_root z := hre z hzp
        have hnot_a : z ∉ satVerts (derivEdges a da) := by
          intro hza
          obtain ⟨ea, hea, hzea⟩ := mem_satVerts.1 hza
          obtain ⟨eb, heb, hzeb⟩ := mem_satVerts.1 hz
          have hne : ea ≠ eb := fun eq =>
            Finset.disjoint_left.1 hsub.2.2.1
              (derivEdges_subset_introEdges a da hea) (eq ▸ derivEdges_subset_introEdges b db heb)
          rw [hME_a] at hea; rw [hME_b] at heb
          exact hM.2 ea (mem_inter.1 hea).1 eb (mem_inter.1 heb).1 hne z hzea hzeb
        have ha_bot : extractRank a da wa (ψ ∘ jo2.1.ι₁ ∘ jo1.1.ι₁) z = ⊥ := by
          by_contra hne
          exact hnot_a ((extractRank_ne_bot_iff a da wa (ψ ∘ jo2.1.ι₁ ∘ jo1.1.ι₁) z).1 hne)
        rw [ha_bot] at h1
        exact h1
      have hbag_a : ∀ z : a.bag,
          s_a.sat z = decide (z.1 ∈ satVerts M) ∧
          WithBot.map ((ψ ∘ jo2.1.ι₁ ∘ jo1.1.ι₁) ∘ (ordSpace a da).rho wa) (s_a.rank z) =
            r_root z.1 := by
        intro z
        refine ⟨(hstep.1 z).1.symm.trans (hbag_p z).1, ?_⟩
        have hpin : (ψ ∘ jo2.1.ι₁ ∘ jo1.1.ι₁) ∘ (ordSpace a da).rho wa =
            (ψ ∘ jo2.1.ι₁ ∘ jo1.1.ι₂) ∘ jo.ι₂ :=
          funext fun k => congrArg (ψ ∘ jo2.1.ι₁) (jo1.2 k)
        rw [hpin, ← withBot_map_comp, ← (hstep.1 z).2.2.2.2.1, withBot_map_comp]
        exact (hbag_p z).2
      let hLb : s_b.numLevels = (s_b.cast hbag.symm).numLevels :=
        (BagState.cast_numLevels hbag.symm s_b).symm
      have hbag_b : ∀ z : b.bag,
          s_b.sat z = decide (z.1 ∈ satVerts M) ∧
          WithBot.map ((ψ ∘ jo2.1.ι₂) ∘ (ordSpace b db).rho wb) (s_b.rank z) = r_root z.1 := by
        intro z
        let z' : a.bag := ⟨z.1, hbag.symm ▸ z.2⟩
        have hsat_z : (s_b.cast hbag.symm).sat z' = s_b.sat z := BagState.cast_sat hbag.symm s_b z'
        refine ⟨hsat_z.symm.trans ((hstep.1 z').2.1.symm.trans (hbag_p z').1), ?_⟩
        have hpin : (ψ ∘ jo2.1.ι₂) ∘ (ordSpace b db).rho wb =
            (ψ ∘ jo2.1.ι₁ ∘ jo1.1.ι₂) ∘ jo.ι₃ ∘ Fin.cast hLb :=
          funext fun k => congrArg ψ (jo2.2 k).symm
        have hcast : WithBot.map (Fin.cast hLb) (s_b.rank z) = (s_b.cast hbag.symm).rank z' := by
          have := BagState.cast_rank hbag.symm s_b z'
          rw [← this, withBot_map_comp]
          have hid : Fin.cast hLb ∘ Fin.cast (BagState.cast_numLevels hbag.symm s_b) = id := by
            funext i; ext; rfl
          rw [hid, WithBot.map_id]; rfl
        rw [hpin, ← withBot_map_comp (ψ ∘ jo2.1.ι₁ ∘ jo1.1.ι₂),
          ← withBot_map_comp jo.ι₃ (Fin.cast hLb), hcast, ← (hstep.1 z').2.2.2.2.2,
          withBot_map_comp]
        exact (hbag_p z').2
      have hiha := deriv_agrees_inTab hr_sat a (E_out ∪ ↑b.introEdges) da wa
        (ψ ∘ jo2.1.ι₁ ∘ jo1.1.ι₁) hψa hsub.2.2.2.1 (NiceTD.ctxValid_join_left hsub hctx)
        hpart_a hM hME_a hre_a hbag_a
      have hihb := deriv_agrees_inTab hr_sat b (E_out ∪ ↑a.introEdges) db wb (ψ ∘ jo2.1.ι₂) hψb
        hsub.2.2.2.2 (NiceTD.ctxValid_join_right hsub hctx) hpart_b hM hME_b hre_b hbag_b
      let φ_J : Fin jo.L.val → ℚ := toRatMap (ψ ∘ jo2.1.ι₁ ∘ jo1.1.ι₂)
      have hφ_J : StrictMono φ_J := toRatMap_strictMono (hψ.comp (jo2.1.mono₁.comp jo1.1.mono₂))
      have hcomp_a : φ_J ∘ jo.ι₂ =
          toRatMap ((ψ ∘ jo2.1.ι₁ ∘ jo1.1.ι₁) ∘ (ordSpace a da).rho wa) :=
        funext fun k => congrArg (fun z : Fin L_glob => (z.val : ℚ))
          (congrArg (ψ ∘ jo2.1.ι₁) (jo1.2 k).symm)
      have hcomp_b : φ_J ∘ jo.ι₃ ∘ Fin.cast hLb =
          toRatMap ((ψ ∘ jo2.1.ι₂) ∘ (ordSpace b db).rho wb) :=
        funext fun k => congrArg (fun z : Fin L_glob => (z.val : ℚ)) (congrArg ψ (jo2.2 k))
      have hin_eq := congrFun (congrFun hstep.2.1 x) y
      change WithBot.map (toRatMap (ψ ∘ jo2.1.ι₁ ∘ jo1.1.ι₂ ∘ jo.ι₁)) (s_p.inTab x y) = _
      rw [show toRatMap (ψ ∘ jo2.1.ι₁ ∘ jo1.1.ι₂ ∘ jo.ι₁) = φ_J ∘ jo.ι₁ from rfl,
        ← withBot_map_comp, hin_eq, ← mmJoinBag_map_mono a.bag φ_J hφ_J.monotone]
      have hsep : ∀ {p q z : V}, s(p, q) ∈ (↑a.introEdges : Set (Sym2 V)) →
          s(q, z) ∈ (↑b.introEdges : Set (Sym2 V)) → q ∈ a.bag := NiceTD.join_sep hsub
      rw [coe_union, bottleneckVal_union_eq_mmJoinList hsep x.2 y.2]
      symm
      refine mmJoinList_bag_eq_mmJoinBag a.bag _ _ _ _ ?_ ?_ x y
      · intro p q
        rw [withBot_map_comp, hcomp_a]
        exact (hiha p q).symm
      · intro p q
        rw [withBot_map_comp]
        have hcast : (s_b.cast hbag.symm).inTab p q =
            WithBot.map (Fin.cast hLb) (s_b.inTab ⟨p.1, hbag ▸ p.2⟩ ⟨q.1, hbag ▸ q.2⟩) := by
          have := BagState.cast_inTab hbag.symm s_b p q
          rw [← this, withBot_map_comp]
          have hid : Fin.cast hLb ∘ Fin.cast (BagState.cast_numLevels hbag.symm s_b) = id := by
            funext i; ext; rfl
          rw [hid, WithBot.map_id]; rfl
        rw [hcast, withBot_map_comp]
        change bottleneckVal G (↑b.introEdges) (satVerts M) (toRat r_root) p.1 q.1 =
          WithBot.map (φ_J ∘ jo.ι₃ ∘ Fin.cast hLb)
            (s_b.inTab ⟨p.1, hbag ▸ p.2⟩ ⟨q.1, hbag ▸ q.2⟩)
        rw [hcomp_b]
        exact (hihb ⟨p.1, hbag ▸ p.2⟩ ⟨q.1, hbag ▸ q.2⟩).symm

/-- Join-node helper for `deriv_agrees_and_cert`, factored out for fast elaboration. -/
private lemma deriv_agrees_and_cert_join {G : SimpleGraph V} {t L_glob : ℕ}
    {M : Finset (Sym2 V)} {r_root : V → WithBot (Fin L_glob)}
    (hr_sat : ∀ x : V, r_root x ≠ ⊥ ↔ x ∈ satVerts M)
    (a b : NiceTD V) (E_out : Set (Sym2 V)) {s_p : BagState a.bag}
    (hbag : a.bag = b.bag) (s_a : BagState a.bag) (s_b : BagState b.bag)
    (jo : JointOrder3 s_p.numLevels s_a.numLevels (s_b.cast hbag.symm).numLevels)
    (hstep : JoinStep s_p s_a (s_b.cast hbag.symm) jo)
    (da : Deriv a s_a) (db : Deriv b s_b)
    (wa : (ordSpace a da).Carrier) (wb : (ordSpace b db).Carrier)
    (jo1 : { j // IsPinned ((ordSpace a da).rho wa) jo.ι₂ j })
    (jo2 : { j // IsPinned (jo1.1.ι₂ ∘ jo.ι₃ ∘
        Fin.cast (BagState.cast_numLevels hbag.symm s_b).symm) ((ordSpace b db).rho wb) j })
    (ψ : Fin jo2.1.L.val → Fin L_glob)
    (hψ : StrictMono ψ)
    (hsub : NiceTD.SubtreeValid G t (.join a b))
    (hctx : NiceTD.CtxValid G (.join a b) E_out)
    (hpart : (↑(a.introEdges ∪ b.introEdges) : Set (Sym2 V)) ∪ E_out = G.edgeSet)
    (hM : IsMatching G M)
    (hME : derivEdges a da ∪ derivEdges b db = M ∩ (a.introEdges ∪ b.introEdges))
    (hre : ∀ x ∈ satVerts (derivEdges a da ∪ derivEdges b db),
      (match extractRank a da wa (ψ ∘ jo2.1.ι₁ ∘ jo1.1.ι₁) x with
       | (ℓ : Fin L_glob) => ↑ℓ
       | ⊥ => extractRank b db wb (ψ ∘ jo2.1.ι₂) x) = r_root x)
    (hbag_p : ∀ x : a.bag,
      s_p.sat x = decide (x.1 ∈ satVerts M) ∧
      WithBot.map (ψ ∘ jo2.1.ι₁ ∘ jo1.1.ι₂ ∘ jo.ι₁) (s_p.rank x) = r_root x.1)
    (hout : ∀ x y : a.bag,
      WithBot.map (toRatMap (ψ ∘ jo2.1.ι₁ ∘ jo1.1.ι₂ ∘ jo.ι₁)) (s_p.outTab x y) =
        bottleneckVal G E_out (satVerts M) (toRat r_root) x.1 y.1)
    (hin : ∀ x y : a.bag,
      WithBot.map (toRatMap (ψ ∘ jo2.1.ι₁ ∘ jo1.1.ι₂ ∘ jo.ι₁)) (s_p.inTab x y) =
        bottleneckVal G (↑(a.introEdges ∪ b.introEdges)) (satVerts M) (toRat r_root) x.1 y.1)
    (hmi_p : ∀ x : a.bag,
      s_p.matchedIn x = decide (x.1 ∈ satVerts (derivEdges a da ∪ derivEdges b db)))
    (iha : ∀ (E_out' : Set (Sym2 V)) (ψa : Fin ((ordSpace a da).len wa) → Fin L_glob),
      StrictMono ψa →
      NiceTD.CtxValid G a E_out' →
      (↑a.introEdges : Set (Sym2 V)) ∪ E_out' = G.edgeSet →
      derivEdges a da = M ∩ a.introEdges →
      (∀ x ∈ satVerts (derivEdges a da), extractRank a da wa ψa x = r_root x) →
      (∀ x : a.bag,
        s_a.sat x = decide (x.1 ∈ satVerts M) ∧
        WithBot.map (ψa ∘ (ordSpace a da).rho wa) (s_a.rank x) = r_root x.1) →
      (∀ x y : a.bag,
        WithBot.map (toRatMap (ψa ∘ (ordSpace a da).rho wa)) (s_a.outTab x y) =
          bottleneckVal G E_out' (satVerts M) (toRat r_root) x.1 y.1) →
      AgreesAt G M (toRat r_root) a E_out' da wa (toRatMap ψa) ∧
      (∀ u v : V, s(u, v) ∈ derivEdges a da →
        ¬ ReachAt G (G.edgeSet \ {s(u, v)}) (satVerts M) (toRat r_root) (toRat r_root u) u v))
    (ihb : ∀ (E_out' : Set (Sym2 V)) (ψb : Fin ((ordSpace b db).len wb) → Fin L_glob),
      StrictMono ψb →
      NiceTD.CtxValid G b E_out' →
      (↑b.introEdges : Set (Sym2 V)) ∪ E_out' = G.edgeSet →
      derivEdges b db = M ∩ b.introEdges →
      (∀ x ∈ satVerts (derivEdges b db), extractRank b db wb ψb x = r_root x) →
      (∀ x : b.bag,
        s_b.sat x = decide (x.1 ∈ satVerts M) ∧
        WithBot.map (ψb ∘ (ordSpace b db).rho wb) (s_b.rank x) = r_root x.1) →
      (∀ x y : b.bag,
        WithBot.map (toRatMap (ψb ∘ (ordSpace b db).rho wb)) (s_b.outTab x y) =
          bottleneckVal G E_out' (satVerts M) (toRat r_root) x.1 y.1) →
      AgreesAt G M (toRat r_root) b E_out' db wb (toRatMap ψb) ∧
      (∀ u v : V, s(u, v) ∈ derivEdges b db →
        ¬ ReachAt G (G.edgeSet \ {s(u, v)}) (satVerts M) (toRat r_root) (toRat r_root u) u v)) :
    AgreesAt G M (toRat r_root) (.join a b) E_out
      (⟨⟨hbag⟩, s_a, s_b, jo, ⟨hstep⟩, da, db⟩ : Deriv (.join a b) s_p)
      ⟨wa, wb, jo1, jo2⟩ (toRatMap ψ) ∧
    (∀ u v : V, s(u, v) ∈ derivEdges a da ∪ derivEdges b db →
      ¬ ReachAt G (G.edgeSet \ {s(u, v)}) (satVerts M) (toRat r_root) (toRat r_root u) u v) := by
  have hψa : StrictMono (ψ ∘ jo2.1.ι₁ ∘ jo1.1.ι₁) := hψ.comp (jo2.1.mono₁.comp jo1.1.mono₁)
  have hψb : StrictMono (ψ ∘ jo2.1.ι₂) := hψ.comp jo2.1.mono₂
  have hpart_a : (↑a.introEdges : Set (Sym2 V)) ∪ (E_out ∪ ↑b.introEdges) = G.edgeSet := by
    rw [← hpart]; ext e; simp; tauto
  have hpart_b : (↑b.introEdges : Set (Sym2 V)) ∪ (E_out ∪ ↑a.introEdges) = G.edgeSet := by
    rw [← hpart]; ext e; simp; tauto
  have hME_a : derivEdges a da = M ∩ a.introEdges := by
    ext e
    constructor
    · intro he
      have hp : e ∈ derivEdges a da ∪ derivEdges b db := mem_union_left _ he
      rw [hME] at hp
      exact mem_inter.2 ⟨(mem_inter.1 hp).1, derivEdges_subset_introEdges a da he⟩
    · intro he
      have hp : e ∈ M ∩ (a.introEdges ∪ b.introEdges) :=
        mem_inter.2 ⟨(mem_inter.1 he).1, mem_union_left _ (mem_inter.1 he).2⟩
      rw [← hME] at hp
      rcases mem_union.1 hp with ha' | hb'
      · exact ha'
      · exact False.elim (Finset.disjoint_left.1 hsub.2.2.1 (mem_inter.1 he).2
          (derivEdges_subset_introEdges b db hb'))
  have hME_b : derivEdges b db = M ∩ b.introEdges := by
    ext e
    constructor
    · intro he
      have hp : e ∈ derivEdges a da ∪ derivEdges b db := mem_union_right _ he
      rw [hME] at hp
      exact mem_inter.2 ⟨(mem_inter.1 hp).1, derivEdges_subset_introEdges b db he⟩
    · intro he
      have hp : e ∈ M ∩ (a.introEdges ∪ b.introEdges) :=
        mem_inter.2 ⟨(mem_inter.1 he).1, mem_union_right _ (mem_inter.1 he).2⟩
      rw [← hME] at hp
      rcases mem_union.1 hp with ha' | hb'
      · exact False.elim (Finset.disjoint_left.1 hsub.2.2.1
          (derivEdges_subset_introEdges a da ha') (mem_inter.1 he).2)
      · exact hb'
  have hre_a : ∀ z ∈ satVerts (derivEdges a da),
      extractRank a da wa (ψ ∘ jo2.1.ι₁ ∘ jo1.1.ι₁) z = r_root z := by
    intro z hz
    have hzp : z ∈ satVerts (derivEdges a da ∪ derivEdges b db) := by
      obtain ⟨e, he, hze⟩ := mem_satVerts.1 hz
      exact mem_satVerts.2 ⟨e, mem_union_left _ he, hze⟩
    have h1 := hre z hzp
    have hne := (extractRank_ne_bot_iff a da wa (ψ ∘ jo2.1.ι₁ ∘ jo1.1.ι₁) z).2 hz
    cases hv : extractRank a da wa (ψ ∘ jo2.1.ι₁ ∘ jo1.1.ι₁) z with
    | bot => exact False.elim (hne hv)
    | coe ℓ => rw [hv] at h1; exact h1
  have hre_b : ∀ z ∈ satVerts (derivEdges b db),
      extractRank b db wb (ψ ∘ jo2.1.ι₂) z = r_root z := by
    intro z hz
    have hzp : z ∈ satVerts (derivEdges a da ∪ derivEdges b db) := by
      obtain ⟨e, he, hze⟩ := mem_satVerts.1 hz
      exact mem_satVerts.2 ⟨e, mem_union_right _ he, hze⟩
    have h1 := hre z hzp
    have hnot_a : z ∉ satVerts (derivEdges a da) := by
      intro hza
      obtain ⟨ea, hea, hzea⟩ := mem_satVerts.1 hza
      obtain ⟨eb, heb, hzeb⟩ := mem_satVerts.1 hz
      have hne : ea ≠ eb := fun eq =>
        Finset.disjoint_left.1 hsub.2.2.1
          (derivEdges_subset_introEdges a da hea) (eq ▸ derivEdges_subset_introEdges b db heb)
      rw [hME_a] at hea; rw [hME_b] at heb
      exact hM.2 ea (mem_inter.1 hea).1 eb (mem_inter.1 heb).1 hne z hzea hzeb
    have ha_bot : extractRank a da wa (ψ ∘ jo2.1.ι₁ ∘ jo1.1.ι₁) z = ⊥ := by
      by_contra hne
      exact hnot_a ((extractRank_ne_bot_iff a da wa (ψ ∘ jo2.1.ι₁ ∘ jo1.1.ι₁) z).1 hne)
    rw [ha_bot] at h1
    exact h1
  have hbag_a : ∀ z : a.bag,
      s_a.sat z = decide (z.1 ∈ satVerts M) ∧
      WithBot.map ((ψ ∘ jo2.1.ι₁ ∘ jo1.1.ι₁) ∘ (ordSpace a da).rho wa) (s_a.rank z) =
        r_root z.1 := by
    intro z
    refine ⟨(hstep.1 z).1.symm.trans (hbag_p z).1, ?_⟩
    have hpin : (ψ ∘ jo2.1.ι₁ ∘ jo1.1.ι₁) ∘ (ordSpace a da).rho wa =
        (ψ ∘ jo2.1.ι₁ ∘ jo1.1.ι₂) ∘ jo.ι₂ :=
      funext fun k => congrArg (ψ ∘ jo2.1.ι₁) (jo1.2 k)
    rw [hpin, ← withBot_map_comp, ← (hstep.1 z).2.2.2.2.1, withBot_map_comp]
    exact (hbag_p z).2
  let hLb : s_b.numLevels = (s_b.cast hbag.symm).numLevels :=
    (BagState.cast_numLevels hbag.symm s_b).symm
  have hbag_b : ∀ z : b.bag,
      s_b.sat z = decide (z.1 ∈ satVerts M) ∧
      WithBot.map ((ψ ∘ jo2.1.ι₂) ∘ (ordSpace b db).rho wb) (s_b.rank z) = r_root z.1 := by
    intro z
    let z' : a.bag := ⟨z.1, hbag.symm ▸ z.2⟩
    have hsat_z : (s_b.cast hbag.symm).sat z' = s_b.sat z := BagState.cast_sat hbag.symm s_b z'
    refine ⟨hsat_z.symm.trans ((hstep.1 z').2.1.symm.trans (hbag_p z').1), ?_⟩
    have hpin : (ψ ∘ jo2.1.ι₂) ∘ (ordSpace b db).rho wb =
        (ψ ∘ jo2.1.ι₁ ∘ jo1.1.ι₂) ∘ jo.ι₃ ∘ Fin.cast hLb :=
      funext fun k => congrArg ψ (jo2.2 k).symm
    have hcast : WithBot.map (Fin.cast hLb) (s_b.rank z) = (s_b.cast hbag.symm).rank z' := by
      have := BagState.cast_rank hbag.symm s_b z'
      rw [← this, withBot_map_comp]
      have hid : Fin.cast hLb ∘ Fin.cast (BagState.cast_numLevels hbag.symm s_b) = id := by
        funext i; ext; rfl
      rw [hid, WithBot.map_id]; rfl
    rw [hpin, ← withBot_map_comp (ψ ∘ jo2.1.ι₁ ∘ jo1.1.ι₂),
      ← withBot_map_comp jo.ι₃ (Fin.cast hLb), hcast, ← (hstep.1 z').2.2.2.2.2,
      withBot_map_comp]
    exact (hbag_p z').2
  have hin_a := deriv_agrees_inTab hr_sat a (E_out ∪ ↑b.introEdges) da wa
    (ψ ∘ jo2.1.ι₁ ∘ jo1.1.ι₁) hψa hsub.2.2.2.1 (NiceTD.ctxValid_join_left hsub hctx)
    hpart_a hM hME_a hre_a hbag_a
  have hin_b := deriv_agrees_inTab hr_sat b (E_out ∪ ↑a.introEdges) db wb
    (ψ ∘ jo2.1.ι₂) hψb hsub.2.2.2.2 (NiceTD.ctxValid_join_right hsub hctx)
    hpart_b hM hME_b hre_b hbag_b
  let φ_J : Fin jo.L.val → ℚ := toRatMap (ψ ∘ jo2.1.ι₁ ∘ jo1.1.ι₂)
  have hφ_J : StrictMono φ_J := toRatMap_strictMono (hψ.comp (jo2.1.mono₁.comp jo1.1.mono₂))
  have hcomp_a : φ_J ∘ jo.ι₂ =
      toRatMap ((ψ ∘ jo2.1.ι₁ ∘ jo1.1.ι₁) ∘ (ordSpace a da).rho wa) :=
    funext fun k => congrArg (fun z : Fin L_glob => (z.val : ℚ))
      (congrArg (ψ ∘ jo2.1.ι₁) (jo1.2 k).symm)
  have hcomp_b : φ_J ∘ jo.ι₃ ∘ Fin.cast hLb =
      toRatMap ((ψ ∘ jo2.1.ι₂) ∘ (ordSpace b db).rho wb) :=
    funext fun k => congrArg (fun z : Fin L_glob => (z.val : ℚ)) (congrArg ψ (jo2.2 k))
  have hout_a : ∀ x y : a.bag,
      WithBot.map (toRatMap ((ψ ∘ jo2.1.ι₁ ∘ jo1.1.ι₁) ∘ (ordSpace a da).rho wa))
        (s_a.outTab x y) =
        bottleneckVal G (E_out ∪ ↑b.introEdges) (satVerts M) (toRat r_root) x.1 y.1 := by
    intro x y
    have heq := congrFun (congrFun hstep.2.2.1 x) y
    rw [← hcomp_a, ← withBot_map_comp, heq, ← mmJoinBag_map_mono a.bag φ_J hφ_J.monotone]
    have hsep : ∀ {p q z : V}, s(p, q) ∈ E_out →
        s(q, z) ∈ (↑b.introEdges : Set (Sym2 V)) → q ∈ a.bag :=
      fun hpq hqz => hctx.boundary _ _ (by rw [Sym2.eq_swap]; exact hpq)
        (mem_union_right _ (NiceTD.endpoints_mem_allVerts hsub.2.2.2.2 hqz).1)
    rw [bottleneckVal_union_eq_mmJoinList hsep x.2 y.2]
    symm
    refine mmJoinList_bag_eq_mmJoinBag a.bag _ _ _ _ ?_ ?_ x y
    · intro p q; rw [withBot_map_comp]; exact (hout p q).symm
    · intro p q
      rw [withBot_map_comp]
      have hcast : (s_b.cast hbag.symm).inTab p q =
          WithBot.map (Fin.cast hLb) (s_b.inTab ⟨p.1, hbag ▸ p.2⟩ ⟨q.1, hbag ▸ q.2⟩) := by
        have := BagState.cast_inTab hbag.symm s_b p q
        rw [← this, withBot_map_comp]
        have hid : Fin.cast hLb ∘ Fin.cast (BagState.cast_numLevels hbag.symm s_b) = id := by
          funext i; ext; rfl
        rw [hid, WithBot.map_id]; rfl
      rw [hcast, withBot_map_comp]
      change bottleneckVal G (↑b.introEdges) (satVerts M) (toRat r_root) p.1 q.1 =
        WithBot.map (φ_J ∘ jo.ι₃ ∘ Fin.cast hLb) (s_b.inTab ⟨p.1, hbag ▸ p.2⟩ ⟨q.1, hbag ▸ q.2⟩)
      rw [hcomp_b]
      exact (hin_b ⟨p.1, hbag ▸ p.2⟩ ⟨q.1, hbag ▸ q.2⟩).symm
  have hout_b : ∀ x y : b.bag,
      WithBot.map (toRatMap ((ψ ∘ jo2.1.ι₂) ∘ (ordSpace b db).rho wb)) (s_b.outTab x y) =
        bottleneckVal G (E_out ∪ ↑a.introEdges) (satVerts M) (toRat r_root) x.1 y.1 := by
    intro x y
    let x' : a.bag := ⟨x.1, hbag.symm ▸ x.2⟩
    let y' : a.bag := ⟨y.1, hbag.symm ▸ y.2⟩
    have heq := congrFun (congrFun hstep.2.2.2 x') y'
    have hcast : (s_b.cast hbag.symm).outTab x' y' =
        WithBot.map (Fin.cast hLb) (s_b.outTab x y) := by
      have := BagState.cast_outTab hbag.symm s_b x' y'
      rw [← this, withBot_map_comp]
      have hid : Fin.cast hLb ∘ Fin.cast (BagState.cast_numLevels hbag.symm s_b) = id := by
        funext i; ext; rfl
      rw [hid, WithBot.map_id]; rfl
    rw [← hcomp_b, ← withBot_map_comp, ← withBot_map_comp, ← hcast, heq,
      ← mmJoinBag_map_mono a.bag φ_J hφ_J.monotone]
    have hsep : ∀ {p q z : V}, s(p, q) ∈ E_out →
        s(q, z) ∈ (↑a.introEdges : Set (Sym2 V)) → q ∈ a.bag :=
      fun hpq hqz => hctx.boundary _ _ (by rw [Sym2.eq_swap]; exact hpq)
        (mem_union_left _ (NiceTD.endpoints_mem_allVerts hsub.2.2.2.1 hqz).1)
    rw [bottleneckVal_union_eq_mmJoinList hsep x'.2 y'.2]
    symm
    refine mmJoinList_bag_eq_mmJoinBag a.bag _ _ _ _ ?_ ?_ x' y'
    · intro p q; rw [withBot_map_comp]; exact (hout p q).symm
    · intro p q; rw [withBot_map_comp, hcomp_a]; exact (hin_a p q).symm
  obtain ⟨hag_a, hcert_a⟩ := iha (E_out ∪ ↑b.introEdges) (ψ ∘ jo2.1.ι₁ ∘ jo1.1.ι₁) hψa
    (NiceTD.ctxValid_join_left hsub hctx) hpart_a hME_a hre_a hbag_a hout_a
  obtain ⟨hag_b, hcert_b⟩ := ihb (E_out ∪ ↑a.introEdges) (ψ ∘ jo2.1.ι₂) hψb
    (NiceTD.ctxValid_join_right hsub hctx) hpart_b hME_b hre_b hbag_b hout_b
  refine ⟨⟨toRatMap_strictMono hψ, hME, fun x => ?_, fun x y => ⟨hin x y, hout x y⟩,
    hag_a, hag_b⟩, fun u v huv => ?_⟩
  · refine ⟨(hbag_p x).1, by rw [hmi_p x, hME]; rfl, ?_⟩
    change WithBot.map (toRatMap (ψ ∘ jo2.1.ι₁ ∘ jo1.1.ι₂ ∘ jo.ι₁)) (s_p.rank x) = _
    rw [withBot_map_toRatMap, (hbag_p x).2]
    by_cases hxM : x.1 ∈ satVerts M
    · simp only [hxM, ↓reduceIte]
      cases hr' : r_root x.1 with
      | bot => exact False.elim ((hr_sat x.1).2 hxM hr')
      | coe ℓ => simp [toRat, hr']
    · simp only [hxM, ↓reduceIte]
      have hbot : r_root x.1 = ⊥ := by by_contra hne; exact hxM ((hr_sat x.1).1 hne)
      rw [hbot, WithBot.map_bot]
  · rcases mem_union.1 huv with ha | hb
    · exact hcert_a u v ha
    · exact hcert_b u v hb

/-- Top-down propagation establishing `AgreesAt G M (toRat r_root)` AND the bridge-free rank
certificate property on every edge picked inside `td`. -/
private lemma deriv_agrees_and_cert {G : SimpleGraph V} {t L_glob : ℕ}
    {M : Finset (Sym2 V)} {r_root : V → WithBot (Fin L_glob)}
    (hr_sat : ∀ x : V, r_root x ≠ ⊥ ↔ x ∈ satVerts M) :
    ∀ (td : NiceTD V) (E_out : Set (Sym2 V)) {s : BagState td.bag} (d : Deriv td s)
      (w : (ordSpace td d).Carrier) (ψ : Fin ((ordSpace td d).len w) → Fin L_glob),
      StrictMono ψ →
      NiceTD.SubtreeValid G t td →
      NiceTD.CtxValid G td E_out →
      (↑td.introEdges : Set (Sym2 V)) ∪ E_out = G.edgeSet →
      IsMatching G M →
      derivEdges td d = M ∩ td.introEdges →
      (∀ x ∈ satVerts (derivEdges td d), extractRank td d w ψ x = r_root x) →
      (∀ x : td.bag,
        s.sat x = decide (x.1 ∈ satVerts M) ∧
        WithBot.map (ψ ∘ (ordSpace td d).rho w) (s.rank x) = r_root x.1) →
      (∀ x y : td.bag,
        WithBot.map (toRatMap (ψ ∘ (ordSpace td d).rho w)) (s.outTab x y) =
          bottleneckVal G E_out (satVerts M) (toRat r_root) x.1 y.1) →
      AgreesAt G M (toRat r_root) td E_out d w (toRatMap ψ) ∧
      (∀ u v : V, s(u, v) ∈ derivEdges td d →
        ¬ ReachAt G (G.edgeSet \ {s(u, v)}) (satVerts M) (toRat r_root) (toRat r_root u) u v)
  | .leaf, _, _, _, _, _, hψ, _, _, _, _, hME, _, _, _ =>
      ⟨⟨toRatMap_strictMono hψ, hME, fun x => False.elim (notMem_empty x.1 x.2),
        fun x => False.elim (notMem_empty x.1 x.2)⟩, fun _ _ h => False.elim (notMem_empty _ h)⟩
  | .introV v c, E_out, (s_p : BagState (insert v c.bag)), ⟨s_c, ι, ⟨hstep⟩, dc⟩, ⟨wc, jog⟩,
      ψ, hψ, hsub, hctx, hpart, hM, hME, hre, hbag, hout => by
      have hin := deriv_agrees_inTab hr_sat (.introV v c) E_out
        (⟨s_c, ι, ⟨hstep⟩, dc⟩ : Deriv (.introV v c) s_p) ⟨wc, jog⟩ ψ hψ hsub hctx hpart hM hME
        hre hbag
      have ⟨_, hmi_p⟩ := deriv_isMatching_and_matchedIn (.introV v c)
        (⟨s_c, ι, ⟨hstep⟩, dc⟩ : Deriv (.introV v c) s_p) hsub
      dsimp only [NiceTD.bag] at hbag hout hin hmi_p
      dsimp only [ordSpace] at wc ψ hbag hout hin
      dsimp only [derivEdges, NiceTD.introEdges, extractRank] at hpart hME hre hin hmi_p ⊢
      have hψc : StrictMono (ψ ∘ jog.1.ι₁) := hψ.comp jog.1.mono₁
      have hbag_c : ∀ z : c.bag,
          s_c.sat z = decide (z.1 ∈ satVerts M) ∧
          WithBot.map ((ψ ∘ jog.1.ι₁) ∘ (ordSpace c dc).rho wc) (s_c.rank z) = r_root z.1 := by
        intro z
        have hz := hbag ⟨z.1, mem_insert_of_mem z.2⟩
        refine ⟨(hstep.2.2.2.1 z).1.symm.trans hz.1, ?_⟩
        have hpin : (ψ ∘ jog.1.ι₁) ∘ (ordSpace c dc).rho wc = (ψ ∘ jog.1.ι₂) ∘ ι.1 :=
          funext fun k => congrArg ψ (jog.2 k)
        rw [hpin, ← withBot_map_comp, ← (hstep.2.2.2.1 z).2.2]
        exact hz.2
      have hout_c : ∀ x y : c.bag,
          WithBot.map (toRatMap ((ψ ∘ jog.1.ι₁) ∘ (ordSpace c dc).rho wc)) (s_c.outTab x y) =
            bottleneckVal G E_out (satVerts M) (toRat r_root) x.1 y.1 := by
        intro x y
        have hpin : toRatMap ((ψ ∘ jog.1.ι₁) ∘ (ordSpace c dc).rho wc) =
            toRatMap (ψ ∘ jog.1.ι₂) ∘ ι.1 :=
          funext fun k => congrArg (fun z : Fin L_glob => (z.val : ℚ)) (congrArg ψ (jog.2 k))
        rw [hpin, ← withBot_map_comp, ← (hstep.2.2.2.2 x y).2]
        exact hout ⟨x.1, mem_insert_of_mem x.2⟩ ⟨y.1, mem_insert_of_mem y.2⟩
      obtain ⟨hag_c, hcert_c⟩ := deriv_agrees_and_cert hr_sat c E_out dc wc (ψ ∘ jog.1.ι₁) hψc
        hsub.2.2 (NiceTD.ctxValid_introV hsub hctx) hpart hM hME hre hbag_c hout_c
      refine ⟨⟨toRatMap_strictMono hψ, hME, fun x => ?_, fun x y => ⟨hin x y, hout x y⟩, hag_c⟩,
        hcert_c⟩
      refine ⟨(hbag x).1, by
        change s_p.matchedIn x = decide (x.1 ∈ satVerts (M ∩ c.introEdges))
        rw [hmi_p x]
        exact decide_eq_decide.2 (by rw [hME]), ?_⟩
      change WithBot.map (toRatMap (ψ ∘ jog.1.ι₂)) (s_p.rank x) = _
      have hbx : WithBot.map (ψ ∘ jog.1.ι₂) (s_p.rank x) = r_root x.1 := (hbag x).2
      rw [withBot_map_toRatMap, hbx]
      by_cases hxM : x.1 ∈ satVerts M
      · simp only [hxM, ↓reduceIte]
        cases hr' : r_root x.1 with
        | bot => exact False.elim ((hr_sat x.1).2 hxM hr')
        | coe ℓ => simp [toRat, hr']
      · simp only [hxM, ↓reduceIte]
        have hbot : r_root x.1 = ⊥ := by by_contra hne; exact hxM ((hr_sat x.1).1 hne)
        rw [hbot, WithBot.map_bot]
  | .forgetV v c, E_out, (s_p : BagState (c.bag.erase v)), ⟨⟨hv⟩, s_c, ι, ⟨hstep⟩, dc⟩, wc,
      ψ, hψ, hsub, hctx, hpart, hM, hME, hre, hbag, hout => by
      have hin := deriv_agrees_inTab hr_sat (.forgetV v c) E_out
        (⟨⟨hv⟩, s_c, ι, ⟨hstep⟩, dc⟩ : Deriv (.forgetV v c) s_p) wc ψ hψ hsub hctx hpart hM hME
        hre hbag
      have ⟨_, hmi_p⟩ := deriv_isMatching_and_matchedIn (.forgetV v c)
        (⟨⟨hv⟩, s_c, ι, ⟨hstep⟩, dc⟩ : Deriv (.forgetV v c) s_p) hsub
      dsimp only [NiceTD.bag] at hbag hout hin hmi_p
      dsimp only [ordSpace] at wc ψ hbag hout hin
      dsimp only [derivEdges, NiceTD.introEdges, extractRank] at hpart hME hre hin hmi_p ⊢
      have hbag_c : ∀ z : c.bag,
          s_c.sat z = decide (z.1 ∈ satVerts M) ∧
          WithBot.map (ψ ∘ (ordSpace c dc).rho wc) (s_c.rank z) = r_root z.1 := by
        intro z
        by_cases hzv : z.1 = v
        · have hz_eq : z = ⟨v, hv⟩ := Subtype.ext hzv
          rw [hz_eq]
          have hv_iff : v ∈ satVerts M ↔ v ∈ satVerts (derivEdges c dc) := by
            constructor
            · intro hvM
              obtain ⟨u, hvuM, _⟩ := hM.exists_partner hvM
              have hvuE : s(v, u) ∈ G.edgeSet := hM.1 s(v, u) hvuM
              rw [← hpart] at hvuE
              rcases hvuE with hinE | houtE
              · refine mem_satVerts.2 ⟨s(v, u), ?_, by simp⟩
                rw [hME]; exact mem_inter.2 ⟨hvuM, hinE⟩
              · exact False.elim (NiceTD.forgetV_no_outside_edge hsub hctx u houtE)
            · intro hvc
              obtain ⟨e, he, hve⟩ := mem_satVerts.1 hvc
              rw [hME] at he
              exact mem_satVerts.2 ⟨e, (mem_inter.1 he).1, hve⟩
          have ⟨_, hmi_c⟩ := deriv_isMatching_and_matchedIn c dc hsub.2
          have hsat_eq : s_c.sat ⟨v, hv⟩ = decide (v ∈ satVerts M) := by
            apply Bool.eq_iff_iff.2
            simp only [decide_eq_true_eq, hv_iff]
            constructor
            · intro hs
              have hm := hstep.2.1 hs
              rw [hmi_c ⟨v, hv⟩] at hm; exact of_decide_eq_true hm
            · intro hvc
              have hm : s_c.matchedIn ⟨v, hv⟩ = true := by
                rw [hmi_c ⟨v, hv⟩]; exact decide_eq_true hvc
              exact s_c.valid.matched_sat ⟨v, hv⟩ hm
          refine ⟨hsat_eq, ?_⟩
          by_cases hvc : v ∈ satVerts (derivEdges c dc)
          · rw [← extractRank_eq_bag_rank c dc wc ψ hsub.2 ⟨v, hv⟩ hvc, hre v hvc]
          · have hvM : v ∉ satVerts M := fun h => hvc (hv_iff.1 h)
            have hbot_r : r_root v = ⊥ := by by_contra hne; exact hvM ((hr_sat v).1 hne)
            have hbot_s : s_c.rank ⟨v, hv⟩ = ⊥ := by
              by_contra hne
              have hs : s_c.sat ⟨v, hv⟩ = true := (s_c.valid.rank_ne_bot ⟨v, hv⟩).1 hne
              rw [hsat_eq] at hs; exact hvM (of_decide_eq_true hs)
            rw [hbot_s, hbot_r, WithBot.map_bot]
        · have hzp : z.1 ∈ c.bag.erase v := mem_erase.2 ⟨hzv, z.2⟩
          have hz_eq : z = ⟨z.1, erase_subset v c.bag hzp⟩ := Subtype.ext rfl
          have hzp_bag := hbag ⟨z.1, hzp⟩
          rw [hz_eq]
          refine ⟨(hstep.2.2.2.1 ⟨z.1, hzp⟩).1.trans hzp_bag.1, ?_⟩
          rw [(hstep.2.2.2.1 ⟨z.1, hzp⟩).2.2, withBot_map_comp]
          exact hzp_bag.2
      have hout_c : ∀ x y : c.bag,
          WithBot.map (toRatMap (ψ ∘ (ordSpace c dc).rho wc)) (s_c.outTab x y) =
            bottleneckVal G E_out (satVerts M) (toRat r_root) x.1 y.1 := by
        intro x y
        have hv_bot : ∀ z : c.bag,
            bottleneckVal G E_out (satVerts M) (toRat r_root) v z.1 = ⊥ := by
          intro z
          by_cases hvz : v = z.1
          · rw [← hvz, bottleneckVal_diag]
          · cases hb : bottleneckVal G E_out (satVerts M) (toRat r_root) v z.1 with
            | bot => rfl
            | coe q =>
              have hreach : ReachAt G E_out (satVerts M) (toRat r_root) q v z.1 :=
                reachAt_iff_bottleneckVal.2 (Or.inr (le_of_eq hb.symm))
              have hstep' : ∀ a b, a ≠ b →
                  ReachAt G E_out (satVerts M) (toRat r_root) q a b →
                    ∃ w, s(a, w) ∈ E_out := by
                intro a b hab hr
                induction hr with
                | refl => exact False.elim (hab rfl)
                | @tail p w _ hpw ih' =>
                  by_cases hap : a = p
                  · subst hap; exact ⟨w, hpw.2.2.1⟩
                  · exact ih' hap
              obtain ⟨w0, hw0⟩ := hstep' v z.1 hvz hreach
              exact False.elim (NiceTD.forgetV_no_outside_edge hsub hctx w0 hw0)
        by_cases hxv : x.1 = v
        · have hx_eq : x = ⟨v, hv⟩ := Subtype.ext hxv
          rw [hx_eq, hstep.2.2.1 y, WithBot.map_bot]
          exact (hv_bot y).symm
        · by_cases hyv : y.1 = v
          · have hy_eq : y = ⟨v, hv⟩ := Subtype.ext hyv
            have hsym : s_c.outTab x ⟨v, hv⟩ = s_c.outTab ⟨v, hv⟩ x := s_c.valid.out_mm.symm x _
            rw [hy_eq, hsym, hstep.2.2.1 x, WithBot.map_bot, bottleneckVal_symm]
            exact (hv_bot x).symm
          · have hxp : x.1 ∈ c.bag.erase v := mem_erase.2 ⟨hxv, x.2⟩
            have hyp : y.1 ∈ c.bag.erase v := mem_erase.2 ⟨hyv, y.2⟩
            have hx_eq : x = ⟨x.1, erase_subset v c.bag hxp⟩ := Subtype.ext rfl
            have hy_eq : y = ⟨y.1, erase_subset v c.bag hyp⟩ := Subtype.ext rfl
            rw [hx_eq, hy_eq, (hstep.2.2.2.2 ⟨x.1, hxp⟩ ⟨y.1, hyp⟩).2, withBot_map_comp]
            exact hout ⟨x.1, hxp⟩ ⟨y.1, hyp⟩
      obtain ⟨hag_c, hcert_c⟩ := deriv_agrees_and_cert hr_sat c E_out dc wc ψ hψ hsub.2
        (NiceTD.ctxValid_forgetV hctx) hpart hM hME hre hbag_c hout_c
      refine ⟨⟨toRatMap_strictMono hψ, hME, fun x => ?_, fun x y => ⟨hin x y, hout x y⟩, hag_c⟩,
        hcert_c⟩
      refine ⟨(hbag x).1, by
        change s_p.matchedIn x = decide (x.1 ∈ satVerts (M ∩ c.introEdges))
        rw [hmi_p x]
        exact decide_eq_decide.2 (by rw [hME]), ?_⟩
      change WithBot.map (toRatMap (ψ ∘ (ordSpace c dc).rho wc ∘ ι.1)) (s_p.rank x) = _
      have hbx : WithBot.map (ψ ∘ (ordSpace c dc).rho wc ∘ ι.1) (s_p.rank x) = r_root x.1 :=
        (hbag x).2
      rw [withBot_map_toRatMap, hbx]
      by_cases hxM : x.1 ∈ satVerts M
      · simp only [hxM, ↓reduceIte]
        cases hr' : r_root x.1 with
        | bot => exact False.elim ((hr_sat x.1).2 hxM hr')
        | coe ℓ => simp [toRat, hr']
      · simp only [hxM, ↓reduceIte]
        have hbot : r_root x.1 = ⊥ := by by_contra hne; exact hxM ((hr_sat x.1).1 hne)
        rw [hbot, WithBot.map_bot]
  | .introE u v c, E_out, (s_p : BagState c.bag), ⟨⟨hu, hv⟩, s_c, jo, pick, ⟨hstep⟩, dc⟩,
      ⟨wc, jog⟩, ψ, hψ, hsub, hctx, hpart, hM, hME, hre, hbag, hout => by
      have hin := deriv_agrees_inTab hr_sat (.introE u v c) E_out
        (⟨⟨hu, hv⟩, s_c, jo, pick, ⟨hstep⟩, dc⟩ : Deriv (.introE u v c) s_p) ⟨wc, jog⟩ ψ hψ hsub
        hctx hpart hM hME hre hbag
      have ⟨_, hmi_p⟩ := deriv_isMatching_and_matchedIn (.introE u v c)
        (⟨⟨hu, hv⟩, s_c, jo, pick, ⟨hstep⟩, dc⟩ : Deriv (.introE u v c) s_p) hsub
      dsimp only [NiceTD.bag] at hbag hout hin hmi_p
      dsimp only [ordSpace] at wc ψ hbag hout hin
      dsimp only [derivEdges, NiceTD.introEdges, extractRank] at hpart hME hre hin hmi_p ⊢
      have hψc : StrictMono (ψ ∘ jog.1.ι₁) := hψ.comp jog.1.mono₁
      have hpart_c : (↑c.introEdges : Set (Sym2 V)) ∪ insert s(u, v) E_out = G.edgeSet := by
        rw [← hpart]; ext e; simp; tauto
      have hME_c : derivEdges c dc = M ∩ c.introEdges := by
        ext e
        by_cases hec : e ∈ c.introEdges
        · have hne : e ≠ s(u, v) := fun eq => hsub.2.2.2.1 (eq ▸ hec)
          have he_p := Finset.ext_iff.1 hME e
          cases pick <;> simp only [Bool.false_eq_true, ↓reduceIte, mem_insert, mem_inter,
            hne, false_or, hec, or_true, and_true] at he_p ⊢
          · exact he_p
          · exact he_p
        · simp only [mem_inter, hec, and_false, iff_false]
          exact fun h => hec (derivEdges_subset_introEdges c dc h)
      have hre_c : ∀ z ∈ satVerts (derivEdges c dc),
          extractRank c dc wc (ψ ∘ jog.1.ι₁) z = r_root z := by
        intro z hz
        have hzp : z ∈ satVerts (if pick = true then insert s(u, v) (derivEdges c dc)
            else derivEdges c dc) := by
          obtain ⟨e, he, hze⟩ := mem_satVerts.1 hz
          refine mem_satVerts.2 ⟨e, ?_, hze⟩
          split_ifs
          · exact mem_insert_of_mem he
          · exact he
        have h1 := hre z hzp
        cases pick with
        | false => exact h1
        | true =>
          simp only [↓reduceIte] at h1
          have ⟨_, hmi_c⟩ := deriv_isMatching_and_matchedIn c dc hsub.2.2.2.2
          have hpick := hstep.2.2.2; simp only [↓reduceIte] at hpick
          have hne : ¬ (z = u ∨ z = v) := by
            rintro (rfl | rfl)
            · have := hpick.2.2.1; rw [hmi_c ⟨z, hu⟩] at this; exact of_decide_eq_false this hz
            · have := hpick.2.2.2.1; rw [hmi_c ⟨z, hv⟩] at this; exact of_decide_eq_false this hz
          simp only [hne, ↓reduceIte] at h1
          exact h1
      have hbag_c : ∀ z : c.bag,
          s_c.sat z = decide (z.1 ∈ satVerts M) ∧
          WithBot.map ((ψ ∘ jog.1.ι₁) ∘ (ordSpace c dc).rho wc) (s_c.rank z) = r_root z.1 := by
        intro z
        refine ⟨(hstep.1 z).1.symm.trans (hbag z).1, ?_⟩
        have hpin : (ψ ∘ jog.1.ι₁) ∘ (ordSpace c dc).rho wc = (ψ ∘ jog.1.ι₂) ∘ jo.ι₂ :=
          funext fun k => congrArg ψ (jog.2 k)
        rw [hpin, ← withBot_map_comp, ← (hstep.1 z).2, withBot_map_comp]
        exact (hbag z).2
      let φ_J : Fin jo.L.val → ℚ := toRatMap (ψ ∘ jog.1.ι₂)
      have hφ_J : StrictMono φ_J := toRatMap_strictMono (hψ.comp jog.1.mono₂)
      have hcomp_c : φ_J ∘ jo.ι₂ = toRatMap ((ψ ∘ jog.1.ι₁) ∘ (ordSpace c dc).rho wc) :=
        funext fun k => congrArg (fun z : Fin L_glob => (z.val : ℚ)) (congrArg ψ (jog.2 k).symm)
      have hrank_rat : ∀ z : c.bag,
          WithBot.map φ_J (WithBot.map jo.ι₁ (s_p.rank z)) =
            if z.1 ∈ satVerts M then ↑(toRat r_root z.1) else ⊥ := by
        intro z
        rw [withBot_map_comp]
        change WithBot.map (toRatMap (ψ ∘ jog.1.ι₂ ∘ jo.ι₁)) (s_p.rank z) = _
        have hbz : WithBot.map (ψ ∘ jog.1.ι₂ ∘ jo.ι₁) (s_p.rank z) = r_root z.1 := (hbag z).2
        rw [withBot_map_toRatMap, hbz]
        by_cases hzM : z.1 ∈ satVerts M
        · simp only [hzM, ↓reduceIte]
          cases hr' : r_root z.1 with
          | bot => exact False.elim ((hr_sat z.1).2 hzM hr')
          | coe ℓ => simp [toRat, hr']
        · simp only [hzM, ↓reduceIte]
          have hbot : r_root z.1 = ⊥ := by by_contra hne; exact hzM ((hr_sat z.1).1 hne)
          rw [hbot, WithBot.map_bot]
      have hout_c : ∀ x y : c.bag,
          WithBot.map (toRatMap ((ψ ∘ jog.1.ι₁) ∘ (ordSpace c dc).rho wc)) (s_c.outTab x y) =
            bottleneckVal G (insert s(u, v) E_out) (satVerts M) (toRat r_root) x.1 y.1 := by
        intro x y
        have hout_eq := congrFun (congrFun hstep.2.2.1 x) y
        rw [← hcomp_c, ← withBot_map_comp, hout_eq, ← mmJoinBag_map_mono c.bag φ_J hφ_J.monotone]
        have hsep_e : ∀ {E' : Set (Sym2 V)} {a b z : V}, s(a, b) ∈ E' →
            s(b, z) ∈ ({s(u, v)} : Set (Sym2 V)) → b ∈ c.bag := by
          intro E' a b z _ hbz
          rcases Sym2.eq_iff.1 (Set.mem_singleton_iff.1 hbz) with ⟨rfl, _⟩ | ⟨rfl, _⟩
          · exact hu
          · exact hv
        have hunion : insert s(u, v) E_out = E_out ∪ {s(u, v)} := by ext e; simp
        rw [hunion, bottleneckVal_union_eq_mmJoinList hsep_e x.2 y.2]
        symm
        refine mmJoinList_bag_eq_mmJoinBag c.bag _ _ _ _ ?_ ?_ x y
        · intro a b
          rw [withBot_map_comp]
          exact (hout a b).symm
        · intro a b
          rw [edgeTab_map, (withBot_map_mono hφ_J.monotone).map_min,
            hrank_rat ⟨u, hu⟩, hrank_rat ⟨v, hv⟩]
          exact bottleneckVal_edge_eq_edgeTab (u := ⟨u, hu⟩) (v := ⟨v, hv⟩) hsub.1 a b
      obtain ⟨hag_c, hcert_c⟩ := deriv_agrees_and_cert hr_sat c (insert s(u, v) E_out) dc wc
        (ψ ∘ jog.1.ι₁) hψc hsub.2.2.2.2 (NiceTD.ctxValid_introE hsub hctx) hpart_c hM hME_c
        hre_c hbag_c hout_c
      have hin_c := deriv_agrees_inTab hr_sat c (insert s(u, v) E_out) dc wc (ψ ∘ jog.1.ι₁) hψc
        hsub.2.2.2.2 (NiceTD.ctxValid_introE hsub hctx) hpart_c hM hME_c hre_c hbag_c
      refine ⟨⟨toRatMap_strictMono hψ, hME, fun x => ?_, fun x y => ⟨hin x y, hout x y⟩, hag_c⟩,
        fun a b hab hr => ?_⟩
      · refine ⟨(hbag x).1, by
          change s_p.matchedIn x = decide (x.1 ∈ satVerts (M ∩ insert s(u, v) c.introEdges))
          rw [hmi_p x]
          exact decide_eq_decide.2 (by rw [hME]), ?_⟩
        change WithBot.map (toRatMap (ψ ∘ jog.1.ι₂ ∘ jo.ι₁)) (s_p.rank x) = _
        have hbx : WithBot.map (ψ ∘ jog.1.ι₂ ∘ jo.ι₁) (s_p.rank x) = r_root x.1 := (hbag x).2
        rw [withBot_map_toRatMap, hbx]
        by_cases hxM : x.1 ∈ satVerts M
        · simp only [hxM, ↓reduceIte]
          cases hr' : r_root x.1 with
          | bot => exact False.elim ((hr_sat x.1).2 hxM hr')
          | coe ℓ => simp [toRat, hr']
        · simp only [hxM, ↓reduceIte]
          have hbot : r_root x.1 = ⊥ := by by_contra hne; exact hxM ((hr_sat x.1).1 hne)
          rw [hbot, WithBot.map_bot]
      · cases pick with
        | false => exact hcert_c a b hab hr
        | true =>
          simp only [↓reduceIte] at hab
          rcases mem_insert.1 hab with heq | hc
          · have hpick := hstep.2.2.2; simp only [↓reduceIte] at hpick
            have hlt := hpick.2.2.2.2.2.1
            have hlt_rat : WithBot.map φ_J
                (mmJoinBag c.bag (fun x y => WithBot.map jo.ι₂ (s_c.inTab x y))
                  (fun x y => WithBot.map jo.ι₁ (s_p.outTab x y)) ⟨u, hu⟩ ⟨v, hv⟩) <
                WithBot.map φ_J (WithBot.map jo.ι₁ (s_p.rank ⟨u, hu⟩)) := by
              cases h1 : mmJoinBag c.bag (fun x y => WithBot.map jo.ι₂ (s_c.inTab x y))
                  (fun x y => WithBot.map jo.ι₁ (s_p.outTab x y)) ⟨u, hu⟩ ⟨v, hv⟩ with
              | bot =>
                cases h2 : WithBot.map jo.ι₁ (s_p.rank ⟨u, hu⟩) with
                | bot => rw [h1, h2] at hlt; exact False.elim ((lt_irrefl _) hlt)
                | coe j => exact WithBot.bot_lt_coe _
              | coe i =>
                cases h2 : WithBot.map jo.ι₁ (s_p.rank ⟨u, hu⟩) with
                | bot => rw [h1, h2] at hlt; exact False.elim (not_lt_bot hlt)
                | coe j =>
                  rw [h1, h2] at hlt
                  exact WithBot.coe_lt_coe.2 (hφ_J (WithBot.coe_lt_coe.1 hlt))
            have hdiff_eq : G.edgeSet \ {s(u, v)} = (↑c.introEdges : Set (Sym2 V)) ∪ E_out := by
              rw [← hpart]
              ext e
              simp only [coe_insert, Set.mem_sdiff, Set.mem_union,
                Set.mem_insert_iff, Set.mem_singleton_iff]
              have hnot_out : s(u, v) ∉ E_out :=
                Set.disjoint_left.1 hctx.disjoint_intro (mem_insert_self s(u, v) c.introEdges)
              constructor
              · rintro ⟨(rfl | hec) | heo, hne⟩
                · exact False.elim (hne rfl)
                · exact Or.inl hec
                · exact Or.inr heo
              · rintro (hec | heo)
                · exact ⟨Or.inl (Or.inr hec), fun h => hsub.2.2.2.1 (h ▸ hec)⟩
                · exact ⟨Or.inr heo, fun h => hnot_out (h ▸ heo)⟩
            have hsep_co : ∀ {p q z : V}, s(p, q) ∈ (↑c.introEdges : Set (Sym2 V)) →
                s(q, z) ∈ E_out → q ∈ c.bag :=
              fun hpq hqz =>
                hctx.boundary _ _ hqz (NiceTD.endpoints_mem_allVerts hsub.2.2.2.2 hpq).2
            have hjoin_eq : WithBot.map φ_J
                (mmJoinBag c.bag (fun x y => WithBot.map jo.ι₂ (s_c.inTab x y))
                  (fun x y => WithBot.map jo.ι₁ (s_p.outTab x y)) ⟨u, hu⟩ ⟨v, hv⟩) =
                bottleneckVal G (G.edgeSet \ {s(u, v)}) (satVerts M) (toRat r_root) u v := by
              rw [hdiff_eq, bottleneckVal_union_eq_mmJoinList hsep_co hu hv,
                ← mmJoinBag_map_mono c.bag φ_J hφ_J.monotone]
              symm
              refine mmJoinList_bag_eq_mmJoinBag c.bag _ _ _ _ ?_ ?_ ⟨u, hu⟩ ⟨v, hv⟩
              · intro p q; rw [withBot_map_comp, hcomp_c]; exact (hin_c p q).symm
              · intro p q; rw [withBot_map_comp]; exact (hout p q).symm
            have huvM : s(u, v) ∈ M := by
              have : s(u, v) ∈ insert s(u, v) (derivEdges c dc) := mem_insert_self _ _
              simp only [↓reduceIte] at hME
              rw [hME] at this; exact (mem_inter.1 this).1
            have huM : u ∈ satVerts M := mem_satVerts.2 ⟨s(u, v), huvM, by simp⟩
            rw [hjoin_eq, hrank_rat ⟨u, hu⟩] at hlt_rat
            simp only [huM, ↓reduceIte] at hlt_rat
            have hr_uv : ReachAt G (G.edgeSet \ {s(u, v)}) (satVerts M) (toRat r_root)
                (toRat r_root u) u v := by
              have heq_uv : r_root u = r_root v := by
                have hre_u := hre u (mem_satVerts.2 ⟨s(u, v),
                  by simp only [↓reduceIte]; exact mem_insert_self _ _, by simp⟩)
                have hre_v := hre v (mem_satVerts.2 ⟨s(u, v),
                  by simp only [↓reduceIte]; exact mem_insert_self _ _, by simp⟩)
                simp only [↓reduceIte, true_or, or_true] at hre_u hre_v
                exact hre_u.symm.trans hre_v
              have hrat_eq : toRat r_root v = toRat r_root u := by
                simp only [toRat, heq_uv]
              rcases Sym2.eq_iff.1 heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hr
              · rw [hrat_eq, Sym2.eq_swap] at hr
                exact hr.symm
            rcases reachAt_iff_bottleneckVal.1 hr_uv with huv_eq | hle
            · exact hsub.1.ne huv_eq
            · exact not_le_of_gt hlt_rat hle
          · exact hcert_c a b hc hr
  | .join a b, E_out, (s_p : BagState a.bag), ⟨⟨hbag⟩, s_a, s_b, jo, ⟨hstep⟩, da, db⟩,
      ⟨wa, wb, jo1, jo2⟩, ψ, hψ, hsub, hctx, hpart, hM, hME, hre, hbag_p, hout => by
      have hin := deriv_agrees_inTab hr_sat (.join a b) E_out
        (⟨⟨hbag⟩, s_a, s_b, jo, ⟨hstep⟩, da, db⟩ : Deriv (.join a b) s_p)
        ⟨wa, wb, jo1, jo2⟩ ψ hψ hsub hctx hpart hM hME hre hbag_p
      have ⟨_, hmi_p⟩ := deriv_isMatching_and_matchedIn (.join a b)
        (⟨⟨hbag⟩, s_a, s_b, jo, ⟨hstep⟩, da, db⟩ : Deriv (.join a b) s_p) hsub
      dsimp only [NiceTD.bag] at hbag_p hout hin hmi_p
      dsimp only [ordSpace] at ψ hbag_p hout hin
      dsimp only [derivEdges, NiceTD.introEdges, extractRank] at hpart hME hre hin hmi_p ⊢
      exact deriv_agrees_and_cert_join hr_sat a b E_out hbag s_a s_b jo hstep da db wa wb jo1 jo2
        ψ hψ hsub hctx hpart hM hME hre hbag_p hout hin hmi_p
        (fun E_out' ψa hψa hctxa hpa hMEa hrea hba houta =>
          deriv_agrees_and_cert hr_sat a E_out' da wa ψa hψa hsub.2.2.2.1 hctxa hpa hM hMEa hrea
            hba houta)
        (fun E_out' ψb hψb hctxb hpb hMEb hreb hbb houtb =>
          deriv_agrees_and_cert hr_sat b E_out' db wb ψb hψb hsub.2.2.2.2 hctxb hpb hM hMEb hreb
            hbb houtb)

/-- Auxiliary bag-level surjectivity: every active level of a `BagState` satisfying `AgreesAt`
occurs as `r z` for some `z ∈ satVerts M`. -/
private lemma bagState_active_mem_range {G : SimpleGraph V} {M : Finset (Sym2 V)} {r : V → ℚ}
    {B : Finset V} {s : BagState B} {E_in E_out : Set (Sym2 V)}
    {Φ : Fin s.numLevels → ℚ}
    (hr : ∀ x : B, WithBot.map Φ (s.rank x) = if x.1 ∈ satVerts M then ↑(r x.1) else ⊥)
    (hin : ∀ x y : B, WithBot.map Φ (s.inTab x y) = bottleneckVal G E_in (satVerts M) r x.1 y.1)
    (hout : ∀ x y : B, WithBot.map Φ (s.outTab x y) = bottleneckVal G E_out (satVerts M) r x.1 y.1)
    (k : Fin s.numLevels) : ∃ z ∈ satVerts M, r z = Φ k := by
  rcases s.valid.active k with ⟨u, hu⟩ | ⟨u, v, huv⟩ | ⟨u, v, huv⟩
  · have h := hr u
    change s.rank u = ↑k at hu
    rw [hu, WithBot.map_coe] at h
    split_ifs at h with huM
    · exact ⟨u.1, huM, (WithBot.coe_injective h).symm⟩
    · cases h
  · have h := hin u v
    change s.inTab u v = ↑k at huv
    rw [huv, WithBot.map_coe] at h
    exact mem_image.1 (bottleneckVal_val_mem h.symm)
  · have h := hout u v
    change s.outTab u v = ↑k at huv
    rw [huv, WithBot.map_coe] at h
    exact mem_image.1 (bottleneckVal_val_mem h.symm)

/-- Zero ghost levels: whenever `AgreesAt G M r td E_out d w ψ` holds, every level `j` of
`w : (ordSpace td d).Carrier` is achieved by `r x` for some `x ∈ satVerts M`. -/
lemma agreesAt_len_mem_range {G : SimpleGraph V} {M : Finset (Sym2 V)} {r : V → ℚ} :
    ∀ (td : NiceTD V) (E_out : Set (Sym2 V)) {s : BagState td.bag} (d : Deriv td s)
      (w : (ordSpace td d).Carrier) (ψ : Fin ((ordSpace td d).len w) → ℚ),
      AgreesAt G M r td E_out d w ψ →
      ∀ j : Fin ((ordSpace td d).len w), ∃ x ∈ satVerts M, r x = ψ j
  | .leaf, _, _, _, _, _, _, j => Fin.elim0 j
  | .introV v c, E_out, (_ : BagState (insert v c.bag)), ⟨_, _, _, dc⟩, ⟨wc, jog⟩,
      ψ, hag, j => by
      dsimp only [ordSpace] at ψ hag j
      rcases jog.1.surj j with ⟨jc, rfl⟩ | ⟨kp, rfl⟩
      · exact agreesAt_len_mem_range c E_out dc wc (ψ ∘ jog.1.ι₁) hag.2.2.2.2 jc
      · exact bagState_active_mem_range (fun x => (hag.2.2.1 x).2.2)
          (fun x y => (hag.2.2.2.1 x y).1) (fun x y => (hag.2.2.2.1 x y).2) kp
  | .forgetV v c, E_out, (_ : BagState (c.bag.erase v)), ⟨_, _, _, _, dc⟩, wc,
      ψ, hag, j => by
      dsimp only [ordSpace] at ψ hag j
      exact agreesAt_len_mem_range c E_out dc wc ψ hag.2.2.2.2 j
  | .introE u v c, E_out, (_ : BagState c.bag), ⟨_, _, jo, _, _, dc⟩, ⟨wc, jog⟩,
      ψ, hag, j => by
      dsimp only [ordSpace] at ψ hag j
      rcases jog.1.surj j with ⟨jc, rfl⟩ | ⟨j0, rfl⟩
      · exact agreesAt_len_mem_range c (insert s(u, v) E_out) dc wc (ψ ∘ jog.1.ι₁) hag.2.2.2.2 jc
      · rcases jo.surj j0 with ⟨kp, rfl⟩ | ⟨kc, rfl⟩
        · exact bagState_active_mem_range (fun x => (hag.2.2.1 x).2.2)
            (fun x y => (hag.2.2.2.1 x y).1) (fun x y => (hag.2.2.2.1 x y).2) kp
        · have h := agreesAt_len_mem_range c (insert s(u, v) E_out) dc wc (ψ ∘ jog.1.ι₁)
            hag.2.2.2.2 ((ordSpace c dc).rho wc kc)
          simpa only [Function.comp_apply, jog.2 kc] using h
  | .join a b, E_out, (_ : BagState a.bag), ⟨⟨hbag⟩, _, s_b, jo, _, da, db⟩,
      ⟨wa, wb, jo1, jo2⟩, ψ, hag, j => by
      dsimp only [ordSpace] at ψ hag j
      rcases jo2.1.surj j with ⟨j1, rfl⟩ | ⟨jb, rfl⟩
      · rcases jo1.1.surj j1 with ⟨ja, rfl⟩ | ⟨j0, rfl⟩
        · exact agreesAt_len_mem_range a (E_out ∪ ↑b.introEdges) da wa (ψ ∘ jo2.1.ι₁ ∘ jo1.1.ι₁)
            hag.2.2.2.2.1 ja
        · rcases jo.surj j0 with ⟨kp, rfl⟩ | ⟨ka, rfl⟩ | ⟨kb, rfl⟩
          · exact bagState_active_mem_range (fun x => (hag.2.2.1 x).2.2)
              (fun x y => (hag.2.2.2.1 x y).1) (fun x y => (hag.2.2.2.1 x y).2) kp
          · have h := agreesAt_len_mem_range a (E_out ∪ ↑b.introEdges) da wa
              (ψ ∘ jo2.1.ι₁ ∘ jo1.1.ι₁) hag.2.2.2.2.1 ((ordSpace a da).rho wa ka)
            simpa only [Function.comp_apply, jo1.2 ka] using h
          · let hLb : s_b.numLevels = (s_b.cast hbag.symm).numLevels :=
              (BagState.cast_numLevels hbag.symm s_b).symm
            have h := agreesAt_len_mem_range b (E_out ∪ ↑a.introEdges) db wb (ψ ∘ jo2.1.ι₂)
              hag.2.2.2.2.2 ((ordSpace b db).rho wb (kb.cast hLb.symm))
            have hpin := congrArg ψ (jo2.2 (kb.cast hLb.symm))
            dsimp only [Function.comp_apply] at hpin ⊢
            have hcast : (kb.cast hLb.symm).cast hLb = kb := by ext; rfl
            rw [hcast] at hpin
            simpa only [Function.comp_apply, ← hpin] using h
      · exact agreesAt_len_mem_range b (E_out ∪ ↑a.introEdges) db wb (ψ ∘ jo2.1.ι₂)
          hag.2.2.2.2.2 jb

private lemma sym2_exists_mem {α : Type*} (e : Sym2 α) : ∃ x, x ∈ e := by
  induction e using Sym2.ind with
  | _ a b => exact ⟨a, Sym2.mem_mk_left a b⟩

/-- Canonical bridge-peeling weak order extracted on `derivEdges td p.1` from a root
derivation-witness pair `p = ⟨d, w⟩` at `RootValid G t td`. -/
noncomputable def rootPeelingOrder {G : SimpleGraph V} {t : ℕ} {td : NiceTD V}
    (hroot : NiceTD.RootValid G t td)
    (p : Σ d : Deriv td (BagState.empty.cast hroot.2.1.symm), (ordSpace td d).Carrier) :
    WeakOrder (derivEdges td p.1) := by
  classical
  let d := p.1
  let w := p.2
  let M := derivEdges td d
  let L := (ordSpace td d).len w
  let r_root := extractRank td d w id
  have hr_sat : ∀ x : V, r_root x ≠ ⊥ ↔ x ∈ satVerts M :=
    fun x => extractRank_ne_bot_iff td d w id x
  have hM_match : IsMatching G M := (deriv_isMatching_and_matchedIn td d hroot.1).1
  have hpart : (↑td.introEdges : Set (Sym2 V)) ∪ ∅ = G.edgeSet := by
    rw [Set.union_empty]; exact hroot.2.2
  have hME : derivEdges td d = M ∩ td.introEdges := by
    ext e; simp only [M, mem_inter, iff_self_and]
    exact fun h => derivEdges_subset_introEdges td d h
  have hbag_emp : ∀ x : td.bag, False := fun x => notMem_empty x.1 (hroot.2.1 ▸ x.2)
  have ⟨hag, _⟩ := deriv_agrees_and_cert hr_sat td ∅ d w id strictMono_id hroot.1
    (NiceTD.ctxValid_root hroot) hpart hM_match hME (fun _ _ => rfl)
    (fun x => False.elim (hbag_emp x)) (fun x => False.elim (hbag_emp x))
  have hsurj_v : ∀ j : Fin L, ∃ x ∈ satVerts M, r_root x = ↑j := by
    intro j
    obtain ⟨x, hxM, hrx⟩ := agreesAt_len_mem_range td ∅ d w (toRatMap id) hag j
    cases hval : r_root x with
    | bot => exact False.elim ((hr_sat x).2 hxM hval)
    | coe ℓ =>
      simp only [toRat, hval, toRatMap, id_eq, Nat.cast_inj] at hrx
      exact ⟨x, hxM, by rw [hval]; congr 1; exact Fin.ext hrx⟩
  let edgeLev : M → Fin L := fun e =>
    let x := Classical.choose (sym2_exists_mem e.1)
    have hxM : x ∈ satVerts M :=
      mem_satVerts.2 ⟨e.1, e.2, Classical.choose_spec (sym2_exists_mem e.1)⟩
    WithBot.unbot (r_root x) ((hr_sat x).2 hxM)
  have hedgeLev_eq : ∀ (e : M) (u : V), u ∈ e.1 → r_root u = ↑(edgeLev e) := by
    intro e u hu
    let x := Classical.choose (sym2_exists_mem e.1)
    have hx : x ∈ e.1 := Classical.choose_spec (sym2_exists_mem e.1)
    have hux : r_root u = r_root x := by
      rcases e with ⟨e, he⟩
      induction e using Sym2.ind with
      | _ a b =>
        have hab := extractRank_edge_eq td d w id hroot.1 a b he
        rcases Sym2.mem_iff.1 hu with hua | hub <;> rcases Sym2.mem_iff.1 hx with hxa | hxb
        · rw [hua, hxa]
        · rw [hua, hxb]; exact hab
        · rw [hub, hxa]; exact hab.symm
        · rw [hub, hxb]
    rw [hux]
    exact (WithBot.coe_unbot (r_root x) _).symm
  have hsurj_e : Function.Surjective edgeLev := by
    intro j
    obtain ⟨x, hxM, hrx⟩ := hsurj_v j
    obtain ⟨e, heM, hxe⟩ := mem_satVerts.1 hxM
    refine ⟨⟨e, heM⟩, ?_⟩
    have h1 := hedgeLev_eq ⟨e, heM⟩ x hxe
    rw [hrx] at h1
    exact (WithBot.coe_injective h1).symm
  have hL_le : L ≤ M.card := by
    have := Fintype.card_le_of_surjective edgeLev hsurj_e
    simpa only [Fintype.card_fin, Fintype.card_coe] using this
  have hL_lt : L < Fintype.card M + 1 := by
    simp only [Fintype.card_coe]
    exact Nat.lt_succ_of_le hL_le
  exact { numLevels := ⟨L, hL_lt⟩
          level := edgeLev
          surj := hsurj_e }

private lemma rootPeelingOrder_numLevels {G : SimpleGraph V} {t : ℕ} {td : NiceTD V}
    (hroot : NiceTD.RootValid G t td)
    (p : Σ d : Deriv td (BagState.empty.cast hroot.2.1.symm), (ordSpace td d).Carrier) :
    (rootPeelingOrder hroot p).numLevels.val = (ordSpace td p.1).len p.2 := rfl

private lemma rootPeelingOrder_level_eq {G : SimpleGraph V} {t : ℕ} {td : NiceTD V}
    (hroot : NiceTD.RootValid G t td)
    (p : Σ d : Deriv td (BagState.empty.cast hroot.2.1.symm), (ordSpace td d).Carrier)
    (e : derivEdges td p.1) (u : V) (hu : u ∈ e.1) :
    extractRank td p.1 p.2 id u =
      ↑(((rootPeelingOrder hroot p).level e).cast (rootPeelingOrder_numLevels hroot p)) := by
  let x := Classical.choose (sym2_exists_mem e.1)
  have hx : x ∈ e.1 := Classical.choose_spec (sym2_exists_mem e.1)
  have hux : extractRank td p.1 p.2 id u = extractRank td p.1 p.2 id x := by
    rcases e with ⟨e, he⟩
    induction e using Sym2.ind with
    | _ a b =>
      have hab := extractRank_edge_eq td p.1 p.2 id hroot.1 a b he
      rcases Sym2.mem_iff.1 hu with hua | hub <;> rcases Sym2.mem_iff.1 hx with hxa | hxb
      · rw [hua, hxa]
      · rw [hua, hxb]; exact hab
      · rw [hub, hxa]; exact hab.symm
      · rw [hub, hxb]
  rw [hux]
  exact (WithBot.coe_unbot (extractRank td p.1 p.2 id x) _).symm

/-- Congruence of `AgreesAt` when two rank functions agree on `satVerts M`. -/
private lemma agreesAt_congr_rank {G : SimpleGraph V} {M : Finset (Sym2 V)} {r₁ r₂ : V → ℚ}
    (hcongr : ∀ x ∈ satVerts M, r₁ x = r₂ x) :
    ∀ (td : NiceTD V) (E_out : Set (Sym2 V)) {s : BagState td.bag} (d : Deriv td s)
      (w : (ordSpace td d).Carrier) (ψ : Fin ((ordSpace td d).len w) → ℚ),
      AgreesAt G M r₁ td E_out d w ψ →
      AgreesAt G M r₂ td E_out d w ψ
  | .leaf, _, _, _, _, _, h =>
      ⟨h.1, h.2.1, h.2.2.1, fun x => False.elim (notMem_empty x.1 x.2)⟩
  | .introV v c, E_out, (_ : BagState (insert v c.bag)), ⟨_, _, _, dc⟩, ⟨wc, jog⟩, ψ, h => by
      dsimp only [ordSpace] at ψ h ⊢
      refine ⟨h.1, h.2.1, fun x => ⟨(h.2.2.1 x).1, (h.2.2.1 x).2.1, ?_⟩, fun x y => ⟨?_, ?_⟩,
        agreesAt_congr_rank hcongr c E_out dc wc (ψ ∘ jog.1.ι₁) h.2.2.2.2⟩
      · rw [(h.2.2.1 x).2.2]; split_ifs with hxM
        · rw [hcongr x.1 hxM]
        · rfl
      · rw [(h.2.2.2.1 x y).1]; exact bottleneckVal_congr_on_sat hcongr _ _
      · rw [(h.2.2.2.1 x y).2]; exact bottleneckVal_congr_on_sat hcongr _ _
  | .forgetV v c, E_out, (_ : BagState (c.bag.erase v)), ⟨_, _, _, _, dc⟩, wc, ψ, h => by
      dsimp only [ordSpace] at ψ h ⊢
      refine ⟨h.1, h.2.1, fun x => ⟨(h.2.2.1 x).1, (h.2.2.1 x).2.1, ?_⟩, fun x y => ⟨?_, ?_⟩,
        agreesAt_congr_rank hcongr c E_out dc wc ψ h.2.2.2.2⟩
      · rw [(h.2.2.1 x).2.2]; split_ifs with hxM
        · rw [hcongr x.1 hxM]
        · rfl
      · rw [(h.2.2.2.1 x y).1]; exact bottleneckVal_congr_on_sat hcongr _ _
      · rw [(h.2.2.2.1 x y).2]; exact bottleneckVal_congr_on_sat hcongr _ _
  | .introE u v c, E_out, (_ : BagState c.bag), ⟨_, _, _, _, _, dc⟩, ⟨wc, jog⟩, ψ, h => by
      dsimp only [ordSpace] at ψ h ⊢
      refine ⟨h.1, h.2.1, fun x => ⟨(h.2.2.1 x).1, (h.2.2.1 x).2.1, ?_⟩, fun x y => ⟨?_, ?_⟩,
        agreesAt_congr_rank hcongr c (insert s(u, v) E_out) dc wc (ψ ∘ jog.1.ι₁) h.2.2.2.2⟩
      · rw [(h.2.2.1 x).2.2]; split_ifs with hxM
        · rw [hcongr x.1 hxM]
        · rfl
      · rw [(h.2.2.2.1 x y).1]; exact bottleneckVal_congr_on_sat hcongr _ _
      · rw [(h.2.2.2.1 x y).2]; exact bottleneckVal_congr_on_sat hcongr _ _
  | .join a b, E_out, (_ : BagState a.bag), ⟨_, _, _, _, _, da, db⟩, ⟨wa, wb, jo1, jo2⟩,
      ψ, h => by
      dsimp only [ordSpace] at ψ h ⊢
      refine ⟨h.1, h.2.1, fun x => ⟨(h.2.2.1 x).1, (h.2.2.1 x).2.1, ?_⟩, fun x y => ⟨?_, ?_⟩,
        agreesAt_congr_rank hcongr a (E_out ∪ ↑b.introEdges) da wa (ψ ∘ jo2.1.ι₁ ∘ jo1.1.ι₁)
          h.2.2.2.2.1,
        agreesAt_congr_rank hcongr b (E_out ∪ ↑a.introEdges) db wb (ψ ∘ jo2.1.ι₂) h.2.2.2.2.2⟩
      · rw [(h.2.2.1 x).2.2]; split_ifs with hxM
        · rw [hcongr x.1 hxM]
        · rfl
      · rw [(h.2.2.2.1 x y).1]; exact bottleneckVal_congr_on_sat hcongr _ _
      · rw [(h.2.2.2.1 x y).2]; exact bottleneckVal_congr_on_sat hcongr _ _

/-- Canonical root map sending a derivation-witness pair `(d, w)` at `RootValid G t td` to its
matching `M = derivEdges td d` and valid bridge-peeling weak order `ω : WeakOrder M`. -/
noncomputable def rootToPeeling {G : SimpleGraph V} {t : ℕ} {td : NiceTD V}
    (hroot : NiceTD.RootValid G t td)
    (p : Σ d : Deriv td (BagState.empty.cast hroot.2.1.symm), (ordSpace td d).Carrier) :
    Σ M : Finset (Sym2 V), WeakOrder M :=
  ⟨derivEdges td p.1, rootPeelingOrder hroot p⟩

/-- Key properties of `rootToPeeling hroot p`: valid peeling order, matching cardinality, exact
level count, and global `AgreesAt` along `peelRank`. -/
lemma rootToPeeling_spec {G : SimpleGraph V} {t : ℕ} {td : NiceTD V}
    (hroot : NiceTD.RootValid G t td)
    (p : Σ d : Deriv td (BagState.empty.cast hroot.2.1.symm), (ordSpace td d).Carrier) :
    let res := rootToPeeling hroot p
    res.1 = derivEdges td p.1 ∧
    res.1 ∈ allMatchings G ∧
    res.1.card = derivEdgeCount td p.1 ∧
    res.2.numLevels.val = (ordSpace td p.1).len p.2 ∧
    IsValidPeelingOrder G res.1 res.2 ∧
    AgreesAt G res.1 (peelRank res.1 res.2) td ∅ p.1 p.2 (fun j => (j.val : ℚ)) := by
  classical
  dsimp only [rootToPeeling]
  set d := p.1
  set w := p.2
  set M := derivEdges td d
  set r_root := extractRank td d w id
  have hr_sat : ∀ x : V, r_root x ≠ ⊥ ↔ x ∈ satVerts M :=
    fun x => extractRank_ne_bot_iff td d w id x
  have hM_match : IsMatching G M := (deriv_isMatching_and_matchedIn td d hroot.1).1
  have hpart : (↑td.introEdges : Set (Sym2 V)) ∪ ∅ = G.edgeSet := by
    rw [Set.union_empty]; exact hroot.2.2
  have hME : derivEdges td d = M ∩ td.introEdges := by
    ext e; simp only [M, mem_inter, iff_self_and]
    exact fun h => derivEdges_subset_introEdges td d h
  have hbag_emp : ∀ x : td.bag, False := fun x => notMem_empty x.1 (hroot.2.1 ▸ x.2)
  have ⟨hag, hcert_edges⟩ := deriv_agrees_and_cert hr_sat td ∅ d w id strictMono_id hroot.1
    (NiceTD.ctxValid_root hroot) hpart hM_match hME (fun _ _ => rfl)
    (fun x => False.elim (hbag_emp x)) (fun x => False.elim (hbag_emp x))
  set ω : WeakOrder M := rootPeelingOrder hroot p
  have hω_len : ω.numLevels.val = (ordSpace td d).len w := rootPeelingOrder_numLevels hroot p
  have hpeel_eq : ∀ x ∈ satVerts M, peelRank M ω x = toRat r_root x := by
    intro x hxM
    obtain ⟨e, heM, hxe⟩ := mem_satVerts.1 hxM
    rw [peelRank_eq_of_mem hM_match ω (e := ⟨e, heM⟩) hxe]
    change ((ω.level ⟨e, heM⟩).val : ℚ) = toRat (extractRank td p.1 p.2 id) x
    rw [toRat, rootPeelingOrder_level_eq hroot p ⟨e, heM⟩ x hxe]
    rfl
  have hvalid : IsValidPeelingOrder G M ω := by
    refine ⟨hM_match, fun u v huv => ?_, fun u v huv hr => ?_⟩
    · rw [peelRank_eq_of_mem hM_match ω (e := ⟨s(u, v), huv⟩) (by simp),
          peelRank_eq_of_mem hM_match ω (e := ⟨s(u, v), huv⟩) (by simp)]
    · have huM : u ∈ satVerts M := mem_satVerts.2 ⟨s(u, v), huv, by simp⟩
      have hreach : ReachAt G (G.edgeSet \ {s(u, v)}) (satVerts M) (toRat r_root)
          (toRat r_root u) u v := by
        have hstep_congr : ∀ {a b : V},
            ReachAt G (G.edgeSet \ {s(u, v)}) (satVerts M) (peelRank M ω) (peelRank M ω u) a b →
            ReachAt G (G.edgeSet \ {s(u, v)}) (satVerts M) (toRat r_root) (toRat r_root u) a b := by
          intro a b hr'
          induction hr' with
          | refl => exact .refl
          | @tail x y _ hxy ih =>
            exact ih.tail ⟨hxy.1, hxy.2.1, hxy.2.2.1, hxy.2.2.2.1,
              by rw [← hpeel_eq u huM, ← hpeel_eq x hxy.1]; exact hxy.2.2.2.2.1,
              by rw [← hpeel_eq u huM, ← hpeel_eq y hxy.2.1]; exact hxy.2.2.2.2.2⟩
        exact hstep_congr hr
      exact hcert_edges u v huv hreach
  refine ⟨rfl, mem_filter.2 ⟨mem_univ _, hM_match⟩, derivEdges_card_eq td d hroot.1, hω_len, hvalid,
    agreesAt_congr_rank (fun x hx => (hpeel_eq x hx).symm) td ∅ d w (toRatMap id) hag⟩

end ForwardExtraction

section BackwardProjectionAndBijection

variable {V : Type*} [Fintype V] [LinearOrder V]

/-- Canonical derivation projecting a certified matching `(M, r)` onto a valid subtree context. -/
noncomputable def projDeriv {G : SimpleGraph V} {t : ℕ} {M : Finset (Sym2 V)} {r : V → ℚ}
    (hcert : IsRankCert G M r) :
    (td : NiceTD V) → (E_out : Set (Sym2 V)) →
    NiceTD.SubtreeValid G t td → NiceTD.CtxValid G td E_out →
    (↑td.introEdges : Set (Sym2 V)) ∪ E_out = G.edgeSet →
    Deriv td (projState G M r td E_out)
  | .leaf, _, _, _, _ => PUnit.unit
  | .introV v c, E_out, hsub, hctx, hpart =>
      let hA := activeRats_mono_bag (G := G) (M := M) (r := r) (subset_insert v c.bag)
        (↑c.introEdges) E_out
      ⟨projState G M r c E_out, ⟨embSub hA, embSub_strictMono hA⟩,
        ⟨projState_introVStep hsub⟩,
        projDeriv hcert c E_out hsub.2.2 (NiceTD.ctxValid_introV hsub hctx) hpart⟩
  | .forgetV v c, E_out, hsub, hctx, hpart =>
      let hA := activeRats_mono_bag (G := G) (M := M) (r := r) (erase_subset v c.bag)
        (↑c.introEdges) E_out
      ⟨⟨hsub.1⟩, projState G M r c E_out, ⟨embSub hA, embSub_strictMono hA⟩,
        ⟨projState_forgetVStep hcert hsub hctx hpart⟩,
        projDeriv hcert c E_out hsub.2 (NiceTD.ctxValid_forgetV hctx) hpart⟩
  | .introE u v c, E_out, hsub, hctx, hpart =>
      have hpart_c : (↑c.introEdges : Set (Sym2 V)) ∪ insert s(u, v) E_out = G.edgeSet := by
        rw [← hpart]; ext e; simp [NiceTD.introEdges]; tauto
      ⟨⟨⟨hsub.2.1, hsub.2.2.1⟩⟩, projState G M r c (insert s(u, v) E_out),
        jointOrder2OfFinsets
          (activeRats G M r c.bag (↑(insert s(u, v) c.introEdges)) E_out)
          (activeRats G M r c.bag (↑c.introEdges) (insert s(u, v) E_out)),
        decide (s(u, v) ∈ M),
        ⟨projState_introEStep hcert hsub hctx hpart⟩,
        projDeriv hcert c (insert s(u, v) E_out) hsub.2.2.2.2
          (NiceTD.ctxValid_introE hsub hctx) hpart_c⟩
  | .join a b, E_out, hsub, hctx, hpart =>
      have hpart_a : (↑a.introEdges : Set (Sym2 V)) ∪ (E_out ∪ ↑b.introEdges) = G.edgeSet := by
        rw [← hpart]; ext e; simp [NiceTD.introEdges]; tauto
      have hpart_b : (↑b.introEdges : Set (Sym2 V)) ∪ (E_out ∪ ↑a.introEdges) = G.edgeSet := by
        rw [← hpart]; ext e; simp [NiceTD.introEdges]; tauto
      ⟨⟨hsub.1⟩,
        projState G M r a (E_out ∪ ↑b.introEdges),
        projState G M r b (E_out ∪ ↑a.introEdges),
        projJoinOrder3 G M r a b E_out hsub.1,
        ⟨projState_joinStep hcert hsub hctx⟩,
        projDeriv hcert a (E_out ∪ ↑b.introEdges) hsub.2.2.2.1
          (NiceTD.ctxValid_join_left hsub hctx) hpart_a,
        projDeriv hcert b (E_out ∪ ↑a.introEdges) hsub.2.2.2.2
          (NiceTD.ctxValid_join_right hsub hctx) hpart_b⟩

lemma derivEdges_projDeriv {G : SimpleGraph V} {t : ℕ} {M : Finset (Sym2 V)} {r : V → ℚ}
    (hcert : IsRankCert G M r) :
    ∀ (td : NiceTD V) (E_out : Set (Sym2 V))
      (hsub : NiceTD.SubtreeValid G t td) (hctx : NiceTD.CtxValid G td E_out)
      (hpart : (↑td.introEdges : Set (Sym2 V)) ∪ E_out = G.edgeSet),
      derivEdges td (projDeriv hcert td E_out hsub hctx hpart) = M ∩ td.introEdges
  | .leaf, _, _, _, _ => by simp [derivEdges, NiceTD.introEdges]
  | .introV _ c, E_out, hsub, hctx, hpart =>
      derivEdges_projDeriv hcert c E_out hsub.2.2 (NiceTD.ctxValid_introV hsub hctx) hpart
  | .forgetV _ c, E_out, hsub, hctx, hpart =>
      derivEdges_projDeriv hcert c E_out hsub.2 (NiceTD.ctxValid_forgetV hctx) hpart
  | .introE u v c, E_out, hsub, hctx, hpart => by
      have hpart_c : (↑c.introEdges : Set (Sym2 V)) ∪ insert s(u, v) E_out = G.edgeSet := by
        rw [← hpart]; ext e; simp [NiceTD.introEdges]; tauto
      have hih := derivEdges_projDeriv hcert c (insert s(u, v) E_out) hsub.2.2.2.2
        (NiceTD.ctxValid_introE hsub hctx) hpart_c
      dsimp only [projDeriv, derivEdges]
      rw [hih]
      ext e
      by_cases huv : s(u, v) ∈ M
      · simp only [decide_eq_true huv, ↓reduceIte, NiceTD.introEdges, mem_insert, mem_inter]
        constructor
        · rintro (rfl | ⟨heM, hec⟩)
          · exact ⟨huv, Or.inl rfl⟩
          · exact ⟨heM, Or.inr hec⟩
        · rintro ⟨heM, rfl | hec⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨heM, hec⟩
      · simp only [decide_eq_false huv, Bool.false_eq_true, ↓reduceIte, NiceTD.introEdges,
          mem_inter, mem_insert]
        constructor
        · rintro ⟨heM, hec⟩; exact ⟨heM, Or.inr hec⟩
        · rintro ⟨heM, rfl | hec⟩
          · exact False.elim (huv heM)
          · exact ⟨heM, hec⟩
  | .join a b, E_out, hsub, hctx, hpart => by
      have hpart_a : (↑a.introEdges : Set (Sym2 V)) ∪ (E_out ∪ ↑b.introEdges) = G.edgeSet := by
        rw [← hpart]; ext e; simp [NiceTD.introEdges]; tauto
      have hpart_b : (↑b.introEdges : Set (Sym2 V)) ∪ (E_out ∪ ↑a.introEdges) = G.edgeSet := by
        rw [← hpart]; ext e; simp [NiceTD.introEdges]; tauto
      dsimp only [projDeriv, derivEdges]
      rw [derivEdges_projDeriv hcert a _ hsub.2.2.2.1
            (NiceTD.ctxValid_join_left hsub hctx) hpart_a,
          derivEdges_projDeriv hcert b _ hsub.2.2.2.2
            (NiceTD.ctxValid_join_right hsub hctx) hpart_b]
      ext e; simp [NiceTD.introEdges]; tauto

/-- Cumulative active rational level set accumulated bottom-up across subtree `td`. -/
noncomputable def subActiveRats (G : SimpleGraph V) (M : Finset (Sym2 V)) (r : V → ℚ) :
    NiceTD V → Set (Sym2 V) → Finset ℚ
  | .leaf, _ => ∅
  | .introV v c, E_out =>
      subActiveRats G M r c E_out ∪
        activeRats G M r (insert v c.bag) (↑c.introEdges) E_out
  | .forgetV _ c, E_out => subActiveRats G M r c E_out
  | .introE u v c, E_out =>
      subActiveRats G M r c (insert s(u, v) E_out) ∪
        (activeRats G M r c.bag (↑(insert s(u, v) c.introEdges)) E_out ∪
          activeRats G M r c.bag (↑c.introEdges) (insert s(u, v) E_out))
  | .join a b, E_out =>
      (subActiveRats G M r a (E_out ∪ ↑b.introEdges) ∪
        (activeRats G M r a.bag (↑(a.introEdges ∪ b.introEdges)) E_out ∪
          activeRats G M r a.bag (↑a.introEdges) (E_out ∪ ↑b.introEdges) ∪
          activeRats G M r b.bag (↑b.introEdges) (E_out ∪ ↑a.introEdges))) ∪
      subActiveRats G M r b (E_out ∪ ↑a.introEdges)

/-- Bundled canonical global-order witness over `projDeriv`, together with its exact rational
realization into `subActiveRats` and `AgreesAt`. -/
private structure ProjWitnessBundle {G : SimpleGraph V} {t : ℕ} {M : Finset (Sym2 V)} {r : V → ℚ}
    (hcert : IsRankCert G M r) (td : NiceTD V) (E_out : Set (Sym2 V))
    (hsub : NiceTD.SubtreeValid G t td) (hctx : NiceTD.CtxValid G td E_out)
    (hpart : (↑td.introEdges : Set (Sym2 V)) ∪ E_out = G.edgeSet) where
  w : (ordSpace td (projDeriv hcert td E_out hsub hctx hpart)).Carrier
  hL : (ordSpace td (projDeriv hcert td E_out hsub hctx hpart)).len w =
    (subActiveRats G M r td E_out).card
  hphi : ∀ i : Fin (projState G M r td E_out).numLevels,
    ((subActiveRats G M r td E_out).orderIsoOfFin rfl
      (((ordSpace td (projDeriv hcert td E_out hsub hctx hpart)).rho w i).cast hL)).1 =
    projPhi G M r td E_out i
  hag : AgreesAt G M r td E_out (projDeriv hcert td E_out hsub hctx hpart) w
    (fun j => ((subActiveRats G M r td E_out).orderIsoOfFin rfl (j.cast hL)).1)

/-- Constructive backward witness for `introV`, factored out for fast elaboration. -/
private noncomputable def projWitness_introV {G : SimpleGraph V} {t : ℕ} {M : Finset (Sym2 V)}
    {r : V → ℚ} (hcert : IsRankCert G M r) (v : V) (c : NiceTD V) (E_out : Set (Sym2 V))
    (hsub : NiceTD.SubtreeValid G t (NiceTD.introV v c))
    (hctx : NiceTD.CtxValid G (NiceTD.introV v c) E_out)
    (hpart : (↑(NiceTD.introV v c).introEdges : Set (Sym2 V)) ∪ E_out = G.edgeSet)
    (bc : ProjWitnessBundle hcert c E_out hsub.2.2 (NiceTD.ctxValid_introV hsub hctx) hpart) :
    ProjWitnessBundle hcert (NiceTD.introV v c) E_out hsub hctx hpart := by
  let S_c := subActiveRats G M r c E_out
  let A_p := activeRats G M r (insert v c.bag) (↑c.introEdges) E_out
  let S_p := S_c ∪ A_p
  let jo0 := jointOrder2OfFinsets S_c A_p
  let jog : JointOrder2 ((ordSpace c _).len bc.w)
      (projState G M r (NiceTD.introV v c) E_out).numLevels :=
    jointOrder2Cast bc.hL rfl jo0
  let hA_sub := activeRats_mono_bag (G := G) (M := M) (r := r) (subset_insert v c.bag)
    (↑c.introEdges) E_out
  have hpin : IsPinned ((ordSpace c _).rho bc.w) (embSub hA_sub) jog := by
    intro i
    apply (S_p.orderIsoOfFin rfl).injective
    apply Subtype.ext
    have h1 := orderIso_embSub (A := S_c) (B := S_c ∪ A_p) subset_union_left
      (((ordSpace c _).rho bc.w i).cast bc.hL)
    have h2 := orderIso_embSub (A := A_p) (B := S_c ∪ A_p) subset_union_right (embSub hA_sub i)
    have h3 := orderIso_embSub hA_sub i
    exact h1.trans ((bc.hphi i).trans (h3.symm.trans h2.symm))
  let w_p : (ordSpace (NiceTD.introV v c) (projDeriv hcert _ E_out hsub hctx hpart)).Carrier :=
    ⟨bc.w, ⟨jog, hpin⟩⟩
  have hL_p : (ordSpace (NiceTD.introV v c) (projDeriv hcert _ E_out hsub hctx hpart)).len w_p =
      S_p.card := rfl
  have hphi_p : ∀ i, (S_p.orderIsoOfFin rfl
      (((ordSpace (NiceTD.introV v c) (projDeriv hcert _ E_out hsub hctx hpart)).rho w_p i).cast
        hL_p)).1 = projPhi G M r (NiceTD.introV v c) E_out i := by
    intro i
    exact orderIso_embSub (A := A_p) (B := S_c ∪ A_p) subset_union_right i
  have hpsi_c : (fun j => (S_p.orderIsoOfFin rfl (j.cast hL_p)).1) ∘ jog.ι₁ =
      (fun j => (S_c.orderIsoOfFin rfl (j.cast bc.hL)).1) := by
    funext j
    exact orderIso_embSub (A := S_c) (B := S_c ∪ A_p) subset_union_left (j.cast bc.hL)
  refine ⟨w_p, hL_p, hphi_p, ?_⟩
  refine ⟨fun _ _ h => (S_p.orderIsoOfFin rfl).strictMono h,
    derivEdges_projDeriv hcert (.introV v c) E_out hsub hctx hpart,
    fun x => ⟨rfl, rfl, ?_⟩, fun x y => ⟨?_, ?_⟩, ?_⟩
  · change WithBot.map (fun i => (S_p.orderIsoOfFin rfl ((jog.ι₂ i).cast hL_p)).1)
      ((projState G M r (.introV v c) E_out).rank x) = _
    rw [show (fun i => (S_p.orderIsoOfFin rfl ((jog.ι₂ i).cast hL_p)).1) =
        projPhi G M r (.introV v c) E_out from funext hphi_p]
    exact projState_map_rank G M r (.introV v c) E_out x
  · change WithBot.map (fun i => (S_p.orderIsoOfFin rfl ((jog.ι₂ i).cast hL_p)).1)
      ((projState G M r (.introV v c) E_out).inTab x y) = _
    rw [show (fun i => (S_p.orderIsoOfFin rfl ((jog.ι₂ i).cast hL_p)).1) =
        projPhi G M r (.introV v c) E_out from funext hphi_p]
    exact projState_map_inTab G M r (.introV v c) E_out x y
  · change WithBot.map (fun i => (S_p.orderIsoOfFin rfl ((jog.ι₂ i).cast hL_p)).1)
      ((projState G M r (.introV v c) E_out).outTab x y) = _
    rw [show (fun i => (S_p.orderIsoOfFin rfl ((jog.ι₂ i).cast hL_p)).1) =
        projPhi G M r (.introV v c) E_out from funext hphi_p]
    exact projState_map_outTab G M r (.introV v c) E_out x y
  · have h := bc.hag
    rw [← hpsi_c] at h
    exact h

/-- Constructive backward witness for `introE`, factored out for fast elaboration. -/
private noncomputable def projWitness_introE {G : SimpleGraph V} {t : ℕ} {M : Finset (Sym2 V)}
    {r : V → ℚ} (hcert : IsRankCert G M r) (u v : V) (c : NiceTD V) (E_out : Set (Sym2 V))
    (hsub : NiceTD.SubtreeValid G t (NiceTD.introE u v c))
    (hctx : NiceTD.CtxValid G (NiceTD.introE u v c) E_out)
    (hpart : (↑(NiceTD.introE u v c).introEdges : Set (Sym2 V)) ∪ E_out = G.edgeSet)
    (hpart_c : (↑c.introEdges : Set (Sym2 V)) ∪ insert s(u, v) E_out = G.edgeSet)
    (bc : ProjWitnessBundle hcert c (insert s(u, v) E_out) hsub.2.2.2.2
      (NiceTD.ctxValid_introE hsub hctx) hpart_c) :
    ProjWitnessBundle hcert (NiceTD.introE u v c) E_out hsub hctx hpart := by
  let S_c := subActiveRats G M r c (insert s(u, v) E_out)
  let A_p := activeRats G M r c.bag (↑(insert s(u, v) c.introEdges)) E_out
  let A_c := activeRats G M r c.bag (↑c.introEdges) (insert s(u, v) E_out)
  let S_p := S_c ∪ (A_p ∪ A_c)
  let jo := jointOrder2OfFinsets A_p A_c
  let jog : JointOrder2 ((ordSpace c _).len bc.w) jo.L.val :=
    jointOrder2Cast bc.hL rfl (jointOrder2OfFinsets S_c (A_p ∪ A_c))
  have hpin : IsPinned ((ordSpace c _).rho bc.w) jo.ι₂ jog := by
    intro i
    apply (S_p.orderIsoOfFin rfl).injective
    apply Subtype.ext
    have h1 := orderIso_embSub (A := S_c) (B := S_c ∪ (A_p ∪ A_c)) subset_union_left
      (((ordSpace c _).rho bc.w i).cast bc.hL)
    have h2 := orderIso_embSub (A := A_p ∪ A_c) (B := S_c ∪ (A_p ∪ A_c)) subset_union_right
      (embSub subset_union_right i)
    have h3 := orderIso_embSub (A := A_c) (B := A_p ∪ A_c) subset_union_right i
    exact h1.trans ((bc.hphi i).trans (h3.symm.trans h2.symm))
  let w_p : (ordSpace (NiceTD.introE u v c) (projDeriv hcert _ E_out hsub hctx hpart)).Carrier :=
    ⟨bc.w, ⟨jog, hpin⟩⟩
  have hL_p : (ordSpace (NiceTD.introE u v c) (projDeriv hcert _ E_out hsub hctx hpart)).len w_p =
      S_p.card := rfl
  have hphi_p : ∀ i, (S_p.orderIsoOfFin rfl
      (((ordSpace (NiceTD.introE u v c) (projDeriv hcert _ E_out hsub hctx hpart)).rho w_p i).cast
        hL_p)).1 = projPhi G M r (NiceTD.introE u v c) E_out i := by
    intro i
    have h1 := orderIso_embSub (A := A_p ∪ A_c) (B := S_c ∪ (A_p ∪ A_c)) subset_union_right
      (embSub subset_union_left i)
    have h2 := orderIso_embSub (A := A_p) (B := A_p ∪ A_c) subset_union_left i
    exact h1.trans h2
  have hpsi_c : (fun j => (S_p.orderIsoOfFin rfl (j.cast hL_p)).1) ∘ jog.ι₁ =
      (fun j => (S_c.orderIsoOfFin rfl (j.cast bc.hL)).1) := by
    funext j
    exact orderIso_embSub (A := S_c) (B := S_c ∪ (A_p ∪ A_c)) subset_union_left (j.cast bc.hL)
  refine ⟨w_p, hL_p, hphi_p, ?_⟩
  refine ⟨fun _ _ h => (S_p.orderIsoOfFin rfl).strictMono h,
    derivEdges_projDeriv hcert (.introE u v c) E_out hsub hctx hpart,
    fun x => ⟨rfl, rfl, ?_⟩, fun x y => ⟨?_, ?_⟩, ?_⟩
  · change WithBot.map (fun i => (S_p.orderIsoOfFin rfl ((jog.ι₂ (jo.ι₁ i)).cast hL_p)).1)
      ((projState G M r (.introE u v c) E_out).rank x) = _
    rw [show (fun i => (S_p.orderIsoOfFin rfl ((jog.ι₂ (jo.ι₁ i)).cast hL_p)).1) =
        projPhi G M r (.introE u v c) E_out from funext hphi_p]
    exact projState_map_rank G M r (.introE u v c) E_out x
  · change WithBot.map (fun i => (S_p.orderIsoOfFin rfl ((jog.ι₂ (jo.ι₁ i)).cast hL_p)).1)
      ((projState G M r (.introE u v c) E_out).inTab x y) = _
    rw [show (fun i => (S_p.orderIsoOfFin rfl ((jog.ι₂ (jo.ι₁ i)).cast hL_p)).1) =
        projPhi G M r (.introE u v c) E_out from funext hphi_p]
    exact projState_map_inTab G M r (.introE u v c) E_out x y
  · change WithBot.map (fun i => (S_p.orderIsoOfFin rfl ((jog.ι₂ (jo.ι₁ i)).cast hL_p)).1)
      ((projState G M r (.introE u v c) E_out).outTab x y) = _
    rw [show (fun i => (S_p.orderIsoOfFin rfl ((jog.ι₂ (jo.ι₁ i)).cast hL_p)).1) =
        projPhi G M r (.introE u v c) E_out from funext hphi_p]
    exact projState_map_outTab G M r (.introE u v c) E_out x y
  · have h := bc.hag
    rw [← hpsi_c] at h
    exact h

/-- Constructive backward witness for `join`, factored out for fast elaboration. -/
private noncomputable def projWitness_join {G : SimpleGraph V} {t : ℕ} {M : Finset (Sym2 V)}
    {r : V → ℚ} (hcert : IsRankCert G M r) (a b : NiceTD V) (E_out : Set (Sym2 V))
    (hsub : NiceTD.SubtreeValid G t (NiceTD.join a b))
    (hctx : NiceTD.CtxValid G (NiceTD.join a b) E_out)
    (hpart : (↑(NiceTD.join a b).introEdges : Set (Sym2 V)) ∪ E_out = G.edgeSet)
    (hpart_a : (↑a.introEdges : Set (Sym2 V)) ∪ (E_out ∪ ↑b.introEdges) = G.edgeSet)
    (hpart_b : (↑b.introEdges : Set (Sym2 V)) ∪ (E_out ∪ ↑a.introEdges) = G.edgeSet)
    (ba : ProjWitnessBundle hcert a (E_out ∪ ↑b.introEdges) hsub.2.2.2.1
      (NiceTD.ctxValid_join_left hsub hctx) hpart_a)
    (bb : ProjWitnessBundle hcert b (E_out ∪ ↑a.introEdges) hsub.2.2.2.2
      (NiceTD.ctxValid_join_right hsub hctx) hpart_b) :
    ProjWitnessBundle hcert (NiceTD.join a b) E_out hsub hctx hpart := by
  let S_a := subActiveRats G M r a (E_out ∪ ↑b.introEdges)
  let S_b := subActiveRats G M r b (E_out ∪ ↑a.introEdges)
  let A_p := activeRats G M r a.bag (↑(a.introEdges ∪ b.introEdges)) E_out
  let A_a := activeRats G M r a.bag (↑a.introEdges) (E_out ∪ ↑b.introEdges)
  let A_b := activeRats G M r b.bag (↑b.introEdges) (E_out ∪ ↑a.introEdges)
  let A_J := A_p ∪ A_a ∪ A_b
  let S_1 := S_a ∪ A_J
  let S_p := S_1 ∪ S_b
  let jo := projJoinOrder3 G M r a b E_out hsub.1
  let jo1 : JointOrder2 ((ordSpace a _).len ba.w) jo.L.val :=
    jointOrder2Cast ba.hL rfl (jointOrder2OfFinsets S_a A_J)
  let jo2 : JointOrder2 jo1.L.val ((ordSpace b _).len bb.w) :=
    jointOrder2Cast rfl bb.hL (jointOrder2OfFinsets S_1 S_b)
  have hpin1 : IsPinned ((ordSpace a _).rho ba.w) jo.ι₂ jo1 := by
    intro i
    apply (S_1.orderIsoOfFin rfl).injective
    apply Subtype.ext
    have h1 := orderIso_embSub (A := S_a) (B := S_a ∪ A_J) subset_union_left
      (((ordSpace a _).rho ba.w i).cast ba.hL)
    have h2 := orderIso_embSub (A := A_J) (B := S_a ∪ A_J) subset_union_right
      (embSub (subset_union_right.trans subset_union_left) i)
    have h3 := orderIso_embSub (A := A_a) (B := A_J)
      (subset_union_right.trans subset_union_left) i
    exact h1.trans ((ba.hphi i).trans (h3.symm.trans h2.symm))
  let s_b := projState G M r b (E_out ∪ ↑a.introEdges)
  let hLb : s_b.numLevels = (s_b.cast hsub.1.symm).numLevels :=
    (BagState.cast_numLevels hsub.1.symm s_b).symm
  have hpin2 : IsPinned (jo1.ι₂ ∘ jo.ι₃ ∘ Fin.cast hLb) ((ordSpace b _).rho bb.w) jo2 := by
    intro i
    apply (S_p.orderIsoOfFin rfl).injective
    apply Subtype.ext
    have hcast_id : (i.cast hLb).cast (BagState.cast_numLevels hsub.1.symm s_b) = i := by
      ext; rfl
    have h1 := orderIso_embSub (A := S_1) (B := S_1 ∪ S_b) subset_union_left
      (embSub subset_union_right (embSub subset_union_right
        ((i.cast hLb).cast (BagState.cast_numLevels hsub.1.symm s_b))))
    have h2 := orderIso_embSub (A := A_J) (B := S_a ∪ A_J) subset_union_right
      (embSub subset_union_right ((i.cast hLb).cast (BagState.cast_numLevels hsub.1.symm s_b)))
    have h3 := orderIso_embSub (A := A_b) (B := A_J) subset_union_right
      ((i.cast hLb).cast (BagState.cast_numLevels hsub.1.symm s_b))
    have h4 := orderIso_embSub (A := S_b) (B := S_1 ∪ S_b) subset_union_right
      (((ordSpace b _).rho bb.w i).cast bb.hL)
    have h5 : (A_b.orderIsoOfFin rfl
        ((i.cast hLb).cast (BagState.cast_numLevels hsub.1.symm s_b))).1 =
        projPhi G M r b (E_out ∪ ↑a.introEdges) i :=
      congrArg (fun k => (A_b.orderIsoOfFin rfl k).1) hcast_id
    exact h1.trans (h2.trans (h3.trans (h5.trans ((bb.hphi i).symm.trans h4.symm))))
  let w_p : (ordSpace (NiceTD.join a b) (projDeriv hcert _ E_out hsub hctx hpart)).Carrier :=
    ⟨ba.w, bb.w, ⟨jo1, hpin1⟩, ⟨jo2, hpin2⟩⟩
  have hL_p : (ordSpace (NiceTD.join a b) (projDeriv hcert _ E_out hsub hctx hpart)).len w_p =
      S_p.card := rfl
  have hphi_p : ∀ i, (S_p.orderIsoOfFin rfl
      (((ordSpace (NiceTD.join a b) (projDeriv hcert _ E_out hsub hctx hpart)).rho w_p i).cast
        hL_p)).1 = projPhi G M r (NiceTD.join a b) E_out i := by
    intro i
    have h1 := orderIso_embSub (A := S_1) (B := S_1 ∪ S_b) subset_union_left
      (embSub subset_union_right (embSub (subset_union_left.trans subset_union_left) i))
    have h2 := orderIso_embSub (A := A_J) (B := S_a ∪ A_J) subset_union_right
      (embSub (subset_union_left.trans subset_union_left) i)
    have h3 := orderIso_embSub (A := A_p) (B := A_J)
      (subset_union_left.trans subset_union_left) i
    exact h1.trans (h2.trans h3)
  have hpsi_a : (fun j => (S_p.orderIsoOfFin rfl (j.cast hL_p)).1) ∘ jo2.ι₁ ∘ jo1.ι₁ =
      (fun j => (S_a.orderIsoOfFin rfl (j.cast ba.hL)).1) := by
    funext j
    have h1 := orderIso_embSub (A := S_1) (B := S_1 ∪ S_b) subset_union_left
      (embSub subset_union_left (j.cast ba.hL))
    have h2 := orderIso_embSub (A := S_a) (B := S_a ∪ A_J) subset_union_left (j.cast ba.hL)
    exact h1.trans h2
  have hpsi_b : (fun j => (S_p.orderIsoOfFin rfl (j.cast hL_p)).1) ∘ jo2.ι₂ =
      (fun j => (S_b.orderIsoOfFin rfl (j.cast bb.hL)).1) := by
    funext j
    exact orderIso_embSub (A := S_b) (B := S_1 ∪ S_b) subset_union_right (j.cast bb.hL)
  refine ⟨w_p, hL_p, hphi_p, ?_⟩
  refine ⟨fun _ _ h => (S_p.orderIsoOfFin rfl).strictMono h,
    derivEdges_projDeriv hcert (.join a b) E_out hsub hctx hpart,
    fun x => ⟨rfl, rfl, ?_⟩, fun x y => ⟨?_, ?_⟩, ?_, ?_⟩
  · change WithBot.map (fun i => (S_p.orderIsoOfFin rfl ((jo2.ι₁ (jo1.ι₂ (jo.ι₁ i))).cast hL_p)).1)
      ((projState G M r (.join a b) E_out).rank x) = _
    rw [show (fun i => (S_p.orderIsoOfFin rfl ((jo2.ι₁ (jo1.ι₂ (jo.ι₁ i))).cast hL_p)).1) =
        projPhi G M r (.join a b) E_out from funext hphi_p]
    exact projState_map_rank G M r (.join a b) E_out x
  · change WithBot.map (fun i => (S_p.orderIsoOfFin rfl ((jo2.ι₁ (jo1.ι₂ (jo.ι₁ i))).cast hL_p)).1)
      ((projState G M r (.join a b) E_out).inTab x y) = _
    rw [show (fun i => (S_p.orderIsoOfFin rfl ((jo2.ι₁ (jo1.ι₂ (jo.ι₁ i))).cast hL_p)).1) =
        projPhi G M r (.join a b) E_out from funext hphi_p]
    exact projState_map_inTab G M r (.join a b) E_out x y
  · change WithBot.map (fun i => (S_p.orderIsoOfFin rfl ((jo2.ι₁ (jo1.ι₂ (jo.ι₁ i))).cast hL_p)).1)
      ((projState G M r (.join a b) E_out).outTab x y) = _
    rw [show (fun i => (S_p.orderIsoOfFin rfl ((jo2.ι₁ (jo1.ι₂ (jo.ι₁ i))).cast hL_p)).1) =
        projPhi G M r (.join a b) E_out from funext hphi_p]
    exact projState_map_outTab G M r (.join a b) E_out x y
  · have h := ba.hag
    rw [← hpsi_a] at h
    exact h
  · have h := bb.hag
    rw [← hpsi_b] at h
    exact h

/-- Full inductive backward projection constructing `(projDeriv, w)` satisfying `AgreesAt`. -/
private noncomputable def projWitness {G : SimpleGraph V} {t : ℕ} {M : Finset (Sym2 V)} {r : V → ℚ}
    (hcert : IsRankCert G M r) :
    (td : NiceTD V) → (E_out : Set (Sym2 V)) →
    (hsub : NiceTD.SubtreeValid G t td) → (hctx : NiceTD.CtxValid G td E_out) →
    (hpart : (↑td.introEdges : Set (Sym2 V)) ∪ E_out = G.edgeSet) →
    ProjWitnessBundle hcert td E_out hsub hctx hpart
  | .leaf, E_out, hsub, hctx, hpart =>
      ⟨(), rfl, fun i => Fin.elim0 i,
        ⟨fun i => Fin.elim0 i, by simp [NiceTD.introEdges],
          fun x => False.elim (notMem_empty x.1 x.2),
          fun x => False.elim (notMem_empty x.1 x.2)⟩⟩
  | .introV v c, E_out, hsub, hctx, hpart =>
      projWitness_introV hcert v c E_out hsub hctx hpart
        (projWitness hcert c E_out hsub.2.2 (NiceTD.ctxValid_introV hsub hctx) hpart)
  | .forgetV v c, E_out, hsub, hctx, hpart => by
      let bc := projWitness hcert c E_out hsub.2 (NiceTD.ctxValid_forgetV hctx) hpart
      let S_c := subActiveRats G M r c E_out
      let hA := activeRats_mono_bag (G := G) (M := M) (r := r) (erase_subset v c.bag)
        (↑c.introEdges) E_out
      have hphi_p : ∀ i, (S_c.orderIsoOfFin rfl
          (((ordSpace (.forgetV v c) (projDeriv hcert _ E_out hsub hctx hpart)).rho bc.w i).cast
            bc.hL)).1 = projPhi G M r (.forgetV v c) E_out i := by
        intro i
        change (S_c.orderIsoOfFin rfl (((ordSpace c _).rho bc.w (embSub hA i)).cast bc.hL)).1 = _
        rw [bc.hphi (embSub hA i)]
        exact orderIso_embSub hA i
      refine ⟨bc.w, bc.hL, hphi_p, ?_⟩
      refine ⟨fun _ _ h => (S_c.orderIsoOfFin rfl).strictMono h,
        derivEdges_projDeriv hcert (.forgetV v c) E_out hsub hctx hpart,
        fun x => ⟨rfl, rfl, ?_⟩, fun x y => ⟨?_, ?_⟩, bc.hag⟩
      · change WithBot.map (fun i => (S_c.orderIsoOfFin rfl
            (((ordSpace c _).rho bc.w (embSub hA i)).cast bc.hL)).1)
          ((projState G M r (.forgetV v c) E_out).rank x) = _
        rw [show (fun i => (S_c.orderIsoOfFin rfl
            (((ordSpace c _).rho bc.w (embSub hA i)).cast bc.hL)).1) =
            projPhi G M r (.forgetV v c) E_out from funext hphi_p]
        exact projState_map_rank G M r (.forgetV v c) E_out x
      · change WithBot.map (fun i => (S_c.orderIsoOfFin rfl
            (((ordSpace c _).rho bc.w (embSub hA i)).cast bc.hL)).1)
          ((projState G M r (.forgetV v c) E_out).inTab x y) = _
        rw [show (fun i => (S_c.orderIsoOfFin rfl
            (((ordSpace c _).rho bc.w (embSub hA i)).cast bc.hL)).1) =
            projPhi G M r (.forgetV v c) E_out from funext hphi_p]
        exact projState_map_inTab G M r (.forgetV v c) E_out x y
      · change WithBot.map (fun i => (S_c.orderIsoOfFin rfl
            (((ordSpace c _).rho bc.w (embSub hA i)).cast bc.hL)).1)
          ((projState G M r (.forgetV v c) E_out).outTab x y) = _
        rw [show (fun i => (S_c.orderIsoOfFin rfl
            (((ordSpace c _).rho bc.w (embSub hA i)).cast bc.hL)).1) =
            projPhi G M r (.forgetV v c) E_out from funext hphi_p]
        exact projState_map_outTab G M r (.forgetV v c) E_out x y
  | .introE u v c, E_out, hsub, hctx, hpart =>
      have hpart_c : (↑c.introEdges : Set (Sym2 V)) ∪ insert s(u, v) E_out = G.edgeSet := by
        rw [← hpart]; ext e; simp [NiceTD.introEdges]; tauto
      projWitness_introE hcert u v c E_out hsub hctx hpart hpart_c
        (projWitness hcert c (insert s(u, v) E_out) hsub.2.2.2.2
          (NiceTD.ctxValid_introE hsub hctx) hpart_c)
  | .join a b, E_out, hsub, hctx, hpart =>
      have hpart_a : (↑a.introEdges : Set (Sym2 V)) ∪ (E_out ∪ ↑b.introEdges) = G.edgeSet := by
        rw [← hpart]; ext e; simp [NiceTD.introEdges]; tauto
      have hpart_b : (↑b.introEdges : Set (Sym2 V)) ∪ (E_out ∪ ↑a.introEdges) = G.edgeSet := by
        rw [← hpart]; ext e; simp [NiceTD.introEdges]; tauto
      projWitness_join hcert a b E_out hsub hctx hpart hpart_a hpart_b
        (projWitness hcert a (E_out ∪ ↑b.introEdges) hsub.2.2.2.1
          (NiceTD.ctxValid_join_left hsub hctx) hpart_a)
        (projWitness hcert b (E_out ∪ ↑a.introEdges) hsub.2.2.2.2
          (NiceTD.ctxValid_join_right hsub hctx) hpart_b)

/-- Join-node helper for `agreesAt_unique`, factored out for fast elaboration. -/
private lemma agreesAt_unique_join {G : SimpleGraph V} {t : ℕ} {M : Finset (Sym2 V)} {r : V → ℚ}
    (a b : NiceTD V) (E_out : Set (Sym2 V))
    (hsub : NiceTD.SubtreeValid G t (.join a b))
    {s₁ s₂ : BagState a.bag}
    {hbag₁ hbag₂ : a.bag = b.bag}
    {sa₁ sa₂ : BagState a.bag} {sb₁ sb₂ : BagState b.bag}
    {jo₁ : JointOrder3 s₁.numLevels sa₁.numLevels (sb₁.cast hbag₁.symm).numLevels}
    {jo₂ : JointOrder3 s₂.numLevels sa₂.numLevels (sb₂.cast hbag₂.symm).numLevels}
    {hstep₁ : JoinStep s₁ sa₁ (sb₁.cast hbag₁.symm) jo₁}
    {hstep₂ : JoinStep s₂ sa₂ (sb₂.cast hbag₂.symm) jo₂}
    {da₁ : Deriv a sa₁} {da₂ : Deriv a sa₂}
    {db₁ : Deriv b sb₁} {db₂ : Deriv b sb₂}
    {wa₁ : (ordSpace a da₁).Carrier} {wa₂ : (ordSpace a da₂).Carrier}
    {wb₁ : (ordSpace b db₁).Carrier} {wb₂ : (ordSpace b db₂).Carrier}
    {j1a : JointOrder2 ((ordSpace a da₁).len wa₁) jo₁.L.val}
    {j1b : JointOrder2 ((ordSpace a da₂).len wa₂) jo₂.L.val}
    {hpin1a : IsPinned ((ordSpace a da₁).rho wa₁) jo₁.ι₂ j1a}
    {hpin1b : IsPinned ((ordSpace a da₂).rho wa₂) jo₂.ι₂ j1b}
    {j2a : JointOrder2 j1a.L.val ((ordSpace b db₁).len wb₁)}
    {j2b : JointOrder2 j1b.L.val ((ordSpace b db₂).len wb₂)}
    {hpin2a : IsPinned (j1a.ι₂ ∘ jo₁.ι₃ ∘
        Fin.cast (BagState.cast_numLevels hbag₁.symm sb₁).symm) ((ordSpace b db₁).rho wb₁) j2a}
    {hpin2b : IsPinned (j1b.ι₂ ∘ jo₂.ι₃ ∘
        Fin.cast (BagState.cast_numLevels hbag₂.symm sb₂).symm) ((ordSpace b db₂).rho wb₂) j2b}
    {ψ₁ : Fin j2a.L.val → ℚ} {ψ₂ : Fin j2b.L.val → ℚ}
    (h₁ : AgreesAt G M r (.join a b) E_out
      (⟨⟨hbag₁⟩, sa₁, sb₁, jo₁, ⟨hstep₁⟩, da₁, db₁⟩ : Deriv (.join a b) s₁)
      ⟨wa₁, wb₁, ⟨j1a, hpin1a⟩, ⟨j2a, hpin2a⟩⟩ ψ₁)
    (h₂ : AgreesAt G M r (.join a b) E_out
      (⟨⟨hbag₂⟩, sa₂, sb₂, jo₂, ⟨hstep₂⟩, da₂, db₂⟩ : Deriv (.join a b) s₂)
      ⟨wa₂, wb₂, ⟨j1b, hpin1b⟩, ⟨j2b, hpin2b⟩⟩ ψ₂)
    (iha : (⟨sa₁, da₁, wa₁⟩ : Σ s : BagState a.bag, Σ d : Deriv a s, (ordSpace a d).Carrier) =
      ⟨sa₂, da₂, wa₂⟩ ∧
      ∀ q : ℚ, (∃ i, (ψ₁ ∘ j2a.ι₁ ∘ j1a.ι₁) i = q) ↔ (∃ j, (ψ₂ ∘ j2b.ι₁ ∘ j1b.ι₁) j = q))
    (ihb : (⟨sb₁, db₁, wb₁⟩ : Σ s : BagState b.bag, Σ d : Deriv b s, (ordSpace b d).Carrier) =
      ⟨sb₂, db₂, wb₂⟩ ∧
      ∀ q : ℚ, (∃ i, (ψ₁ ∘ j2a.ι₂) i = q) ↔ (∃ j, (ψ₂ ∘ j2b.ι₂) j = q)) :
    (⟨s₁, (⟨⟨hbag₁⟩, sa₁, sb₁, jo₁, ⟨hstep₁⟩, da₁, db₁⟩ : Deriv (.join a b) s₁),
        ⟨wa₁, wb₁, ⟨j1a, hpin1a⟩, ⟨j2a, hpin2a⟩⟩⟩ :
      Σ s : BagState (NiceTD.join a b).bag,
        Σ d : Deriv (.join a b) s, (ordSpace (.join a b) d).Carrier) =
    ⟨s₂, (⟨⟨hbag₂⟩, sa₂, sb₂, jo₂, ⟨hstep₂⟩, da₂, db₂⟩ : Deriv (.join a b) s₂),
      ⟨wa₂, wb₂, ⟨j1b, hpin1b⟩, ⟨j2b, hpin2b⟩⟩⟩ ∧
    ∀ q : ℚ, (∃ i, ψ₁ i = q) ↔ (∃ j, ψ₂ j = q) := by
  have _ := hsub
  obtain ⟨hs, hΦ⟩ := bagState_eq_of_strictMono_map
    (h₁.1.comp ((j2a.mono₁.comp j1a.mono₂).comp jo₁.mono₁))
    (h₂.1.comp ((j2b.mono₁.comp j1b.mono₂).comp jo₂.mono₁))
    (fun u => (h₁.2.2.1 u).1.trans (h₂.2.2.1 u).1.symm)
    (fun u => (h₁.2.2.1 u).2.1.trans (h₂.2.2.1 u).2.1.symm)
    (fun u => (h₁.2.2.1 u).2.2.trans (h₂.2.2.1 u).2.2.symm)
    (fun u w => (h₁.2.2.2.1 u w).1.trans (h₂.2.2.2.1 u w).1.symm)
    (fun u w => (h₁.2.2.2.1 u w).2.trans (h₂.2.2.2.1 u w).2.symm)
  subst hs
  obtain ⟨hca, hra⟩ := iha
  obtain ⟨hcb, hrb⟩ := ihb
  have hsa : sa₁ = sa₂ := congrArg Sigma.fst hca
  have hsb : sb₁ = sb₂ := congrArg Sigma.fst hcb
  subst hsa; subst hsb
  have hda : da₁ = da₂ := by
    have h' := eq_of_heq (Sigma.mk.inj hca).2
    exact congrArg Sigma.fst h'
  have hdb : db₁ = db₂ := by
    have h' := eq_of_heq (Sigma.mk.inj hcb).2
    exact congrArg Sigma.fst h'
  subst hda; subst hdb
  have hwa : wa₁ = wa₂ := by
    have h' := eq_of_heq (Sigma.mk.inj hca).2
    exact eq_of_heq (Sigma.mk.inj h').2
  have hwb : wb₁ = wb₂ := by
    have h' := eq_of_heq (Sigma.mk.inj hcb).2
    exact eq_of_heq (Sigma.mk.inj h').2
  subst hwa; subst hwb
  have hψa : ∀ i, ψ₁ (j2a.ι₁ (j1a.ι₁ i)) = ψ₂ (j2b.ι₁ (j1b.ι₁ i)) := by
    obtain ⟨_, heq⟩ := strictMono_rat_unique
      (h₁.1.comp (j2a.mono₁.comp j1a.mono₁)) (h₂.1.comp (j2b.mono₁.comp j1b.mono₁)) hra
    exact fun i => heq i
  have hψb : ∀ i, ψ₁ (j2a.ι₂ i) = ψ₂ (j2b.ι₂ i) := by
    obtain ⟨_, heq⟩ := strictMono_rat_unique
      (h₁.1.comp j2a.mono₂) (h₂.1.comp j2b.mono₂) hrb
    exact fun i => heq i
  have hjo_ι₂ : ∀ i, ψ₁ (j2a.ι₁ (j1a.ι₂ (jo₁.ι₂ i))) = ψ₂ (j2b.ι₁ (j1b.ι₂ (jo₂.ι₂ i))) :=
    fun i => by
      have h1 := congrArg (fun k => ψ₁ (j2a.ι₁ k)) (hpin1a i)
      have h2 := congrArg (fun k => ψ₂ (j2b.ι₁ k)) (hpin1b i)
      exact h1.symm.trans ((hψa _).trans h2)
  let hLb : sb₁.numLevels = (sb₁.cast hbag₁.symm).numLevels :=
    (BagState.cast_numLevels hbag₁.symm sb₁).symm
  have hjo_ι₃ : ∀ i, ψ₁ (j2a.ι₁ (j1a.ι₂ (jo₁.ι₃ i))) = ψ₂ (j2b.ι₁ (j1b.ι₂ (jo₂.ι₃ i))) := by
    intro i
    let i' : Fin sb₁.numLevels := i.cast hLb.symm
    have hi_eq : i'.cast hLb = i := by ext; rfl
    have h1 := congrArg ψ₁ (hpin2a i')
    have h2 := congrArg ψ₂ (hpin2b i')
    dsimp only [Function.comp_apply] at h1 h2
    rw [hi_eq] at h1 h2
    rw [h1, h2, hψb]
  rcases jointOrder3_eq_of_strictMono
    (h₁.1.comp (j2a.mono₁.comp j1a.mono₂)) (h₂.1.comp (j2b.mono₁.comp j1b.mono₂))
    hΦ hjo_ι₂ hjo_ι₃ with ⟨rfl, hφJ⟩
  rcases jointOrder2_eq_of_strictMono
    (h₁.1.comp j2a.mono₁) (h₂.1.comp j2b.mono₁) hψa hφJ with ⟨rfl, hφ1⟩
  rcases jointOrder2_eq_of_strictMono h₁.1 h₂.1 hφ1 hψb with ⟨rfl, hψeq⟩
  refine ⟨rfl, fun q => ?_⟩
  constructor
  · rintro ⟨i, rfl⟩; exact ⟨i, (hψeq i).symm⟩
  · rintro ⟨j, rfl⟩; exact ⟨j, hψeq j⟩

/-- **Uniqueness of `AgreesAt` Realizations**: any two derivation-witness triples `(s₁, d₁, w₁, ψ₁)`
and `(s₂, d₂, w₂, ψ₂)` realizing the same `(M, r)` on `(td, E_out)` are identically equal
(and their rational level maps `ψ₁, ψ₂` agree). -/
private lemma agreesAt_unique {G : SimpleGraph V} {t : ℕ} {M : Finset (Sym2 V)} {r : V → ℚ} :
    ∀ (td : NiceTD V) (E_out : Set (Sym2 V)),
      NiceTD.SubtreeValid G t td →
      ∀ {s₁ s₂ : BagState td.bag} {d₁ : Deriv td s₁} {d₂ : Deriv td s₂}
        {w₁ : (ordSpace td d₁).Carrier} {w₂ : (ordSpace td d₂).Carrier}
        {ψ₁ : Fin ((ordSpace td d₁).len w₁) → ℚ} {ψ₂ : Fin ((ordSpace td d₂).len w₂) → ℚ},
        AgreesAt G M r td E_out d₁ w₁ ψ₁ →
        AgreesAt G M r td E_out d₂ w₂ ψ₂ →
        (⟨s₁, d₁, w₁⟩ : Σ s : BagState td.bag, Σ d : Deriv td s, (ordSpace td d).Carrier) =
          ⟨s₂, d₂, w₂⟩ ∧
        ∀ q : ℚ, (∃ i, ψ₁ i = q) ↔ (∃ j, ψ₂ j = q)
  | .leaf, _, _, (s₁ : BagState ∅), (s₂ : BagState ∅), PUnit.unit, PUnit.unit, (), (),
      _, _, _, _ => by
      have hs : s₁ = s₂ := (BagState.eq_empty s₁).trans (BagState.eq_empty s₂).symm
      subst hs
      exact ⟨rfl, fun _ => ⟨fun ⟨i, _⟩ => Fin.elim0 i, fun ⟨j, _⟩ => Fin.elim0 j⟩⟩
  | .introV v c, E_out, hsub, (s₁ : BagState (insert v c.bag)), (s₂ : BagState (insert v c.bag)),
      ⟨sc₁, ι₁, ⟨hstep₁⟩, dc₁⟩, ⟨sc₂, ι₂, ⟨hstep₂⟩, dc₂⟩,
      ⟨wc₁, ⟨jog₁, hpin₁⟩⟩, ⟨wc₂, ⟨jog₂, hpin₂⟩⟩, ψ₁, ψ₂, h₁, h₂ => by
      dsimp only [ordSpace] at ψ₁ ψ₂ h₁ h₂
      obtain ⟨hs, hΦ⟩ := bagState_eq_of_strictMono_map
        (h₁.1.comp jog₁.mono₂) (h₂.1.comp jog₂.mono₂)
        (fun u => (h₁.2.2.1 u).1.trans (h₂.2.2.1 u).1.symm)
        (fun u => (h₁.2.2.1 u).2.1.trans (h₂.2.2.1 u).2.1.symm)
        (fun u => (h₁.2.2.1 u).2.2.trans (h₂.2.2.1 u).2.2.symm)
        (fun u w => (h₁.2.2.2.1 u w).1.trans (h₂.2.2.2.1 u w).1.symm)
        (fun u w => (h₁.2.2.2.1 u w).2.trans (h₂.2.2.2.1 u w).2.symm)
      subst hs
      obtain ⟨hchild, hrc⟩ := agreesAt_unique c E_out hsub.2.2 h₁.2.2.2.2 h₂.2.2.2.2
      have hsc : sc₁ = sc₂ := congrArg Sigma.fst hchild
      subst hsc
      have hdc : dc₁ = dc₂ := by
        have h' := eq_of_heq (Sigma.mk.inj hchild).2
        exact congrArg Sigma.fst h'
      subst hdc
      have hwc : wc₁ = wc₂ := by
        have h' := eq_of_heq (Sigma.mk.inj hchild).2
        exact eq_of_heq (Sigma.mk.inj h').2
      subst hwc
      have hψc : ∀ i, ψ₁ (jog₁.ι₁ i) = ψ₂ (jog₂.ι₁ i) := by
        obtain ⟨_, heq⟩ := strictMono_rat_unique
          (h₁.1.comp jog₁.mono₁) (h₂.1.comp jog₂.mono₁) hrc
        exact fun i => heq i
      have hι : ι₁ = ι₂ := by
        apply Subtype.ext
        funext i
        have h1 : ψ₁ (jog₁.ι₂ (ι₁.1 i)) = ψ₁ (jog₁.ι₁ ((ordSpace c dc₁).rho wc₁ i)) :=
          congrArg ψ₁ (hpin₁ i).symm
        have h2 : ψ₂ (jog₂.ι₂ (ι₂.1 i)) = ψ₂ (jog₂.ι₁ ((ordSpace c dc₁).rho wc₁ i)) :=
          congrArg ψ₂ (hpin₂ i).symm
        have h3 : ψ₁ (jog₁.ι₂ (ι₁.1 i)) = ψ₂ (jog₂.ι₂ (ι₂.1 i)) := by
          rw [h1, h2, hψc]
        have h4 : ψ₂ (jog₂.ι₂ (ι₁.1 i)) = ψ₂ (jog₂.ι₂ (ι₂.1 i)) := (hΦ (ι₁.1 i)).symm.trans h3
        exact (h₂.1.comp jog₂.mono₂).injective h4
      subst hι
      rcases jointOrder2_eq_of_strictMono h₁.1 h₂.1 hψc hΦ with ⟨rfl, hψeq⟩
      refine ⟨rfl, fun q => ?_⟩
      constructor
      · rintro ⟨i, rfl⟩; exact ⟨i, (hψeq i).symm⟩
      · rintro ⟨j, rfl⟩; exact ⟨j, hψeq j⟩
  | .forgetV v c, E_out, hsub, (s₁ : BagState (c.bag.erase v)), (s₂ : BagState (c.bag.erase v)),
      ⟨⟨hv₁⟩, sc₁, ι₁, ⟨hstep₁⟩, dc₁⟩, ⟨⟨hv₂⟩, sc₂, ι₂, ⟨hstep₂⟩, dc₂⟩,
      w₁, w₂, ψ₁, ψ₂, h₁, h₂ => by
      dsimp only [ordSpace] at w₁ w₂ ψ₁ ψ₂ h₁ h₂
      obtain ⟨hs, hΦ⟩ := bagState_eq_of_strictMono_map
        (h₁.1.comp ((ordSpace c dc₁).rho_mono w₁ |>.comp ι₁.2))
        (h₂.1.comp ((ordSpace c dc₂).rho_mono w₂ |>.comp ι₂.2))
        (fun u => (h₁.2.2.1 u).1.trans (h₂.2.2.1 u).1.symm)
        (fun u => (h₁.2.2.1 u).2.1.trans (h₂.2.2.1 u).2.1.symm)
        (fun u => (h₁.2.2.1 u).2.2.trans (h₂.2.2.1 u).2.2.symm)
        (fun u w => (h₁.2.2.2.1 u w).1.trans (h₂.2.2.2.1 u w).1.symm)
        (fun u w => (h₁.2.2.2.1 u w).2.trans (h₂.2.2.2.1 u w).2.symm)
      subst hs
      obtain ⟨hchild, hrc⟩ := agreesAt_unique c E_out hsub.2 h₁.2.2.2.2 h₂.2.2.2.2
      have hsc : sc₁ = sc₂ := congrArg Sigma.fst hchild
      subst hsc
      have hdc : dc₁ = dc₂ := by
        have h' := eq_of_heq (Sigma.mk.inj hchild).2
        exact congrArg Sigma.fst h'
      subst hdc
      have hw : w₁ = w₂ := by
        have h' := eq_of_heq (Sigma.mk.inj hchild).2
        exact eq_of_heq (Sigma.mk.inj h').2
      subst hw
      have hψc : ∀ i, ψ₁ i = ψ₂ i := by
        obtain ⟨_, heq⟩ := strictMono_rat_unique h₁.1 h₂.1 hrc
        exact fun i => heq i
      have hι : ι₁ = ι₂ := by
        apply Subtype.ext
        funext i
        have h1 : ψ₂ ((ordSpace c dc₁).rho w₁ (ι₁.1 i)) = ψ₂ ((ordSpace c dc₁).rho w₁ (ι₂.1 i)) :=
          (hψc _).symm.trans (hΦ i)
        exact (h₂.1.comp ((ordSpace c dc₁).rho_mono w₁)).injective h1
      subst hι
      exact ⟨rfl, hrc⟩
  | .introE u v c, E_out, hsub, (s₁ : BagState c.bag), (s₂ : BagState c.bag),
      ⟨⟨huv₁⟩, sc₁, jo₁, pick₁, ⟨hstep₁⟩, dc₁⟩, ⟨⟨huv₂⟩, sc₂, jo₂, pick₂, ⟨hstep₂⟩, dc₂⟩,
      ⟨wc₁, ⟨jog₁, hpin₁⟩⟩, ⟨wc₂, ⟨jog₂, hpin₂⟩⟩, ψ₁, ψ₂, h₁, h₂ => by
      dsimp only [ordSpace] at ψ₁ ψ₂ h₁ h₂
      obtain ⟨hs, hΦ⟩ := bagState_eq_of_strictMono_map
        (h₁.1.comp (jog₁.mono₂.comp jo₁.mono₁))
        (h₂.1.comp (jog₂.mono₂.comp jo₂.mono₁))
        (fun u => (h₁.2.2.1 u).1.trans (h₂.2.2.1 u).1.symm)
        (fun u => (h₁.2.2.1 u).2.1.trans (h₂.2.2.1 u).2.1.symm)
        (fun u => (h₁.2.2.1 u).2.2.trans (h₂.2.2.1 u).2.2.symm)
        (fun u w => (h₁.2.2.2.1 u w).1.trans (h₂.2.2.2.1 u w).1.symm)
        (fun u w => (h₁.2.2.2.1 u w).2.trans (h₂.2.2.2.1 u w).2.symm)
      subst hs
      obtain ⟨hchild, hrc⟩ := agreesAt_unique c (insert s(u, v) E_out) hsub.2.2.2.2
        h₁.2.2.2.2 h₂.2.2.2.2
      have hsc : sc₁ = sc₂ := congrArg Sigma.fst hchild
      subst hsc
      have hdc : dc₁ = dc₂ := by
        have h' := eq_of_heq (Sigma.mk.inj hchild).2
        exact congrArg Sigma.fst h'
      subst hdc
      have hwc : wc₁ = wc₂ := by
        have h' := eq_of_heq (Sigma.mk.inj hchild).2
        exact eq_of_heq (Sigma.mk.inj h').2
      subst hwc
      have hpick : pick₁ = pick₂ := by
        have hnot_c : s(u, v) ∉ derivEdges c dc₁ :=
          fun h => hsub.2.2.2.1 (derivEdges_subset_introEdges c dc₁ h)
        have heq := h₁.2.1.trans h₂.2.1.symm
        cases pick₁ <;> cases pick₂
        · rfl
        · exfalso
          have hmem : s(u, v) ∈ derivEdges c dc₁ := by
            simp only [Bool.false_eq_true, ↓reduceIte] at heq; rw [heq]; exact mem_insert_self _ _
          exact hnot_c hmem
        · exfalso
          have hmem : s(u, v) ∈ derivEdges c dc₁ := by
            simp only [Bool.false_eq_true, ↓reduceIte] at heq; rw [← heq]; exact mem_insert_self _ _
          exact hnot_c hmem
        · rfl
      subst hpick
      have hψc : ∀ i, ψ₁ (jog₁.ι₁ i) = ψ₂ (jog₂.ι₁ i) := by
        obtain ⟨_, heq⟩ := strictMono_rat_unique
          (h₁.1.comp jog₁.mono₁) (h₂.1.comp jog₂.mono₁) hrc
        exact fun i => heq i
      have hjo_ι₂ : ∀ i, ψ₁ (jog₁.ι₂ (jo₁.ι₂ i)) = ψ₂ (jog₂.ι₂ (jo₂.ι₂ i)) := fun i => by
        rw [← congrArg ψ₁ (hpin₁ i), ← congrArg ψ₂ (hpin₂ i), hψc]
      rcases jointOrder2_eq_of_strictMono
        (h₁.1.comp jog₁.mono₂) (h₂.1.comp jog₂.mono₂) hΦ hjo_ι₂ with ⟨rfl, hφJ⟩
      rcases jointOrder2_eq_of_strictMono h₁.1 h₂.1 hψc hφJ with ⟨rfl, hψeq⟩
      refine ⟨rfl, fun q => ?_⟩
      constructor
      · rintro ⟨i, rfl⟩; exact ⟨i, (hψeq i).symm⟩
      · rintro ⟨j, rfl⟩; exact ⟨j, hψeq j⟩
  | .join a b, E_out, hsub, (s₁ : BagState a.bag), (s₂ : BagState a.bag),
      ⟨⟨hbag₁⟩, sa₁, sb₁, jo₁, ⟨hstep₁⟩, da₁, db₁⟩,
      ⟨⟨hbag₂⟩, sa₂, sb₂, jo₂, ⟨hstep₂⟩, da₂, db₂⟩,
      ⟨wa₁, wb₁, ⟨j1a, hpin1a⟩, ⟨j2a, hpin2a⟩⟩,
      ⟨wa₂, wb₂, ⟨j1b, hpin1b⟩, ⟨j2b, hpin2b⟩⟩, ψ₁, ψ₂, h₁, h₂ => by
      dsimp only [ordSpace] at ψ₁ ψ₂ h₁ h₂
      exact agreesAt_unique_join a b E_out hsub h₁ h₂
        (agreesAt_unique a (E_out ∪ ↑b.introEdges) hsub.2.2.2.1 h₁.2.2.2.2.1 h₂.2.2.2.2.1)
        (agreesAt_unique b (E_out ∪ ↑a.introEdges) hsub.2.2.2.2 h₁.2.2.2.2.2 h₂.2.2.2.2.2)

/-- Injectivity of `rootToPeeling` at any valid root nice tree decomposition `td`. -/
lemma rootToPeeling_injective {G : SimpleGraph V} {t : ℕ} {td : NiceTD V}
    (hroot : NiceTD.RootValid G t td) :
    Function.Injective (rootToPeeling hroot) := by
  intro p₁ p₂ heq
  have h1 := rootToPeeling_spec hroot p₁
  have h2 := rootToPeeling_spec hroot p₂
  have hag₂ : AgreesAt G (rootToPeeling hroot p₁).1
      (peelRank (rootToPeeling hroot p₁).1 (rootToPeeling hroot p₁).2) td ∅ p₂.1 p₂.2
      (fun j => (j.val : ℚ)) := by
    rw [heq]; exact h2.2.2.2.2.2
  have ⟨hsig, _⟩ := agreesAt_unique td ∅ hroot.1 h1.2.2.2.2.2 hag₂
  have hd : p₁.1 = p₂.1 := by
    have h' := eq_of_heq (Sigma.mk.inj hsig).2
    exact congrArg Sigma.fst h'
  have hw : HEq p₁.2 p₂.2 := by
    have h' := eq_of_heq (Sigma.mk.inj hsig).2
    exact (Sigma.mk.inj h').2
  exact Sigma.ext hd hw

/-- Any `AgreesAt G M r` realization along `toRatMap ψ'` reproduces `r x` via `extractRank`. -/
private lemma extractRank_eq_of_agreesAt {G : SimpleGraph V} {M : Finset (Sym2 V)} {r : V → ℚ}
    (hcert : IsRankCert G M r) {L_glob : ℕ} :
    ∀ (td' : NiceTD V) (E_out : Set (Sym2 V)) {s' : BagState td'.bag}
      (d' : Deriv td' s') (w' : (ordSpace td' d').Carrier)
      (ψ' : Fin ((ordSpace td' d').len w') → Fin L_glob),
      AgreesAt G M r td' E_out d' w' (toRatMap ψ') →
      ∀ x ∈ satVerts (derivEdges td' d'),
        WithBot.map (fun ℓ : Fin L_glob => (ℓ.val : ℚ))
          (extractRank td' d' w' ψ' x) = ↑(r x)
  | .leaf, _, _, _, _, _, _, x, hx => by simp [derivEdges] at hx
  | .introV v c, E_out, (_ : BagState (insert v c.bag)), ⟨_, _, _, dc⟩, ⟨wc, jog⟩,
      ψ', hag, x, hx => by
      dsimp only [ordSpace] at ψ' hag
      exact extractRank_eq_of_agreesAt hcert c E_out dc wc (ψ' ∘ jog.1.ι₁) hag.2.2.2.2 x hx
  | .forgetV v c, E_out, (_ : BagState (c.bag.erase v)), ⟨_, _, _, _, dc⟩, wc,
      ψ', hag, x, hx => by
      dsimp only [ordSpace] at ψ' hag
      exact extractRank_eq_of_agreesAt hcert c E_out dc wc ψ' hag.2.2.2.2 x hx
  | .introE u v c, E_out, (s' : BagState c.bag), ⟨⟨hu, hv⟩, s_c, jo, pick, ⟨hstep⟩, dc⟩,
      ⟨wc, jog⟩, ψ', hag, x, hx => by
      dsimp only [ordSpace] at ψ' hag
      cases pick with
      | false =>
        exact extractRank_eq_of_agreesAt hcert c (insert s(u, v) E_out) dc wc (ψ' ∘ jog.1.ι₁)
          hag.2.2.2.2 x hx
      | true =>
        dsimp only [extractRank, derivEdges] at hx ⊢
        simp only [↓reduceIte] at hx ⊢
        by_cases hxu : x = u ∨ x = v
        · simp only [hxu, ↓reduceIte]
          rw [← withBot_map_toRatMap]
          have huvM : s(u, v) ∈ M := by
            have : s(u, v) ∈ insert s(u, v) (derivEdges c dc) := mem_insert_self _ _
            have hME' := hag.2.1
            simp only [↓reduceIte] at hME'
            rw [hME'] at this; exact (mem_inter.1 this).1
          have huM : u ∈ satVerts M := mem_satVerts.2 ⟨s(u, v), huvM, by simp⟩
          have hru : WithBot.map (toRatMap (ψ' ∘ jog.1.ι₂ ∘ jo.ι₁)) (s'.rank ⟨u, hu⟩) = ↑(r u) := by
            have h := (hag.2.2.1 ⟨u, hu⟩).2.2
            simp only [huM, ↓reduceIte] at h
            exact h
          change WithBot.map (toRatMap (ψ' ∘ jog.1.ι₂ ∘ jo.ι₁)) (s'.rank ⟨u, hu⟩) = _
          rw [hru]
          rcases hxu with rfl | hxv
          · rfl
          · rw [hxv]; exact congrArg WithBot.some (hcert.2.1 u v huvM)
        · simp only [hxu, ↓reduceIte]
          have hxc : x ∈ satVerts (derivEdges c dc) := by
            obtain ⟨e, he, hxe⟩ := mem_satVerts.1 hx
            rcases mem_insert.1 he with rfl | hec
            · exact False.elim (hxu (Sym2.mem_iff.1 hxe))
            · exact mem_satVerts.2 ⟨e, hec, hxe⟩
          exact extractRank_eq_of_agreesAt hcert c (insert s(u, v) E_out) dc wc (ψ' ∘ jog.1.ι₁)
            hag.2.2.2.2 x hxc
  | .join a b, E_out, (_ : BagState a.bag), ⟨_, _, _, _, _, da, db⟩, ⟨wa, wb, jo1, jo2⟩,
      ψ', hag, x, hx => by
      dsimp only [ordSpace] at ψ' hag
      dsimp only [extractRank, derivEdges] at hx ⊢
      change WithBot.map (fun ℓ : Fin L_glob => (ℓ.val : ℚ))
          (match extractRank a da wa (ψ' ∘ jo2.1.ι₁ ∘ jo1.1.ι₁) x with
           | (ℓ : Fin L_glob) => ↑ℓ
           | ⊥ => extractRank b db wb (ψ' ∘ jo2.1.ι₂) x) = ↑(r x)
      cases ha : extractRank a da wa (ψ' ∘ jo2.1.ι₁ ∘ jo1.1.ι₁) x with
      | coe ℓ =>
        have hxa : x ∈ satVerts (derivEdges a da) :=
          (extractRank_ne_bot_iff a da wa _ x).1 (by rw [ha]; simp)
        have h1 := extractRank_eq_of_agreesAt hcert a (E_out ∪ ↑b.introEdges) da wa
          (ψ' ∘ jo2.1.ι₁ ∘ jo1.1.ι₁) hag.2.2.2.2.1 x hxa
        rw [ha] at h1; exact h1
      | bot =>
        have hnot_a : x ∉ satVerts (derivEdges a da) :=
          fun h => (extractRank_ne_bot_iff a da wa _ x).2 h ha
        have hxb : x ∈ satVerts (derivEdges b db) := by
          obtain ⟨e, he, hxe⟩ := mem_satVerts.1 hx
          rcases mem_union.1 he with h1 | h2
          · exact False.elim (hnot_a (mem_satVerts.2 ⟨e, h1, hxe⟩))
          · exact mem_satVerts.2 ⟨e, h2, hxe⟩
        exact extractRank_eq_of_agreesAt hcert b (E_out ∪ ↑a.introEdges) db wb (ψ' ∘ jo2.1.ι₂)
          hag.2.2.2.2.2 x hxb

/-- Surjectivity of `rootToPeeling` onto all valid bridge-peeling pairs `(M, ω)`. -/
lemma rootToPeeling_surjective {G : SimpleGraph V} {t : ℕ} {td : NiceTD V}
    (hroot : NiceTD.RootValid G t td) (M : Finset (Sym2 V)) (ω : WeakOrder M)
    (hval : IsValidPeelingOrder G M ω) :
    ∃ p : Σ d : Deriv td (BagState.empty.cast hroot.2.1.symm), (ordSpace td d).Carrier,
      rootToPeeling hroot p = ⟨M, ω⟩ := by
  classical
  have hcert : IsRankCert G M (peelRank M ω) := hval
  have hpart : (↑td.introEdges : Set (Sym2 V)) ∪ ∅ = G.edgeSet := by
    rw [Set.union_empty]; exact hroot.2.2
  let bw := projWitness hcert td ∅ hroot.1 (NiceTD.ctxValid_root hroot) hpart
  have hs_eq : projState G M (peelRank M ω) td ∅ = BagState.empty.cast hroot.2.1.symm := by
    have hcast : ∀ {B : Finset V} (h : B = ∅) (s : BagState B), s = BagState.empty.cast h.symm := by
      intro B h s; subst h; exact BagState.eq_empty s
    exact hcast hroot.2.1 _
  let d0 : Deriv td (BagState.empty.cast hroot.2.1.symm) := hs_eq ▸ projDeriv hcert td ∅ hroot.1
    (NiceTD.ctxValid_root hroot) hpart
  let w0 : (ordSpace td d0).Carrier := by
    have h : ∀ {s₁ s₂ : BagState td.bag} (hs : s₁ = s₂) (d : Deriv td s₁),
        (ordSpace td d).Carrier → (ordSpace td (hs ▸ d)).Carrier := by
      intro _ _ hs _ w; subst hs; exact w
    exact h hs_eq _ bw.w
  have hspec := rootToPeeling_spec hroot ⟨d0, w0⟩
  have hM_eq : (rootToPeeling hroot ⟨d0, w0⟩).1 = M := by
    have h1 : derivEdges td d0 = derivEdges td (projDeriv hcert td ∅ hroot.1
        (NiceTD.ctxValid_root hroot) hpart) := by
      have h : ∀ {s₁ s₂ : BagState td.bag} (hs : s₁ = s₂) (d : Deriv td s₁),
          derivEdges td (hs ▸ d) = derivEdges td d := by
        intro _ _ hs _; subst hs; rfl
      exact h hs_eq _
    rw [hspec.1, h1, derivEdges_projDeriv hcert]
    ext e
    simp only [mem_inter, and_iff_left_iff_imp]
    intro he
    have : e ∈ G.edgeSet := hval.1.1 e he
    rw [← hroot.2.2] at this
    exact this
  let S_ω : Finset ℚ := Finset.univ.image fun j : Fin ω.numLevels.val => (j.val : ℚ)
  have hS_eq : subActiveRats G M (peelRank M ω) td ∅ = S_ω := by
    ext q
    constructor
    · intro hq
      let j_idx := ((subActiveRats G M (peelRank M ω) td ∅).orderIsoOfFin rfl).symm ⟨q, hq⟩
      obtain ⟨x, hxM, hrx⟩ := agreesAt_len_mem_range td ∅ _ bw.w
        (fun j => ((subActiveRats G M (peelRank M ω) td ∅).orderIsoOfFin rfl (j.cast bw.hL)).1)
        bw.hag (j_idx.cast bw.hL.symm)
      have hcast : (j_idx.cast bw.hL.symm).cast bw.hL = j_idx := by ext; rfl
      rw [hcast] at hrx
      have hq_eq : ((subActiveRats G M (peelRank M ω) td ∅).orderIsoOfFin rfl j_idx).1 = q := by
        simp [j_idx]
      rw [hq_eq] at hrx
      obtain ⟨e, heM, hxe⟩ := mem_satVerts.1 hxM
      rw [peelRank_eq_of_mem hval.1 ω (e := ⟨e, heM⟩) hxe] at hrx
      exact mem_image.2 ⟨ω.level ⟨e, heM⟩, mem_univ _, hrx⟩
    · intro hq
      obtain ⟨k, _, rfl⟩ := mem_image.1 hq
      obtain ⟨e, hek⟩ := ω.surj k
      have heG : e.1 ∈ td.introEdges := by
        have := hval.1.1 e.1 e.2; rw [← hroot.2.2] at this; exact this
      have hhit : ∀ (td' : NiceTD V) (E_out : Set (Sym2 V)),
          NiceTD.SubtreeValid G t td' →
          e.1 ∈ td'.introEdges →
          ((ω.level e).val : ℚ) ∈ subActiveRats G M (peelRank M ω) td' E_out := by
        intro td'
        induction td' with
        | leaf => intro _ _ h; exact False.elim (notMem_empty _ h)
        | introV v c ih =>
          intro E_out hsub he'
          exact mem_union_left _ (ih E_out hsub.2.2 he')
        | forgetV v c ih =>
          intro E_out hsub he'
          exact ih E_out hsub.2 he'
        | introE u v c ih =>
          intro E_out hsub he'
          rcases mem_insert.1 he' with heq | hec
          · refine mem_union_right _ (mem_union_left _ ?_)
            have huM : u ∈ satVerts M := mem_satVerts.2 ⟨e.1, e.2, by rw [heq]; simp⟩
            have hru : peelRank M ω u = ((ω.level e).val : ℚ) :=
              peelRank_eq_of_mem hval.1 ω (e := e) (by rw [heq]; simp)
            rw [← hru]
            unfold activeRats
            refine mem_union_left _
              (mem_union_left _ (mem_biUnion.2 ⟨⟨u, hsub.2.1⟩, mem_univ _, ?_⟩))
            simp [huM]
          · exact mem_union_left _ (ih (insert s(u, v) E_out) hsub.2.2.2.2 hec)
        | join a b iha ihb =>
          intro E_out hsub he'
          rcases mem_union.1 he' with ha | hb
          · exact mem_union_left _ (mem_union_left _
              (iha (E_out ∪ ↑b.introEdges) hsub.2.2.2.1 ha))
          · exact mem_union_right _ (ihb (E_out ∪ ↑a.introEdges) hsub.2.2.2.2 hb)
      rw [← hek]
      exact hhit td ∅ hroot.1 heG
  let ψ_bw : Fin ((ordSpace td (projDeriv hcert td ∅ hroot.1
      (NiceTD.ctxValid_root hroot) hpart)).len bw.w) → ℚ :=
    fun j => ((subActiveRats G M (peelRank M ω) td ∅).orderIsoOfFin rfl (j.cast bw.hL)).1
  have hψ_bw_mono : StrictMono ψ_bw := fun _ _ h =>
    ((subActiveRats G M (peelRank M ω) td ∅).orderIsoOfFin rfl).strictMono h
  have hψ_bw_range : ∀ q : ℚ,
      (∃ i, ψ_bw i = q) ↔ (∃ j : Fin ω.numLevels.val, (j.val : ℚ) = q) := by
    intro q
    constructor
    · rintro ⟨i, rfl⟩
      have hmem : ψ_bw i ∈ S_ω := by
        rw [← hS_eq]; exact ((subActiveRats G M (peelRank M ω) td ∅).orderIsoOfFin rfl _).2
      exact mem_image.1 hmem |> fun ⟨j, _, hj⟩ => ⟨j, hj⟩
    · rintro ⟨j, rfl⟩
      have hmem : (j.val : ℚ) ∈ subActiveRats G M (peelRank M ω) td ∅ := by
        rw [hS_eq]; exact mem_image_of_mem _ (mem_univ j)
      let k := ((subActiveRats G M (peelRank M ω) td ∅).orderIsoOfFin rfl).symm ⟨_, hmem⟩
      refine ⟨k.cast bw.hL.symm, ?_⟩
      dsimp only [ψ_bw]
      have hcast : (k.cast bw.hL.symm).cast bw.hL = k := by ext; rfl
      rw [hcast]; simp [k]
  obtain ⟨hL_bw, hψ_bw_eq⟩ := strictMono_rat_unique hψ_bw_mono
    (fun _ _ h => Nat.cast_lt.2 h) hψ_bw_range
  have hψ_id : ψ_bw = fun j => (j.val : ℚ) := funext fun j => by
    rw [hψ_bw_eq j]; rfl
  have hag0 : AgreesAt G M (peelRank M ω) td ∅ d0 w0 (fun j => (j.val : ℚ)) := by
    have h : ∀ {s₁ s₂ : BagState td.bag} (hs : s₁ = s₂) (d : Deriv td s₁)
        (w : (ordSpace td d).Carrier),
        AgreesAt G M (peelRank M ω) td ∅ d w (fun j => (j.val : ℚ)) →
        AgreesAt G M (peelRank M ω) td ∅ (hs ▸ d)
          (by subst hs; exact w) (fun j => (j.val : ℚ)) := by
      intro _ _ hs _ _ ha; subst hs; exact ha
    have hbw' : AgreesAt G M (peelRank M ω) td ∅ _ bw.w (fun j => (j.val : ℚ)) :=
      hψ_id ▸ bw.hag
    exact h hs_eq _ bw.w hbw'
  have hlen0 : (ordSpace td d0).len w0 = ω.numLevels.val := by
    have h : ∀ {s₁ s₂ : BagState td.bag} (hs : s₁ = s₂) (d : Deriv td s₁)
        (w : (ordSpace td d).Carrier),
        (ordSpace td (hs ▸ d)).len (by subst hs; exact w) = (ordSpace td d).len w := by
      intro _ _ hs _ _; subst hs; rfl
    exact (h hs_eq _ bw.w).trans hL_bw
  refine ⟨⟨d0, w0⟩, ?_⟩
  refine Sigma.ext hM_eq ?_
  have hcast_eq : ∀ {M₁ M₂ : Finset (Sym2 V)} (hM : M₁ = M₂)
      (ω₁ : WeakOrder M₁) (ω₂ : WeakOrder M₂),
      ω₁.numLevels.val = ω₂.numLevels.val →
      (∀ (e : Sym2 V) (h1 : e ∈ M₁) (h2 : e ∈ M₂),
        (ω₁.level ⟨e, h1⟩).val = (ω₂.level ⟨e, h2⟩).val) →
      HEq ω₁ ω₂ := by
    intro M₁ M₂ hM ω₁ ω₂ hL hlev
    subst hM
    exact heq_of_eq (WeakOrder.ext (Fin.ext hL) fun e => hlev e.1 e.2 e.2)
  refine hcast_eq hM_eq _ ω (hspec.2.2.2.1.trans hlen0) fun e he1 he2 => ?_
  have he_sat : ∀ x, x ∈ e → x ∈ satVerts (derivEdges td d0) := fun x hx =>
    mem_satVerts.2 ⟨e, hspec.1 ▸ he1, hx⟩
  obtain ⟨x, hxe⟩ := sym2_exists_mem e
  have h1 := extractRank_eq_of_agreesAt hcert td ∅ d0 w0 id hag0 x (he_sat x hxe)
  have h2 := peelRank_eq_of_mem hval.1 ω (e := ⟨e, he2⟩) hxe
  rw [h2] at h1
  have h3 := rootPeelingOrder_level_eq hroot ⟨d0, w0⟩ ⟨e, he1⟩ x hxe
  rw [h3, WithBot.map_coe, Fin.val_cast] at h1
  exact Nat.cast_injective (WithBot.coe_injective h1)

end BackwardProjectionAndBijection

section CountingMainTheorems

variable {V : Type*} [Fintype V] [LinearOrder V]

/-- **Companion Headline Theorem (Exact Cardinality Spectrum)**: for every finite simple graph `G`,
every valid width-`t` nice tree decomposition `td`, and every cardinality `k : ℕ`, the computable
signed treewidth DP `urmSpectrum td k` equals the exact number of `k`-edge uniquely restricted
matchings of `G`. -/
theorem urmSpectrum_eq_card_urm_size {G : SimpleGraph V} {t : ℕ} {td : NiceTD V}
    (hroot : NiceTD.RootValid G t td) (k : ℕ) :
    urmSpectrum td k = (((urmFamily G).filter (fun M => M.card = k)).card : ℤ) := by
  classical
  unfold urmSpectrum
  simp only [hroot.2.1, ↓reduceDIte]
  rw [dpSpectrumTable_eq_sum_deriv]
  let s0 : BagState td.bag := BagState.empty.cast hroot.2.1.symm
  have hs0_len : s0.numLevels = 0 :=
    BagState.cast_numLevels hroot.2.1.symm (BagState.empty (V := V))
  let _ : ∀ d : Deriv td s0, Fintype ((ordSpace td d).Carrier) :=
    fun d => (ordSpace td d).fintype
  -- Replace each `derivSign td d` with the signed sum over `(ordSpace td d).Carrier`.
  have h1 :
      ∑ d : Deriv td s0, (if derivEdgeCount td d = k then derivSign td d else 0) =
      ∑ p : Σ d : Deriv td s0, (ordSpace td d).Carrier,
        if derivEdgeCount td p.1 = k then
          (-1 : ℤ) ^ (derivEdgeCount td p.1 + (ordSpace td p.1).len p.2)
        else 0 := by
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun d _ => ?_
    by_cases hk : derivEdgeCount td d = k
    · simp only [hk, ↓reduceIte]
      rw [← sum_ordWitness_eq_derivSign td s0 d]
      refine Finset.sum_congr rfl fun w _ => by congr 1; omega
    · simp only [hk, ↓reduceIte, Finset.sum_const_zero]
  rw [h1, ← sum_peelSum_size_eq_card_urm G k]
  -- Expand the RHS as a sigma sum over `M ∈ (allMatchings G).filter (M.card = k)` and valid `ω`.
  let Tgt := Finset.univ.filter fun q : Σ M : Finset (Sym2 V), WeakOrder M =>
    q.1 ∈ (allMatchings G).filter (fun M => M.card = k) ∧ IsValidPeelingOrder G q.1 q.2
  have hrhs :
      ∑ M ∈ (allMatchings G).filter (fun M => M.card = k), peelSum G M =
      ∑ q ∈ Tgt, (-1 : ℤ) ^ (q.1.card + (q.2.numLevels : ℕ)) := by
    have hpeel : ∀ M ∈ (allMatchings G).filter (fun M => M.card = k),
        peelSum G M = ∑ ω : WeakOrder M,
          if IsValidPeelingOrder G M ω then (-1 : ℤ) ^ (M.card + (ω.numLevels : ℕ)) else 0 := by
      intro M _
      dsimp only [peelSum]
      refine Finset.sum_congr rfl fun ω _ => ?_
      split_ifs with hv
      · have hle : ω.numLevels.val ≤ M.card := by
          have := ω.numLevels.isLt; simp only [Fintype.card_coe] at this; omega
        exact neg_one_pow_sub hle
      · rfl
    rw [Finset.sum_congr rfl hpeel]
    have h1' :
        ∑ M ∈ (allMatchings G).filter (fun M => M.card = k),
          ∑ ω : WeakOrder M,
            (if IsValidPeelingOrder G M ω then (-1 : ℤ) ^ (M.card + (ω.numLevels : ℕ)) else 0) =
        ∑ M : Finset (Sym2 V), ∑ ω : WeakOrder M,
          if M ∈ (allMatchings G).filter (fun M => M.card = k) ∧ IsValidPeelingOrder G M ω then
            (-1 : ℤ) ^ (M.card + (ω.numLevels : ℕ))
          else 0 := by
      conv_lhs =>
        rw [← Finset.univ_inter ((allMatchings G).filter (fun M => M.card = k)),
          ← Finset.sum_ite_mem]
      refine Finset.sum_congr rfl fun M _ => ?_
      by_cases hM : M ∈ (allMatchings G).filter (fun M => M.card = k)
      · simp only [hM, true_and, ↓reduceIte]
      · simp only [hM, false_and, ↓reduceIte, Finset.sum_const_zero]
    rw [h1']
    have hsig :
        (∑ q : Σ M : Finset (Sym2 V), WeakOrder M,
          if q.1 ∈ (allMatchings G).filter (fun M => M.card = k) ∧ IsValidPeelingOrder G q.1 q.2
          then (-1 : ℤ) ^ (q.1.card + (q.2.numLevels : ℕ)) else 0) =
        ∑ q ∈ Tgt, (-1 : ℤ) ^ (q.1.card + (q.2.numLevels : ℕ)) :=
      (Finset.sum_filter _ _).symm
    rw [Fintype.sum_sigma] at hsig
    exact hsig
  rw [hrhs, ← Finset.sum_filter]
  -- Biject `{ p // derivEdgeCount td p.1 = k }` onto `Tgt` via `rootToPeeling hroot`.
  refine Finset.sum_bij (fun p _ => rootToPeeling hroot p) ?_ ?_ ?_ ?_
  · intro p hp
    have hspec := rootToPeeling_spec hroot p
    have hk : derivEdgeCount td p.1 = k := (mem_filter.1 hp).2
    refine mem_filter.2
      ⟨mem_univ _, mem_filter.2 ⟨hspec.2.1, hspec.2.2.1.trans hk⟩, hspec.2.2.2.2.1⟩
  · intro p₁ _ p₂ _ heq
    exact rootToPeeling_injective hroot heq
  · intro q hq
    obtain ⟨hM_filt, hval⟩ := (mem_filter.1 hq).2
    obtain ⟨p, hp_eq⟩ := rootToPeeling_surjective hroot q.1 q.2 hval
    have hspec := rootToPeeling_spec hroot p
    have hk : derivEdgeCount td p.1 = k := by
      have hcard_eq : (rootToPeeling hroot p).1.card = q.1.card := by rw [hp_eq]
      rw [← hspec.2.2.1, hcard_eq]
      exact (mem_filter.1 hM_filt).2
    exact ⟨p, mem_filter.2 ⟨mem_univ _, hk⟩, hp_eq⟩
  · intro p _
    have hspec := rootToPeeling_spec hroot p
    rw [hspec.2.2.1, hspec.2.2.2.1]

/-- **Companion Headline Theorem (Exact Total URM Count)**: for every finite simple graph `G` and
every valid width-`t` nice tree decomposition `td`, the computable signed treewidth DP
`urmCounter td` (running in `dpWork td ≤ td.nodeCount * dpStepBound t` integer transitions) equals
the exact total number `(urmFamily G).card` of uniquely restricted matchings of `G`. -/
theorem urmCounter_eq_card_urm {G : SimpleGraph V} {t : ℕ} {td : NiceTD V}
    (hroot : NiceTD.RootValid G t td) :
    urmCounter td = ((urmFamily G).card : ℤ) := by
  classical
  unfold urmCounter
  simp only [hroot.2.1, ↓reduceDIte]
  rw [dpCountTable_eq_sum_deriv]
  let s0 : BagState td.bag := BagState.empty.cast hroot.2.1.symm
  have hs0_len : s0.numLevels = 0 :=
    BagState.cast_numLevels hroot.2.1.symm (BagState.empty (V := V))
  let _ : ∀ d : Deriv td s0, Fintype ((ordSpace td d).Carrier) :=
    fun d => (ordSpace td d).fintype
  have h1 :
      ∑ d : Deriv td s0, derivSign td d =
      ∑ p : Σ d : Deriv td s0, (ordSpace td d).Carrier,
        (-1 : ℤ) ^ (derivEdgeCount td p.1 + (ordSpace td p.1).len p.2) := by
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [← sum_ordWitness_eq_derivSign td s0 d]
    refine Finset.sum_congr rfl fun w _ => by congr 1; dsimp only; omega
  rw [h1, ← sum_peelSum_eq_card_urm G]
  let Tgt := Finset.univ.filter fun q : Σ M : Finset (Sym2 V), WeakOrder M =>
    q.1 ∈ allMatchings G ∧ IsValidPeelingOrder G q.1 q.2
  have hrhs :
      ∑ M ∈ allMatchings G, peelSum G M =
      ∑ q ∈ Tgt, (-1 : ℤ) ^ (q.1.card + (q.2.numLevels : ℕ)) := by
    have hpeel : ∀ M ∈ allMatchings G,
        peelSum G M = ∑ ω : WeakOrder M,
          if IsValidPeelingOrder G M ω then (-1 : ℤ) ^ (M.card + (ω.numLevels : ℕ)) else 0 := by
      intro M _
      dsimp only [peelSum]
      refine Finset.sum_congr rfl fun ω _ => ?_
      split_ifs with hv
      · have hle : ω.numLevels.val ≤ M.card := by
          have := ω.numLevels.isLt; simp only [Fintype.card_coe] at this; omega
        exact neg_one_pow_sub hle
      · rfl
    rw [Finset.sum_congr rfl hpeel]
    have h1' :
        ∑ M ∈ allMatchings G, ∑ ω : WeakOrder M,
          (if IsValidPeelingOrder G M ω then (-1 : ℤ) ^ (M.card + (ω.numLevels : ℕ)) else 0) =
        ∑ M : Finset (Sym2 V), ∑ ω : WeakOrder M,
          if M ∈ allMatchings G ∧ IsValidPeelingOrder G M ω then
            (-1 : ℤ) ^ (M.card + (ω.numLevels : ℕ))
          else 0 := by
      conv_lhs => rw [← Finset.univ_inter (allMatchings G), ← Finset.sum_ite_mem]
      refine Finset.sum_congr rfl fun M _ => ?_
      by_cases hM : M ∈ allMatchings G
      · simp only [hM, true_and, ↓reduceIte]
      · simp only [hM, false_and, ↓reduceIte, Finset.sum_const_zero]
    rw [h1']
    have hsig :
        (∑ q : Σ M : Finset (Sym2 V), WeakOrder M,
          if q.1 ∈ allMatchings G ∧ IsValidPeelingOrder G q.1 q.2
          then (-1 : ℤ) ^ (q.1.card + (q.2.numLevels : ℕ)) else 0) =
        ∑ q ∈ Tgt, (-1 : ℤ) ^ (q.1.card + (q.2.numLevels : ℕ)) :=
      (Finset.sum_filter _ _).symm
    rw [Fintype.sum_sigma] at hsig
    exact hsig
  rw [hrhs]
  refine Finset.sum_bij (fun p _ => rootToPeeling hroot p) ?_ ?_ ?_ ?_
  · intro p _
    have hspec := rootToPeeling_spec hroot p
    exact mem_filter.2 ⟨mem_univ _, hspec.2.1, hspec.2.2.2.2.1⟩
  · intro p₁ _ p₂ _ heq
    exact rootToPeeling_injective hroot heq
  · intro q hq
    obtain ⟨_, hval⟩ := (mem_filter.1 hq).2
    obtain ⟨p, hp_eq⟩ := rootToPeeling_surjective hroot q.1 q.2 hval
    exact ⟨p, mem_univ _, hp_eq⟩
  · intro p _
    have hspec := rootToPeeling_spec hroot p
    rw [hspec.2.2.1, hspec.2.2.2.1]

/-- **Companion Headline Theorem (Exact Maximum-URM Count)**: for every finite simple graph `G`
and every valid width-`t` nice tree decomposition `td`, `urmMaxCount td` computes the exact
number of maximum-cardinality uniquely restricted matchings of `G`. -/
theorem urmMaxCount_eq_card_max_urm {G : SimpleGraph V} {t : ℕ} {td : NiceTD V}
    (hroot : NiceTD.RootValid G t td) :
    urmMaxCount td = (((urmFamily G).filter (fun M => M.card = maxCardURM G)).card : ℤ) := by
  unfold urmMaxCount
  rw [urmOptimizer_eq_maxCardURM hroot]
  exact urmSpectrum_eq_card_urm_size hroot (maxCardURM G)

end CountingMainTheorems

end URMTreewidth
