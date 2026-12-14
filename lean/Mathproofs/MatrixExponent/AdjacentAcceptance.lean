import Mathproofs.MatrixExponent.LayerComposition
import Mathproofs.MatrixExponent.ComparatorBridge

/-! A strict adjacent comparison is an actual bounded-arity predicate
network, with one wire connecting the comparator to a true pin. -/

namespace Mathproofs.MatrixExponent.Network

abbrev strictPorts (n : ℕ) : Bool → Type
  | false => (Bool × Fin n) ⊕ Unit
  | true => Fin 1

instance (n : ℕ) (b : Bool) : Fintype (strictPorts n b) := by
  cases b <;> unfold strictPorts <;> infer_instance

def strictLayout (n : ℕ) : (Σ b : Bool, strictPorts n b) ≃
    (Bool × Fin n) ⊕ (Unit × Bool) where
  toFun
    | ⟨false, .inl x⟩ => .inl x
    | ⟨false, .inr ()⟩ => .inr ((),false)
    | ⟨true, _⟩ => .inr ((),true)
  invFun
    | .inl x => ⟨false,.inl x⟩
    | .inr ((),false) => ⟨false,.inr ()⟩
    | .inr ((),true) => ⟨true,0⟩
  left_inv := by
    rintro ⟨b,p⟩
    cases b
    · rcases p with (p | ⟨⟩) <;> rfl
    · have hp : p = (0 : Fin 1) := Subsingleton.elim _ _
      subst p
      rfl
  right_inv := by
    rintro (x | ⟨⟨⟩,b⟩)
    · rfl
    · cases b <;> rfl

def strictPieces {R : Type*} [CommSemiring R] (n : ℕ) :
    (b : Bool) → Network R (strictPorts n b)
  | false => cmpWord false n
  | true => pin true

noncomputable def strictWord {R : Type*} [CommSemiring R] (n : ℕ) :
    Network R (Bool × Fin n) :=
  (parallel (strictPieces n)).glue (strictLayout n)

open Classical in
theorem eval_strictWord {R : Type*} [CommSemiring R] (n : ℕ)
    (u : Bool × Fin n → Bool) :
    (strictWord (R := R) n).eval u =
      if WordComparator.value n (fun i => u (false,i)) <
          WordComparator.value n (fun i => u (true,i)) then 1 else 0 := by
  rw [strictWord, eval_glue]
  let p : Unit → Bool := fun _ => true
  rw [Finset.sum_eq_single p]
  · rw [eval_parallel, Fintype.prod_bool]
    have h₁ : (fun q : strictPorts n true =>
        gluedExterior (strictLayout n) u p ⟨true,q⟩) = fun _ => true := rfl
    have h₂ : ∀ x, gluedExterior (strictLayout n) u p ⟨false,.inl x⟩ = u x :=
      fun _ => rfl
    have h₃ : gluedExterior (strictLayout n) u p ⟨false,.inr ()⟩ = true := rfl
    rw [h₁]
    simp only [strictPieces, eval_cmpWord_lt, eval_pin, ite_true, h₂, h₃, one_mul]
    by_cases h : WordComparator.value n (fun i => u (false,i)) <
          WordComparator.value n (fun i => u (true,i)) <;> simp [h]
  · intro v _ hv
    have h : v () = false := by
      by_contra hc
      apply hv
      funext x
      cases x
      cases he : v () <;> simp_all [p]
    rw [eval_parallel, Fintype.prod_bool]
    have hp : (fun q : strictPorts n true =>
        gluedExterior (strictLayout n) u v ⟨true,q⟩) = fun _ => false := by
      funext q
      change v () = false
      exact h
    rw [hp]
    simp [strictPieces, eval_pin]
  · simp

theorem volume_strictWord {R : Type*} [CommSemiring R] (n : ℕ) :
    (strictWord (R := R) n).volume = 3 + 18*n := by
  have h := volume_glue (parallel (strictPieces (R := R) n)) (strictLayout n)
  simp only [volume_parallel, Fintype.sum_bool, strictPieces, volume_cmpWord,
    volume_pin, Fintype.card_unit] at h
  change (strictWord (R := R) n).volume + 1 = _ at h
  omega

end Mathproofs.MatrixExponent.Network

namespace Mathproofs.MatrixExponent.Batcher

def AdjacentStrict {m : ℕ} (a : Fin m → ℕ) : Prop :=
  ∀ (j : ℕ) (h : j+1 < m),
    a ⟨j, Nat.lt_trans (Nat.lt_succ_self _) h⟩ < a ⟨j+1,h⟩

theorem adjacentStrict_iff_strictMono {m : ℕ} (a : Fin m → ℕ) :
    AdjacentStrict a ↔ StrictMono a := by
  constructor
  · intro adj i j hij
    have main : ∀ (t : ℕ) (ht : t < m), i.val < t → a i < a ⟨t,ht⟩ := by
      intro t
      induction t with
      | zero =>
        intro ht hi
        omega
      | succ t ih =>
        intro ht hi
        have ht' : t < m := by omega
        have hStep := adj t ht
        by_cases he : i.val = t
        · have eq : i = ⟨t,ht'⟩ := Fin.ext he
          simpa [eq] using hStep
        · exact lt_trans (ih ht' (by omega)) hStep
    exact main j.val j.isLt hij
  · intro h j hj
    exact h (by exact Nat.lt_succ_self j)

theorem adjacentStrict_iff_injective_of_monotone {m : ℕ} (a : Fin m → ℕ)
    (h : Monotone a) : AdjacentStrict a ↔ Function.Injective a := by
  rw [adjacentStrict_iff_strictMono]
  refine ⟨StrictMono.injective, ?_⟩
  intro hinj i j hij
  exact lt_of_le_of_ne (h hij.le) (fun he => (ne_of_lt hij) (hinj he))

end Mathproofs.MatrixExponent.Batcher

#print axioms Mathproofs.MatrixExponent.Network.eval_strictWord
#print axioms Mathproofs.MatrixExponent.Network.volume_strictWord
#print axioms Mathproofs.MatrixExponent.Batcher.adjacentStrict_iff_strictMono
#print axioms Mathproofs.MatrixExponent.Batcher.adjacentStrict_iff_injective_of_monotone

namespace Mathproofs.MatrixExponent.Batcher
open Network

/-- A bounded comparator either retains both wires or swaps them. -/
theorem comparator_perm {m : ℕ} (c : Comparator) (hc : Bounded m c)
    (x : ℕ → ℕ) : ∃ p : Equiv.Perm (Fin m),
      ∀ i : Fin m, c.run x i = x (p i) := by
  let l : Fin m := ⟨c.left, lt_trans hc.1 hc.2⟩
  let r : Fin m := ⟨c.right, hc.2⟩
  have hne : c.left ≠ c.right := ne_of_lt hc.1
  have test : ∀ (i : Fin m), (i = l ↔ i.val = c.left) ∧
      (i = r ↔ i.val = c.right) := fun i => ⟨Fin.ext_iff, Fin.ext_iff⟩
  cases hav : c.ascending <;> rcases le_total (x c.left) (x c.right) with h | h
  · refine ⟨Equiv.swap l r, ?_⟩
    intro i
    simp [Comparator.run, hav, Equiv.swap_apply_def, (test i).1, (test i).2,
      l, r, min_eq_left h, max_eq_right h]
    split_ifs <;> rfl
  · refine ⟨Equiv.refl _, ?_⟩
    intro i
    by_cases a : i.val = c.left
    · simp [Comparator.run, hav, a, max_eq_left h]
    · by_cases b : i.val = c.right
      · simp [Comparator.run, hav, b, hne.symm, min_eq_right h]
      · simp [Comparator.run, a, b]
  · refine ⟨Equiv.refl _, ?_⟩
    intro i
    by_cases a : i.val = c.left
    · simp [Comparator.run, hav, a, min_eq_left h]
    · by_cases b : i.val = c.right
      · simp [Comparator.run, hav, b, hne.symm, max_eq_right h]
      · simp [Comparator.run, a, b]
  · refine ⟨Equiv.swap l r, ?_⟩
    intro i
    simp [Comparator.run, hav, Equiv.swap_apply_def, (test i).1, (test i).2,
      l, r, min_eq_right h, max_eq_left h]
    split_ifs <;> rfl

theorem execute_injective_iff {m : ℕ} (cs : List Comparator)
    (hc : ∀ c ∈ cs, Bounded m c) (x : ℕ → ℕ) :
    Function.Injective (fun i : Fin m => execute cs x i) ↔
      Function.Injective (fun i : Fin m => x i) := by
  induction cs generalizing x with
  | nil => rfl
  | cons c cs ih =>
    obtain ⟨p,hp⟩ := comparator_perm c (hc c List.mem_cons_self) x
    have ht : ∀ d ∈ cs, Bounded m d := fun d hd => hc d (List.mem_cons_of_mem c hd)
    change Function.Injective (fun i : Fin m => execute cs (c.run x) i) ↔ _
    rw [ih ht]
    have eq : (fun i : Fin m => c.run x i) = (fun i : Fin m => x i) ∘ p :=
      funext hp
    rw [eq]
    refine ⟨?_,fun h => h.comp p.injective⟩
    intro h a b hab
    have he : p.symm a = p.symm b := h (by simpa [Function.comp_def] using hab)
    exact p.symm.injective he

theorem wiredSorting_adjacent_iff {w n : ℕ} (x : LayerBits (2^w) n) :
    AdjacentStrict (fun i : Fin (2^w) =>
      WordComparator.value n (runLevelBits (sortingLevels w true) x i)) ↔
        Function.Injective x := by
  let out := runLevelBits (sortingLevels w true) x
  have hw (i : Fin (2^w)) :
      WordComparator.value n (out i) = execute (sort w true) (layerValue x) i := by
    calc
      _ = layerValue out i := (layerValue_wire out i).symm
      _ = _ := congrFun (wiredSorting_values w n true x) i
  have heq : (fun i : Fin (2^w) => WordComparator.value n (out i)) =
      fun i : Fin (2^w) => execute (sort w true) (layerValue x) i := funext hw
  change AdjacentStrict (fun i : Fin (2^w) => WordComparator.value n (out i)) ↔ _
  rw [heq, adjacentStrict_iff_injective_of_monotone]
  · rw [execute_injective_iff _ (sort_bounded w true)]
    constructor
    · intro h i j hij
      apply h
      change layerValue x i = layerValue x j
      rw [layerValue_wire x i, layerValue_wire x j, hij]
    · intro h i j hij
      apply h
      apply WordComparator.value_injective n
      rwa [← layerValue_wire x i, ← layerValue_wire x j]
  · intro i j hij
    exact execute_sort_sorted w (layerValue x) i j hij j.isLt

end Mathproofs.MatrixExponent.Batcher

#print axioms Mathproofs.MatrixExponent.Batcher.comparator_perm
#print axioms Mathproofs.MatrixExponent.Batcher.execute_injective_iff
#print axioms Mathproofs.MatrixExponent.Batcher.wiredSorting_adjacent_iff

namespace Mathproofs.MatrixExponent.Network

abbrev terminalPorts (m n : ℕ) : Bool → Type
  | false => IndexedLayerPort m n
  | true => MidWire m n

instance (m n : ℕ) (b : Bool) : Fintype (terminalPorts m n b) := by
  cases b <;> unfold terminalPorts <;> infer_instance

def terminalLayout (m n : ℕ) : (Σ b : Bool, terminalPorts m n b) ≃
    MidWire m n ⊕ (MidWire m n × Bool) where
  toFun
    | ⟨false,false,j,i⟩ => .inl (j,i)
    | ⟨false,true,j,i⟩ => .inr ((j,i),false)
    | ⟨true,j,i⟩ => .inr ((j,i),true)
  invFun
    | .inl (j,i) => ⟨false,false,j,i⟩
    | .inr ((j,i),false) => ⟨false,true,j,i⟩
    | .inr ((j,i),true) => ⟨true,j,i⟩
  left_inv := by
    rintro ⟨b,p⟩
    cases b
    · rcases p with ⟨b,j,i⟩
      cases b <;> rfl
    · rcases p with ⟨j,i⟩
      rfl
  right_inv := by
    rintro (⟨j,i⟩ | ⟨⟨j,i⟩,b⟩)
    · rfl
    · cases b <;> rfl

def terminalPieces {R : Type*} {m n : ℕ}
    (G : Network R (IndexedLayerPort m n)) (P : Network R (MidWire m n)) :
    (b : Bool) → Network R (terminalPorts m n b)
  | false => G
  | true => P

/-- Plug a Boolean predicate into every output of a deterministic layer. -/
def terminal {R : Type*} {m n : ℕ}
    (G : Network R (IndexedLayerPort m n)) (P : Network R (MidWire m n)) :
    Network R (MidWire m n) :=
  (parallel (terminalPieces G P)).glue (terminalLayout m n)

theorem volume_terminal {R : Type*} {m n : ℕ}
    (G : Network R (IndexedLayerPort m n)) (P : Network R (MidWire m n)) :
    (terminal G P).volume + m*n = G.volume + P.volume := by
  have h := volume_glue (parallel (terminalPieces G P)) (terminalLayout m n)
  simp only [volume_parallel, Fintype.sum_bool, terminalPieces, Fintype.card_prod, Fintype.card_fin] at h
  change (terminal G P).volume + m*n = _ at h
  omega

open Classical in
theorem eval_terminal {R : Type*} [CommSemiring R] {m n : ℕ}
    (G : Network R (IndexedLayerPort m n)) (P : Network R (MidWire m n))
    (a : LayerBits m n) :
    (terminal G P).eval (fun j => a j.1 j.2) =
      ∑ u : MidWire m n → Bool, G.eval (layerBoundary a (fun j i => u (j,i))) * P.eval u := by
  rw [terminal, eval_glue]
  classical
  refine Finset.sum_equiv (Equiv.refl (MidWire m n → Bool)) (by simp) ?_
  intro u _
  simp only [Equiv.refl_apply]
  rw [eval_parallel, Fintype.prod_bool]
  have h0 : (fun p : IndexedLayerPort m n =>
      gluedExterior (terminalLayout m n) (fun j => a j.1 j.2) u ⟨false,p⟩) =
      layerBoundary a (fun j i => u (j,i)) := by
    funext p
    rcases p with ⟨d,j,i⟩
    cases d <;> rfl
  have h1 : (fun p : MidWire m n =>
      gluedExterior (terminalLayout m n) (fun j => a j.1 j.2) u ⟨true,p⟩) = u := rfl
  simp only [h0, h1, terminalPieces, mul_comm]

open Classical in
theorem eval_terminal_deterministic {R : Type*} [CommSemiring R] {m n : ℕ}
    (G : Network R (IndexedLayerPort m n)) (P : Network R (MidWire m n))
    (f : LayerBits m n → LayerBits m n)
    (hG : ∀ a b, G.eval (layerBoundary a b) = if b = f a then 1 else 0)
    (a : LayerBits m n) :
    (terminal G P).eval (fun j => a j.1 j.2) = P.eval (fun j => f a j.1 j.2) := by
  rw [eval_terminal]
  let p : MidWire m n → Bool := fun j => f a j.1 j.2
  rw [Finset.sum_eq_single p]
  · simp [p, hG]
  · intro u _ hu
    have he : (fun j i => u (j,i)) ≠ f a := by
      intro eq
      apply hu
      funext x
      exact congrFun (congrFun eq x.1) x.2
    simp [hG, he]
  · simp

end Mathproofs.MatrixExponent.Network

#print axioms Mathproofs.MatrixExponent.Network.volume_terminal
#print axioms Mathproofs.MatrixExponent.Network.eval_terminal
#print axioms Mathproofs.MatrixExponent.Network.eval_terminal_deterministic
