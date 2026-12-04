import Mathlib

/-!
Theorem 2.2 Part 1 / (a1): finite-slot semantics, volume arithmetic, wiring and substitution.
This module does not implement the sorting network or prove the Part 1 upper bound.
-/

noncomputable section

namespace Mathproofs.MatrixExponent

open scoped BigOperators

universe r e e' v i j u a v' i'

abbrev Slots (V : Type v) (arity : V → Fin 4) :=
  Σ x : V, Fin (arity x).val

/-- An internal wire has exactly two ends, and an exterior wire one named end.
The partition is an equivalence, so no slot is omitted or paired twice. -/
structure Network (R : Type r) (Exterior : Type e) where
  Vertex : Type v
  Internal : Type i
  vertexFintype : Fintype Vertex
  internalFintype : Fintype Internal
  arity : Vertex → Fin 4
  port : Slots Vertex arity ≃ Exterior ⊕ (Internal × Bool)
  table : ∀ x : Vertex, (Fin (arity x).val → Bool) → R

namespace Network

variable {R : Type r} {E : Type e} {E' : Type e'} {J : Type j}

instance vertexFintypeInst (G : Network.{r,e,v,i} R E) : Fintype G.Vertex :=
  G.vertexFintype

instance internalFintypeInst (G : Network.{r,e,v,i} R E) : Fintype G.Internal :=
  G.internalFintype

def slotValue (G : Network.{r,e,v,i} R E) (u : E → Bool)
    (b : G.Internal → Bool) (s : Slots G.Vertex G.arity) : Bool :=
  match G.port s with
  | .inl x => u x
  | .inr p => b p.1

def eval [CommSemiring R] (G : Network.{r,e,v,i} R E) (u : E → Bool) : R := by
  classical
  exact ∑ b : G.Internal → Bool, ∏ x : G.Vertex, G.table x (fun s => G.slotValue u b ⟨x,s⟩)

def size [Fintype E] (G : Network.{r,e,v,i} R E) : ℕ :=
  Fintype.card G.Vertex + Fintype.card E

def volume [Fintype E] (G : Network.{r,e,v,i} R E) : ℕ :=
  Fintype.card G.Vertex + Fintype.card G.Internal + Fintype.card E

theorem size_le_volume [Fintype E] (G : Network.{r,e,v,i} R E) :
    G.size ≤ G.volume := by
  unfold size volume
  omega

/-- The bookkeeping equivalence preserves each old wire end, and
reinterprets the two selected exterior ends as ends of one new wire. -/
def gluePorts (I : Type i) :
    ((E' ⊕ (J × Bool)) ⊕ (I × Bool)) ≃ E' ⊕ ((I ⊕ J) × Bool) where
  toFun
    | .inl (.inl x) => .inl x
    | .inl (.inr (w,t)) => .inr (.inr w,t)
    | .inr (w,t) => .inr (.inl w,t)
  invFun
    | .inl x => .inl (.inl x)
    | .inr (.inl w,t) => .inr (w,t)
    | .inr (.inr w,t) => .inl (.inr (w,t))
  left_inv := by
    intro p
    rcases p with p | ⟨w,t⟩
    · rcases p with x | ⟨w,t⟩ <;> rfl
    · rfl
  right_inv := by
    intro p
    rcases p with x | ⟨w,t⟩
    · rfl
    · rcases w with w | w <;> rfl

def glue [Fintype J] (G : Network.{r,e,v,i} R E)
    (layout : E ≃ E' ⊕ (J × Bool)) : Network R E' where
  Vertex := G.Vertex
  Internal := G.Internal ⊕ J
  vertexFintype := G.vertexFintype
  internalFintype := inferInstance
  arity := G.arity
  port := (G.port.trans (Equiv.sumCongr layout (Equiv.refl _))).trans (gluePorts _)
  table := G.table

/-- An old exterior assignment formed from the retained values and the
values of the wires being glued. The two old ends read the same bit. -/
def gluedExterior (layout : E ≃ E' ⊕ (J × Bool)) (u : E' → Bool)
    (b : J → Bool) (x : E) : Bool :=
  match layout x with
  | .inl y => u y
  | .inr p => b p.1

theorem card_slots [Fintype E] (G : Network.{r,e,v,i} R E) :
    (∑ x : G.Vertex, (G.arity x).val) =
      Fintype.card E + 2 * Fintype.card G.Internal := by
  classical
  simpa [Slots, Nat.mul_comm] using Fintype.card_congr G.port

theorem twice_volume_le_five_size [Fintype E] (G : Network.{r,e,v,i} R E) :
    2 * G.volume ≤ 5 * G.size := by
  classical
  have hcard := G.card_slots
  have hsum : (∑ x : G.Vertex, (G.arity x).val) ≤ 3 * Fintype.card G.Vertex := by
    calc
      (∑ x : G.Vertex, (G.arity x).val) ≤ ∑ _ : G.Vertex, 3 := by
        apply Finset.sum_le_sum
        intro x _
        have hx := (G.arity x).isLt
        omega
      _ = _ := by simp [Nat.mul_comm]
  unfold volume size
  omega

/-- Restrict the assignment to the newly glued wires and to the old wires. -/
def splitWireBits (I : Type i) (J : Type j) :
    (I ⊕ J → Bool) ≃ (J → Bool) × (I → Bool) where
  toFun b := (fun x => b (.inr x), fun x => b (.inl x))
  invFun p := Sum.elim p.2 p.1
  left_inv := by
    intro b
    funext x
    cases x <;> rfl
  right_inv := by
    rintro ⟨g,f⟩
    rfl

theorem eval_glue [CommSemiring R] [Fintype J]
    (G : Network.{r,e,v,i} R E) (layout : E ≃ E' ⊕ (J × Bool)) (u : E' → Bool) :
    (G.glue layout).eval u = (by classical exact ∑ b : J → Bool, G.eval (gluedExterior layout u b)) := by
  classical
  let F := fun p : (J → Bool) × (G.Internal → Bool) =>
    ∏ x : G.Vertex,
      G.table x (fun s => G.slotValue (gluedExterior layout u p.1) p.2 ⟨x,s⟩)
  calc
    (G.glue layout).eval u = ∑ p, F p := by
      unfold eval
      refine Finset.sum_equiv (splitWireBits G.Internal J) (by simp) ?_
      intro b _
      apply Finset.prod_congr rfl
      intro x _
      congr 1
      funext s
      have hp' : (G.glue layout).port ⟨x,s⟩ =
          gluePorts G.Internal ((Equiv.sumCongr layout (Equiv.refl (G.Internal × Bool))) (G.port ⟨x,s⟩)) := rfl
      unfold slotValue
      rw [hp']
      rcases hp : G.port ⟨x,s⟩ with x' | ⟨w,t⟩
      · rcases hl : layout x' with y | ⟨w,t⟩ <;>
          simp [Equiv.sumCongr_apply, gluePorts, gluedExterior, splitWireBits, hl]; rfl
      · simp [Equiv.sumCongr_apply, gluePorts, splitWireBits]; rfl
    _ = _ := by simp [F, eval, Fintype.sum_prod_type]

/-- Replacing the name of each exterior bit does not alter the network. -/
def relabel (G : Network.{r,e,v,i} R E) (label : E ≃ E') :
    Network.{r,e',v,i} R E' where
  Vertex := G.Vertex
  Internal := G.Internal
  vertexFintype := G.vertexFintype
  internalFintype := G.internalFintype
  arity := G.arity
  table := G.table
  port := G.port.trans (Equiv.sumCongr label (Equiv.refl _))

theorem eval_relabel [CommSemiring R] (G : Network.{r,e,v,i} R E)
    (label : E ≃ E') (u : E' → Bool) :
    (G.relabel label).eval u = G.eval (u ∘ label) := by
  classical
  unfold eval
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.prod_congr rfl
  intro x _
  congr 1
  funext s
  have hp' : (G.relabel label).port ⟨x,s⟩ =
      (Equiv.sumCongr label (Equiv.refl (G.Internal × Bool))) (G.port ⟨x,s⟩) := rfl
  unfold slotValue
  rw [hp']
  rcases hp : G.port ⟨x,s⟩ with p | ⟨w,t⟩ <;> simp [Equiv.sumCongr_apply]

theorem volume_glue [Fintype E] [Fintype E'] [Fintype J]
    (G : Network.{r,e,v,i} R E) (layout : E ≃ E' ⊕ (J × Bool)) :
    (G.glue layout).volume + Fintype.card J = G.volume := by
  classical
  have hc : Fintype.card E = Fintype.card E' + Fintype.card J * 2 := by
    simpa using Fintype.card_congr layout
  change (Fintype.card G.Vertex + Fintype.card (G.Internal ⊕ J) +
      Fintype.card E') + Fintype.card J =
      Fintype.card G.Vertex + Fintype.card G.Internal + Fintype.card E
  rw [Fintype.card_sum]
  omega

def sigmaPorts {X : Type u} (P : X → Type a) (I : X → Type i') :
    (Σ x, P x ⊕ (I x × Bool)) ≃ (Σ x, P x) ⊕ ((Σ x, I x) × Bool) where
  toFun
    | ⟨x, .inl p⟩ => .inl ⟨x,p⟩
    | ⟨x, .inr (w,t)⟩ => .inr (⟨x,w⟩,t)
  invFun
    | .inl ⟨x,p⟩ => ⟨x, .inl p⟩
    | .inr (⟨x,w⟩,t) => ⟨x, .inr (w,t)⟩
  left_inv := by
    rintro ⟨x,p⟩
    rcases p with p | ⟨w,t⟩ <;> rfl
  right_inv := by
    intro p
    rcases p with ⟨x,p⟩ | ⟨⟨x,w⟩,t⟩ <;> rfl

def parallel {X : Type u} [Fintype X] {P : X → Type a}
    (H : (x : X) → Network.{r,a,v',i'} R (P x)) :
      Network.{r,max u a,max u v',max u i'} R (Σ x, P x) where
  Vertex := Σ x, (H x).Vertex
  Internal := Σ x, (H x).Internal
  vertexFintype := inferInstance
  internalFintype := inferInstance
  arity y := (H y.1).arity y.2
  table y := (H y.1).table y.2
  port :=
    let regroup :
        Slots (Σ x, (H x).Vertex) (fun y => (H y.1).arity y.2) ≃
          (Σ x, Slots (H x).Vertex (H x).arity) :=
      { toFun := fun y => ⟨y.1.1, y.1.2, y.2⟩
        invFun := fun y => ⟨⟨y.1,y.2.1⟩, y.2.2⟩
        left_inv := by rintro ⟨⟨x,y⟩,s⟩; rfl
        right_inv := by rintro ⟨x,y,s⟩; rfl }
    (regroup.trans (Equiv.sigmaCongrRight (fun x => (H x).port))).trans
      (sigmaPorts P fun x => (H x).Internal)

def splitFamilyBits {X : Type u} (I : X → Type i') :
    ((Σ x, I x) → Bool) ≃ ((x : X) → I x → Bool) where
  toFun b x w := b ⟨x,w⟩
  invFun f z := f z.1 z.2
  left_inv := by intro b; funext x; cases x; rfl
  right_inv := by intro f; rfl

theorem eval_parallel [CommSemiring R] {X : Type u} [Fintype X] {P : X → Type a}
    (H : (x : X) → Network.{r,a,v',i'} R (P x)) (u : (Σ x, P x) → Bool) :
    (parallel H).eval u = ∏ x : X, (H x).eval (fun p => u ⟨x,p⟩) := by
  classical
  let term := fun (x : X) (b : (H x).Internal → Bool) =>
    ∏ y : (H x).Vertex,
      (H x).table y (fun s => (H x).slotValue (fun p => u ⟨x,p⟩) b ⟨y,s⟩)
  calc
    (parallel H).eval u =
        ∑ b : ((x : X) → (H x).Internal → Bool), ∏ x : X, term x (b x) := by
      unfold eval
      refine Finset.sum_equiv (splitFamilyBits fun x => (H x).Internal) (by simp) ?_
      intro b _
      change (∏ z : Σ x, (H x).Vertex,
          (H z.1).table z.2 (fun s => (parallel H).slotValue u b ⟨z,s⟩)) =
        ∏ x : X, term x (fun w => b ⟨x,w⟩)
      rw [Fintype.prod_sigma]
      apply Finset.prod_congr rfl
      intro x _
      apply Finset.prod_congr rfl
      intro y _
      congr 1
      funext s
      have hp' : (parallel H).port ⟨⟨x,y⟩,s⟩ =
          sigmaPorts P (fun x => (H x).Internal) ⟨x, (H x).port ⟨y,s⟩⟩ := rfl
      unfold slotValue
      rw [hp']
      rcases hp : (H x).port ⟨y,s⟩ with p | ⟨w,t⟩ <;> simp [sigmaPorts]
    _ = _ := (Fintype.prod_sum term).symm

/-- Replace each vertex by a network exposing exactly its old local slots,
then reconnect those exposed slots along the original wire partition. -/
def substitute (G : Network.{r,e,v,i} R E)
    (H : (x : G.Vertex) → Network.{r,0,v',i'} R (Fin (G.arity x).val)) :
    Network R E :=
  (parallel H).glue G.port

theorem eval_substitute [CommSemiring R] (G : Network.{r,e,v,i} R E)
    (H : (x : G.Vertex) → Network.{r,0,v',i'} R (Fin (G.arity x).val))
    (h : ∀ x b, (H x).eval b = G.table x b) (u : E → Bool) :
    (substitute G H).eval u = G.eval u := by
  classical
  unfold substitute
  rw [eval_glue]
  conv_rhs => unfold eval
  apply Finset.sum_congr rfl
  intro b _
  rw [eval_parallel]
  apply Finset.prod_congr rfl
  intro x _
  rw [h x]
  congr 1
  funext s
  cases hp : G.port ⟨x,s⟩ <;> simp [gluedExterior, slotValue, hp]

namespace Regression

def oneWireBits : (Unit → Bool) ≃ Bool where
  toFun h := h ()
  invFun b _ := b
  left_inv := by intro h; funext u; cases u; rfl
  right_inv := by intro b; rfl

def noWireBits : (Empty → Bool) ≃ Unit where
  toFun _ := ()
  invFun _ e := nomatch e
  left_inv := by intro h; funext e; cases e
  right_inv := by intro u; cases u; rfl

def singleBinary (f : (Fin 2 → Bool) → R) : Network.{r,0,0,0} R (Fin 2) where
  Vertex := Unit
  Internal := Empty
  vertexFintype := inferInstance
  internalFintype := inferInstance
  arity _ := 2
  table _ := f
  port :=
    { toFun := fun s => .inl s.2
      invFun
        | .inl s => ⟨(),s⟩
        | .inr (e,_) => nomatch e
      left_inv := by rintro ⟨u,s⟩; cases u; rfl
      right_inv := by
        rintro (s | ⟨e,t⟩)
        · rfl
        · cases e }

theorem eval_singleBinary [CommSemiring R] (f : (Fin 2 → Bool) → R) (u : Fin 2 → Bool) :
    (singleBinary f).eval u = f u := by
  classical
  calc
    (singleBinary f).eval u = ∑ _ : Unit, f u := by
      unfold eval
      refine Fintype.sum_equiv noWireBits _ _ ?_
      intro b
      change (∏ x : Unit, f (fun s => (singleBinary f).slotValue u b ⟨x,s⟩)) = f u
      rw [Fintype.prod_unique]
      rfl
    _ = _ := by simp

def tie : Fin 2 ≃ Empty ⊕ (Unit × Bool) where
  toFun s := .inr ((), decide (s = 1))
  invFun
    | .inl e => nomatch e
    | .inr (_, b) => if b then 1 else 0
  left_inv := by intro s; fin_cases s <;> rfl
  right_inv := by
    rintro (e | ⟨u,b⟩)
    · cases e
    · cases u; cases b <;> rfl

/-- Two accepting internal assignments cancel in characteristic two.
This check is the reason to require unique completion for Boolean gates. -/
example (u : Empty → Bool) :
    ((singleBinary (fun _ => (1 : ZMod 2))).glue tie).eval u = 0 := by
  classical
  rw [eval_glue]
  simp only [eval_singleBinary]
  trans (∑ _ : Bool, (1 : ZMod 2))
  · exact Finset.sum_equiv oneWireBits (by simp) (by intros; rfl)
  · rw [Fintype.sum_bool]
    decide

/-- If exactly the false internal bit accepts, its contraction is one. -/
example (u : Empty → Bool) :
    ((singleBinary (fun f => if f 0 then (0 : ZMod 2) else 1)).glue tie).eval u = 1 := by
  classical
  rw [eval_glue]
  simp only [eval_singleBinary]
  trans (∑ t : Bool, if t then (0 : ZMod 2) else 1)
  · refine Finset.sum_equiv oneWireBits (by simp) ?_
    intro b _
    rfl
  · rw [Fintype.sum_bool]
    decide

example (u : Fin 2 → Bool) :
    ((singleBinary (fun f => if f 0 = f 1 then (1 : ZMod 2) else 0)).relabel
      (Equiv.swap 0 1)).eval u =
      (if u 1 = u 0 then (1 : ZMod 2) else 0) := by
  classical
  rw [eval_relabel, eval_singleBinary]
  simp

/-- A disjoint pair of binary vertices, one already wired internally. -/
def oldPorts : (Σ _ : Bool, Fin 2) ≃ Fin 2 ⊕ (Unit × Bool) where
  toFun s := if s.1 then .inr ((), decide (s.2 = 1)) else .inl s.2
  invFun
    | .inl s => ⟨false, s⟩
    | .inr (_, b) => ⟨true, if b then 1 else 0⟩
  left_inv := by
    rintro ⟨b,s⟩
    cases b <;> fin_cases s <;> rfl
  right_inv := by
    rintro (s | ⟨z,b⟩)
    · rfl
    · cases z; cases b <;> rfl

def alreadyWired : Network.{0,0,0,0} (ZMod 2) (Fin 2) where
  Vertex := Bool
  Internal := Unit
  vertexFintype := inferInstance
  internalFintype := inferInstance
  arity := fun _ => 2
  port := oldPorts
  table x b :=
    if x then (if b ⟨0, by decide⟩ then 0 else 1) else (if b ⟨0, by decide⟩ then 1 else 0)

theorem eval_alreadyWired (u : Fin 2 → Bool) :
    alreadyWired.eval u = if u 0 then 1 else 0 := by
  classical
  unfold eval
  trans (∑ t : Bool, if t then (0 : ZMod 2) else (if u 0 then 1 else 0))
  · refine Finset.sum_equiv oneWireBits (by simp) ?_
    intro b _
    change (∏ x : Bool, alreadyWired.table x (fun s => alreadyWired.slotValue u b ⟨x,s⟩)) = _
    rw [Fintype.prod_bool]
    change (if b () then (0 : ZMod 2) else 1) * (if u 0 then 1 else 0) =
      if b () then 0 else (if u 0 then 1 else 0)
    cases b () <;> simp
  · rw [Fintype.sum_bool]
    simp

/-- The old wire must be false while the newly glued wire must be true.
If gluing accidentally merged them there would be no accepting assignment. -/
example (u : Empty → Bool) : (alreadyWired.glue tie).eval u = 1 := by
  classical
  rw [eval_glue]
  simp only [eval_alreadyWired]
  trans (∑ t : Bool, if t then (1 : ZMod 2) else 0)
  · refine Finset.sum_equiv oneWireBits (by simp) ?_
    intro b _
    rfl
  · rw [Fintype.sum_bool]
    decide

end Regression

/-- A single table of any permitted arity, with no internal wires. -/
def singleGate (k : Fin 4) (f : (Fin k.val → Bool) → R) :
    Network.{r,0,0,0} R (Fin k.val) where
  Vertex := Unit
  Internal := Empty
  vertexFintype := inferInstance
  internalFintype := inferInstance
  arity _ := k
  table _ := f
  port :=
    { toFun := fun s => .inl s.2
      invFun
        | .inl s => ⟨(),s⟩
        | .inr (e,_) => nomatch e
      left_inv := by rintro ⟨u,s⟩; cases u; rfl
      right_inv := by
        rintro (s | ⟨e,t⟩)
        · rfl
        · cases e }

theorem eval_singleGate [CommSemiring R] (k : Fin 4)
    (f : (Fin k.val → Bool) → R) (u : Fin k.val → Bool) :
    (singleGate k f).eval u = f u := by
  classical
  calc
    (singleGate k f).eval u = ∑ _ : Unit, f u := by
      unfold eval
      refine Fintype.sum_equiv Regression.noWireBits _ _ ?_
      intro b
      change (∏ x : Unit, f (fun s => (singleGate k f).slotValue u b ⟨x,s⟩)) = f u
      rw [Fintype.prod_unique]
      rfl
    _ = _ := by simp

theorem volume_singleGate (k : Fin 4) (f : (Fin k.val → Bool) → R) :
    (singleGate k f).volume = 1 + k.val := by
  change Fintype.card Unit + Fintype.card Empty + Fintype.card (Fin k.val) = _
  simp

/-- Port 0 is input; ports 1 and 2 both copy it. -/
def splitter [CommSemiring R] : Network.{r,0,0,0} R (Fin 3) :=
  singleGate (R := R) 3 (fun (u : Fin 3 → Bool) => if u 1 = u 0 ∧ u 2 = u 0 then 1 else 0)

theorem eval_splitter [CommSemiring R] (u : Fin 3 → Bool) :
    (splitter (R := R)).eval u = if u 1 = u 0 ∧ u 2 = u 0 then 1 else 0 := by
  unfold splitter
  rw [eval_singleGate]

theorem volume_splitter [CommSemiring R] : (splitter (R := R)).volume = 4 := by
  unfold splitter
  rw [volume_singleGate]
  rfl

/-- A one-slot table accepting just the chosen bit. -/
def pin [CommSemiring R] (v : Bool) : Network.{r,0,0,0} R (Fin 1) :=
  singleGate (R := R) 1 (fun (u : Fin 1 → Bool) => if u 0 = v then 1 else 0)

theorem eval_pin [CommSemiring R] (v : Bool) (u : Fin 1 → Bool) :
    (pin (R := R) v).eval u = if u 0 = v then 1 else 0 := by
  unfold pin
  rw [eval_singleGate]

theorem volume_pin [CommSemiring R] (v : Bool) : (pin (R := R) v).volume = 2 := by
  unfold pin
  rw [volume_singleGate]
  rfl

/-- Pinning one splitter output forces both other bits to the pinned value.
This proves the absence of a multiplicity factor over any coefficient semiring. -/
theorem splitter_pin_contract [CommSemiring R] (a b v : Bool) :
    (∑ t : Bool, ((if t = a ∧ b = a then 1 else 0) : R) *
      (if t = v then 1 else 0)) = if v = a ∧ b = a then 1 else 0 := by
  cases v <;> simp


/-- The two-slot NOT table, with output in slot 1. -/
def notGate [CommSemiring R] : Network.{r,0,0,0} R (Fin 2) :=
  singleGate (R := R) 2 (fun (u : Fin 2 → Bool) => if u 1 = !u 0 then 1 else 0)

theorem eval_notGate [CommSemiring R] (u : Fin 2 → Bool) :
    (notGate (R := R)).eval u = if u 1 = !u 0 then 1 else 0 := by
  unfold notGate
  rw [eval_singleGate]

/-- A ternary table with output in slot 2, specialized below to AND and OR. -/
def binaryGate [CommSemiring R] (g : Bool → Bool → Bool) : Network.{r,0,0,0} R (Fin 3) :=
  singleGate (R := R) 3 (fun (u : Fin 3 → Bool) => if u 2 = g (u 0) (u 1) then 1 else 0)

theorem eval_binaryGate [CommSemiring R] (g : Bool → Bool → Bool) (u : Fin 3 → Bool) :
    (binaryGate (R := R) g).eval u = if u 2 = g (u 0) (u 1) then 1 else 0 := by
  unfold binaryGate
  rw [eval_singleGate]

theorem volume_binaryGate [CommSemiring R] (g : Bool → Bool → Bool) :
    (binaryGate (R := R) g).volume = 4 := by
  unfold binaryGate
  rw [volume_singleGate]
  rfl

#print axioms eval_binaryGate
#print axioms eval_notGate

#print axioms eval_singleGate
#print axioms eval_splitter
#print axioms splitter_pin_contract


/-- Wire two splitters so that the second takes one output of the first.
The retained ports are the input followed by three copies. -/
def fork3Layout : (Σ _ : Bool, Fin 3) ≃ Fin 4 ⊕ (Unit × Bool) where
  toFun
    | ⟨false,i⟩ => ![Sum.inl 0, Sum.inl 1, Sum.inr ((),false)] i
    | ⟨true,i⟩ => ![Sum.inr ((),true), Sum.inl 2, Sum.inl 3] i
  invFun
    | .inl i => ![(⟨false,0⟩ : Σ _ : Bool, Fin 3), ⟨false,1⟩, ⟨true,1⟩, ⟨true,2⟩] i
    | .inr ((),false) => ⟨false,2⟩
    | .inr ((),true) => ⟨true,0⟩
  left_inv := by
    rintro ⟨b,i⟩
    cases b <;> fin_cases i <;> rfl
  right_inv := by
    rintro (i | ⟨v,b⟩)
    · fin_cases i <;> rfl
    · cases v; cases b <;> rfl

def fork3 [CommSemiring R] : Network.{r,0,0,0} R (Fin 4) :=
  (parallel (fun _ : Bool => splitter (R := R))).glue fork3Layout

theorem eval_fork3 [CommSemiring R] (u : Fin 4 → Bool) :
    (fork3 (R := R)).eval u =
      if u 1 = u 0 ∧ u 2 = u 0 ∧ u 3 = u 0 then 1 else 0 := by
  classical
  unfold fork3
  rw [eval_glue]
  simp only [eval_parallel, eval_splitter]
  let g (t : Bool) : R :=
    (if u 2 = t ∧ u 3 = t then 1 else 0) * (if u 1 = u 0 ∧ t = u 0 then 1 else 0)
  trans (∑ t : Bool, g t)
  · refine Finset.sum_equiv Regression.oneWireBits (by simp) ?_
    intro b _
    rw [Fintype.prod_bool]
    rfl
  · rw [Fintype.sum_bool]
    cases h : u 0 <;> cases h₁ : u 1 <;> simp [g, h, h₁]

theorem volume_fork3 [CommSemiring R] : (fork3 (R := R)).volume = 7 := by
  change Fintype.card (Σ _ : Bool, Unit) +
    Fintype.card ((Σ _ : Bool, Empty) ⊕ Unit) + Fintype.card (Fin 4) = 7
  simp

theorem fork3_full_assignment (u : Fin 4 → Bool) (t : Bool) :
    (u 2 = t ∧ u 3 = t) ∧ (u 1 = u 0 ∧ t = u 0) ↔
      t = u 0 ∧ u 1 = u 0 ∧ u 2 = u 0 ∧ u 3 = u 0 := by
  constructor
  · rintro ⟨⟨h₂,h₃⟩,h₁,rfl⟩
    exact ⟨rfl,h₁,h₂,h₃⟩
  · rintro ⟨rfl,h₁,h₂,h₃⟩
    exact ⟨⟨h₂,h₃⟩,h₁,rfl⟩

#print axioms fork3_full_assignment
#print axioms eval_fork3
#print axioms volume_fork3

/-- Ports for the splitter chain: input, one tap per vertex, and final output. -/
abbrev ChainPort (n : ℕ) := Option (Fin (n + 1)) ⊕ Unit

def chainLayout (n : ℕ) :
    (Σ _ : Fin (n + 1), Fin 3) ≃ ChainPort n ⊕ (Fin n × Bool) where
  toFun
    | ⟨v, s⟩ =>
      if s = 0 then
        if h : v.val = 0 then .inl (.inl none)
        else .inr (⟨v.val - 1, by omega⟩, true)
      else if s = 1 then .inl (.inl (some v))
      else
        if h : v.val < n then .inr (⟨v.val, h⟩, false)
        else .inl (.inr ())
  invFun
    | .inl (.inl none) => ⟨0, 0⟩
    | .inl (.inl (some v)) => ⟨v, 1⟩
    | .inl (.inr ()) => ⟨⟨n, by omega⟩, 2⟩
    | .inr (i, false) => ⟨i.castSucc, 2⟩
    | .inr (i, true) => ⟨i.succ, 0⟩
  left_inv := by
    rintro ⟨v, s⟩
    have hs : s = 0 ∨ s = 1 ∨ s = 2 := by fin_cases s <;> decide
    rcases hs with rfl | rfl | rfl
    · by_cases h : v.val = 0
      · have hz : v = 0 := Fin.ext h
        subst v
        rfl
      · have hv : (⟨v.val - 1, by omega⟩ : Fin n).succ = v := by
          apply Fin.ext
          simp only [Fin.val_succ]
          omega
        simp [h, hv]
    · rfl
    · by_cases h : v.val < n
      · simp [h]
      · have hv : (⟨n, by omega⟩ : Fin (n + 1)) = v := by
          apply Fin.ext
          change n = v.val
          omega
        simp [h, hv]
  right_inv := by
    rintro ((v | ⟨⟩) | ⟨i, f⟩)
    · cases v <;> rfl
    · simp
    · cases f
      · simp
      · simp

/-- n+1 splitter vertices, n internal connections, and n+3 exterior wires. -/
abbrev chain [CommSemiring R] (n : ℕ) : Network.{r,0,0,0} R (ChainPort n) where
  Vertex := Fin (n + 1)
  Internal := Fin n
  vertexFintype := inferInstance
  internalFintype := inferInstance
  arity := fun _ => 3
  port := chainLayout n
  table := fun _ (u : Fin 3 → Bool) => if u 1 = u 0 ∧ u 2 = u 0 then 1 else 0

theorem volume_chain [CommSemiring R] (n : ℕ) : (chain (R := R) n).volume = 3*n+4 := by
  change Fintype.card (Fin (n+1)) + Fintype.card (Fin n) +
    Fintype.card (Option (Fin (n+1)) ⊕ Unit) = _
  simp
  omega

#print axioms chainLayout
#print axioms volume_chain

abbrev ChainInput {n : ℕ} [CommSemiring R] (u : ChainPort n → Bool)
    (b : Fin n → Bool) (v : Fin (n+1)) :=
  (chain (R := R) n).slotValue u b ⟨v,(0 : Fin 3)⟩

abbrev ChainOutput {n : ℕ} [CommSemiring R] (u : ChainPort n → Bool)
    (b : Fin n → Bool) (v : Fin (n+1)) :=
  (chain (R := R) n).slotValue u b ⟨v,(2 : Fin 3)⟩

theorem chain_input_zero {n : ℕ} [CommSemiring R] (u : ChainPort n → Bool) (b : Fin n → Bool) :
    ChainInput (R := R) u b 0 = u (.inl none) := by
  rfl

theorem chain_input_succ {n : ℕ} [CommSemiring R] (u : ChainPort n → Bool) (b : Fin n → Bool)
    (i : Fin n) :
    ChainInput (R := R) u b i.succ = b i := by
  have h := (chainLayout n).apply_symm_apply (.inr (i,true))
  change (chainLayout n) ⟨i.succ,0⟩ = _ at h
  change (match (chainLayout n) ⟨i.succ,0⟩ with
    | .inl x => u x
    | .inr p => b p.1) = _
  rw [h]

theorem chain_output_cast {n : ℕ} [CommSemiring R] (u : ChainPort n → Bool) (b : Fin n → Bool)
    (i : Fin n) :
    ChainOutput (R := R) u b i.castSucc = b i := by
  have h := (chainLayout n).apply_symm_apply (.inr (i,false))
  change (chainLayout n) ⟨i.castSucc,2⟩ = _ at h
  have hp : (chain (R := R) n).port ⟨i.castSucc,(2 : Fin 3)⟩ = _ := h
  unfold ChainOutput slotValue
  rw [hp]

theorem chain_output_last {n : ℕ} [CommSemiring R] (u : ChainPort n → Bool) (b : Fin n → Bool) :
    ChainOutput (R := R) u b (Fin.last n) = u (.inr ()) := by
  have h := (chainLayout n).apply_symm_apply (.inl (.inr ()))
  change (chainLayout n) ⟨Fin.last n,2⟩ = _ at h
  have hp : (chain (R := R) n).port ⟨Fin.last n,(2 : Fin 3)⟩ = _ := h
  unfold ChainOutput slotValue
  rw [hp]

theorem chain_tap {n : ℕ} [CommSemiring R] (u : ChainPort n → Bool) (b : Fin n → Bool)
    (v : Fin (n+1)) :
    (chain (R := R) n).slotValue u b ⟨v,(1 : Fin 3)⟩ = u (.inl (some v)) := by
  rfl

theorem chain_assignment {n : ℕ} [CommSemiring R] (u : ChainPort n → Bool) (b : Fin n → Bool) :
    (∀ v, u (.inl (some v)) = ChainInput (R := R) u b v ∧
      ChainOutput (R := R) u b v = ChainInput (R := R) u b v) ↔
    (∀ i, b i = u (.inl none)) ∧
      (∀ v, u (.inl (some v)) = u (.inl none)) ∧ u (.inr ()) = u (.inl none) := by
  constructor
  · intro h
    have propagate : ∀ t (ht : t < n+1), ChainInput (R := R) u b ⟨t,ht⟩ = u (.inl none) := by
      intro t
      induction t with
      | zero =>
          intro ht
          exact chain_input_zero (R := R) u b
      | succ t ih =>
          intro ht
          have hi : t < n := by omega
          let i : Fin n := ⟨t,hi⟩
          calc
            ChainInput (R := R) u b ⟨t+1,ht⟩ = b i := chain_input_succ (R := R) u b i
            _ = ChainOutput (R := R) u b i.castSucc := (chain_output_cast (R := R) u b i).symm
            _ = ChainInput (R := R) u b i.castSucc := (h i.castSucc).2
            _ = u (.inl none) := ih (by omega)
    refine ⟨?_, ?_, ?_⟩
    · intro i
      rw [← chain_input_succ (R := R) u b i]
      exact propagate i.succ.val i.succ.isLt
    · intro v
      exact (h v).1.trans (propagate v.val v.isLt)
    · rw [← chain_output_last (R := R) u b]
      exact (h (Fin.last n)).2.trans (propagate n (by omega))
  · rintro ⟨hb, ht, hl⟩ v
    have hinput : ChainInput (R := R) u b v = u (.inl none) := by
      refine Fin.cases ?_ (fun i => ?_) v
      · exact chain_input_zero (R := R) u b
      · rw [chain_input_succ, hb]
    have houtput : ChainOutput (R := R) u b v = u (.inl none) := by
      refine Fin.lastCases ?_ (fun i => ?_) v
      · rw [chain_output_last, hl]
      · rw [chain_output_cast, hb]
    exact ⟨(ht v).trans hinput.symm, houtput.trans hinput.symm⟩

theorem eval_chain [CommSemiring R] (n : ℕ) (u : ChainPort n → Bool) :
    (chain (R := R) n).eval u =
      if (∀ v : Fin (n+1), u (.inl (some v)) = u (.inl none)) ∧
        u (.inr ()) = u (.inl none) then 1 else 0 := by
  classical
  let hit := (∀ v : Fin (n+1), u (.inl (some v)) = u (.inl none)) ∧
    u (.inr ()) = u (.inl none)
  let b₀ : Fin n → Bool := fun _ => u (.inl none)
  let localGood (b : Fin n → Bool) (v : Fin (n+1)) :=
    u (.inl (some v)) = ChainInput (R := R) u b v ∧
      ChainOutput (R := R) u b v = ChainInput (R := R) u b v
  have hw (b : Fin n → Bool) :
      (∏ v : Fin (n+1), (if localGood b v then 1 else 0 : R)) =
        if b = b₀ ∧ hit then 1 else 0 := by
    have ha : (∀ v, localGood b v) ↔ b = b₀ ∧ hit := by
      rw [show (∀ v, localGood b v) ↔ ((∀ i, b i = u (.inl none)) ∧ hit) from
        chain_assignment (R := R) u b]
      simp only [b₀, funext_iff]
    by_cases h : ∀ v, localGood b v
    · rw [ite_eq_left (ha.mp h)]
      simp only [h, ite_true, Finset.prod_const_one]
    · obtain ⟨v,hv⟩ := not_forall.mp h
      rw [ite_eq_right (fun hd => h (ha.mpr hd)), Finset.prod_eq_zero (Finset.mem_univ v)]
      simp [hv]
  have hf (b : Fin n → Bool) (v : Fin (n+1)) :
      (chain (R := R) n).table v (fun s => (chain (R := R) n).slotValue u b ⟨v,s⟩) =
        if localGood b v then 1 else 0 := by
    change (if (chain (R := R) n).slotValue u b ⟨v,(1 : Fin 3)⟩ =
      ChainInput (R := R) u b v ∧ ChainOutput (R := R) u b v = ChainInput (R := R) u b v
      then 1 else 0 : R) = _
    rw [chain_tap]
  change (chain (R := R) n).eval u = (if hit then 1 else 0)
  calc
    (chain (R := R) n).eval u =
      ∑ b : Fin n → Bool, (if b = b₀ ∧ hit then 1 else 0 : R) := by
      unfold eval
      refine Finset.sum_equiv (Equiv.refl (Fin n → Bool)) (by simp) ?_
      intro b _
      trans (∏ v : Fin (n+1), (if localGood b v then 1 else 0 : R))
      · apply Finset.prod_congr rfl
        intro v _
        exact hf b v
      · exact hw b
    _ = _ := by
      by_cases hh : hit <;> simp [hh]

#print axioms chain_assignment
#print axioms eval_chain

end Network

#print axioms Network.twice_volume_le_five_size
#print axioms Network.eval_glue
#print axioms Network.eval_relabel
#print axioms Network.eval_parallel
#print axioms Network.volume_glue
#print axioms Network.eval_substitute

end Mathproofs.MatrixExponent

