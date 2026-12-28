import MathProofs.HasseJump.AnnotationLayers

/-! # Joining exposed slots in an annotated expression

Tag the children before taking their disjoint union. Read outgoing and
incoming slots in the old colours, insert selected arcs and clear the
slots they use. A matrix entry with a missing endpoint consumes no slot.
-/

namespace HasseJump.Clique.Verifier

variable {V W K : Type}

/-- Base label, incoming slot, outgoing slot. -/
abbrev Ports (K : Type) := K × Bool × Bool

def slot (out : Bool) (i : Ports K) := if out then i.2.2 else i.2.1

def Capacity (s : State (Ports K)) : Prop :=
  ∀ k out, ¬ s.1.2.1 (fun i => i.1 = k ∧ slot out i = true)

def Closed (s : State (Ports K)) : Prop :=
  ∀ out, ¬ s.1.1 (fun i => slot out i = true)

theorem capacity_iff (g : Graph V (Ports K)) :
    Capacity (machine.view g) ↔ ∀ out x y, (g.color x).1 = (g.color y).1 →
      slot out (g.color x) = true → slot out (g.color y) = true → x = y := by
  constructor
  · intro h out x y same hx hy
    by_contra ne
    exact h (g.color y).1 out ⟨x,y,ne,⟨same,hx⟩,⟨rfl,hy⟩⟩
  · rintro h k out ⟨x,y,ne,⟨a,hx⟩,⟨b,hy⟩⟩
    exact ne (h out x y (a.trans b.symm) hx hy)

theorem closed_iff (g : Graph V (Ports K)) :
    Closed (machine.view g) ↔ ∀ out x, slot out (g.color x) = false := by
  constructor
  · exact fun h out x => Bool.eq_false_iff.mpr (fun e => h out ⟨x,e⟩)
  · rintro h out ⟨x,hx⟩
    exact Bool.eq_false_iff.mp (h out x) hx

variable (p q : K → K → Prop)

/-- The tag is false on the left and true on the right. -/
def pairing (b : Bool) (i j : Bool × Ports K) : Prop :=
  b = true ∧ i.2.2.2 = true ∧ j.2.2.1 = true ∧
    match i.1, j.1 with
    | false, true => p i.2.1 j.2.1
    | true, false => q i.2.1 j.2.1
    | _, _ => False

noncomputable def consume (occ : (Bool × Ports K → Prop) → Prop) (i : Bool × Ports K) :
    Ports K := by
  classical
  exact (i.2.1, i.2.2.1 && decide (¬ occ (fun j => pairing p q true j i)),
    i.2.2.2 && decide (¬ occ (fun j => pairing p q true i j)))

theorem consume_iff (occ : (Bool × Ports K → Prop) → Prop) (i : Bool × Ports K) (out : Bool) :
    slot out (consume p q occ i) = true ↔ slot out i.2 = true ∧
      ¬ occ (fun j => if out then pairing p q true i j else pairing p q true j i) := by
  cases out <;> simp [slot,consume]

def Graph.tagged (g : Graph V (Ports K)) (h : Graph W (Ports K)) :
    Graph (V ⊕ W) (Bool × Ports K) :=
  (g.rewrite (fun i => (false,i)) (fun _ _ _ => False)).join
    (h.rewrite (fun i => (true,i)) (fun _ _ _ => False))

noncomputable def Graph.splice (g : Graph V (Ports K)) (h : Graph W (Ports K)) :
    Graph (V ⊕ W) (Ports K) :=
  (g.tagged h).rewrite (consume p q (fun f => ∃ x, f ((g.tagged h).color x))) (pairing p q)

noncomputable def splice (s t : State (Ports K)) : State (Ports K) :=
  let u := machine.merge
    (machine.update (fun i => (false,i)) (fun _ _ _ => False) s)
    (machine.update (fun i => (true,i)) (fun _ _ _ => False) t)
  machine.update (consume p q u.1.1) (pairing p q) u

theorem splice_ok (g : Graph V (Ports K)) (h : Graph W (Ports K)) :
    machine.view (Graph.splice p q g h) = splice p q (machine.view g) (machine.view h) := by
  change machine.view ((g.tagged h).rewrite
    (consume p q (machine.view (g.tagged h)).1.1) (pairing p q)) = _
  simp only [splice,Graph.tagged,machine.join_ok,machine.rewrite_ok]

theorem splice_right (g : Graph V (Ports K)) (h : Graph W (Ports K)) (b : Bool) (x : V) (y : W) :
    (Graph.splice p q g h).edge b (.inl x) (.inr y) ↔ b = true ∧
      (g.color x).2.2 = true ∧ (h.color y).2.1 = true ∧ p (g.color x).1 (h.color y).1 :=
  ⟨fun e => Or.elim e False.elim id, Or.inr⟩

theorem splice_left (g : Graph V (Ports K)) (h : Graph W (Ports K)) (b : Bool) (x : V) (y : W) :
    (Graph.splice p q g h).edge b (.inr y) (.inl x) ↔ b = true ∧
      (h.color y).2.2 = true ∧ (g.color x).2.1 = true ∧ q (h.color y).1 (g.color x).1 :=
  ⟨fun e => Or.elim e False.elim id, Or.inr⟩

/-- Test both endpoints before consuming any slots. -/
def Supported (m : K → K → Prop) (s t : State (Ports K)) : Prop :=
  ∀ i j, m i j → s.1.1 (fun c => c.1 = i ∧ c.2.2 = true) ∧
    t.1.1 (fun c => c.1 = j ∧ c.2.1 = true)

def Guard (s t : State (Ports K)) : Prop := Supported p s t ∧ Supported q t s

def Fills (g : Graph V (Ports K)) (h : Graph W (Ports K))
    (a : Bool → V → W → Prop) (i j : K) (z : V × W) : Prop :=
  (g.color z.1).1 = i ∧ (h.color z.2).1 = j ∧ a true z.1 z.2

section
variable (m : K → K → Prop) (g : Graph V (Ports K)) (h : Graph W (Ports K))
    (a : Bool → V → W → Prop)
    (spec : ∀ b x y, a b x y ↔ b = true ∧ (g.color x).2.2 = true ∧
      (h.color y).2.1 = true ∧ m (g.color x).1 (h.color y).1)

include spec in
private theorem supported_iff :
    Supported m (machine.view g) (machine.view h) ↔ ∀ i j, m i j ↔ ∃ z, Fills g h a i j z := by
  constructor
  · intro ok i j
    constructor
    · intro e
      obtain ⟨⟨x,hx,ox⟩,⟨y,hy,iy⟩⟩ := ok i j e
      refine ⟨(x,y),hx,hy,(spec true x y).mpr ⟨rfl,ox,iy,?_⟩⟩
      exact Eq.mpr (congrArg₂ m hx hy) e
    · rintro ⟨⟨x,y⟩,hx,hy,e⟩
      exact Eq.mp (congrArg₂ m hx hy) ((spec true x y).mp e).2.2.2
  · intro ok i j e
    obtain ⟨⟨x,y⟩,hx,hy,arc⟩ := (ok i j).mp e
    have t := (spec true x y).mp arc
    exact ⟨⟨x,hx,t.2.1⟩,⟨y,hy,t.2.2.1⟩⟩

include spec in
private theorem supported_unique (cg : Capacity (machine.view g)) (ch : Capacity (machine.view h))
    (ok : Supported m (machine.view g) (machine.view h)) :
    ∀ i j, m i j → ∃! z, Fills g h a i j z := by
  intro i j e
  obtain ⟨z,hz⟩ := ((supported_iff m g h a spec).mp ok i j).mp e
  refine ⟨z,hz,?_⟩
  intro w hw
  have u := (spec true w.1 w.2).mp hw.2.2
  have v := (spec true z.1 z.2).mp hz.2.2
  exact Prod.ext ((capacity_iff g).mp cg true w.1 z.1 (hw.1.trans hz.1.symm) u.2.1 v.2.1)
    ((capacity_iff h).mp ch false w.2 z.2 (hw.2.1.trans hz.2.1.symm) u.2.2.1 v.2.2.1)

end

theorem guard_iff (g : Graph V (Ports K)) (h : Graph W (Ports K)) :
    Guard p q (machine.view g) (machine.view h) ↔
      (∀ i j, p i j ↔ ∃ z, Fills g h (fun b x y =>
        (Graph.splice p q g h).edge b (.inl x) (.inr y)) i j z) ∧
      (∀ i j, q i j ↔ ∃ z, Fills h g (fun b y x =>
        (Graph.splice p q g h).edge b (.inr y) (.inl x)) i j z) :=
  and_congr (supported_iff p g h _ (splice_right p q g h))
    (supported_iff q h g _ (fun b y x => splice_left p q g h b x y))

theorem guard_unique (g : Graph V (Ports K)) (h : Graph W (Ports K))
    (cg : Capacity (machine.view g)) (ch : Capacity (machine.view h))
    (ok : Guard p q (machine.view g) (machine.view h)) :
    (∀ i j, p i j → ∃! z, Fills g h (fun b x y =>
      (Graph.splice p q g h).edge b (.inl x) (.inr y)) i j z) ∧
    (∀ i j, q i j → ∃! z, Fills h g (fun b y x =>
      (Graph.splice p q g h).edge b (.inr y) (.inl x)) i j z) :=
  ⟨supported_unique p g h _ (splice_right p q g h) cg ch ok.1,
    supported_unique q h g _ (fun b y x => splice_left p q g h b x y) ch cg ok.2⟩

end HasseJump.Clique.Verifier
