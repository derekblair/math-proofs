import MathProofs.ErdosGyarfas.DiameterFour.DucoffeDumitru.TableOne

/-!
# A refutation calculus for the Section 5.1 search model

Partial assignments restrict edge and auxiliary variables. The lower graph contains
the forced edges. The upper graph also contains every undecided edge. Relabeling
the upper graph below the lower graph gives a uniform non-minimality witness.
At an inconclusive node one can always split. The complete search proof needs only
the finite support of the CNF and the edge variables.
-/

namespace MathProofs.ErdosGyarfas.DiameterFour.DucoffeDumitru.TableOne

open SimpleGraph Gate
open scoped Classical

variable {n : ℕ}

private theorem adjWord_mono {G H : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    [DecidableRel H.Adj] (hle : G ≤ H) : adjWord G ≤ adjWord H := by
  unfold adjWord adjBits
  generalize upperPairs n = xs
  induction xs with
  | nil => exact le_rfl
  | cons p xs ih =>
    simp only [List.map_cons, bitsToNat, List.length_map, decide_eq_true_eq]
    apply Nat.add_le_add _ ih
    exact Nat.mul_le_mul_right _ (by split_ifs <;> first | omega | exact absurd (hle ‹_›) ‹_›)

abbrev Restriction (n : ℕ) := Var (Bit n) → Bool → Prop

def edgeVar (e : Bit n) : Var (Bit n) := .inl (.input e)

def lower (p : Restriction n) := fromEdgeSet {e | p (edgeVar e) true}

def upper (p : Restriction n) := fromEdgeSet {e | ¬p (edgeVar e) false}

def bindBit (p : Restriction n) (x : Var (Bit n)) (b : Bool) : Restriction n :=
  fun y a => (y = x ∧ a = b) ∨ p y a

def Extends (σ : Var (Bit n) → Bool) (p : Restriction n) : Prop :=
  ∀ x b, p x b → σ x = b

def underlying {α : Type} : Lit α → α
  | .pos x | .neg x => x

def falsifier {α : Type} : Lit α → Bool
  | .pos _ => false
  | .neg _ => true

/-- Either edge test may be delayed arbitrarily. A split needs both children. -/
inductive Closed (g : Formula n) : Restriction n → Prop
  | split (p) (x) (zero : Closed g (bindBit p x false)) (one : Closed g (bindBit p x true)) :
      Closed g p
  | clash (p : Restriction n) (x) (hf : p x false) (ht : p x true) : Closed g p
  | conflict (p : Restriction n) (c) (hc : c ∈ cnf g)
      (bad : ∀ l ∈ c, p (underlying l) (falsifier l)) : Closed g p
  | cycle (p) (hc : HasDyadicCycle (lower p)) : Closed g p
  | smaller (p) (ρ : Equiv.Perm (Fin n))
      (hlt : @adjWord n ((upper p).comap ρ) (comapDec (upper p) ρ) < adjWord (lower p)) :
      Closed g p

theorem Closed.sound {g : Formula n} {p : Restriction n} (hc : Closed g p)
    {σ : Var (Bit n) → Bool} (hs : Extends σ p) (hm : evalCNF σ (cnf g) = true)
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (he : Represents (fun e => σ (edgeVar e)) G)
    (hlex : IsLexMin G) (hno : AvoidsRealizableDyadicCycles G) : False := by
  have bounds (q : Restriction n) (hq : Extends σ q) : lower q ≤ G ∧ G ≤ upper q := by
    constructor
    · intro u v h
      obtain ⟨ha, huv⟩ := (fromEdgeSet_adj _).mp h
      exact (he u v huv).mp (hq _ _ ha)
    · intro u v h
      refine (fromEdgeSet_adj _).mpr ⟨?_, h.ne⟩
      intro ha
      exact Bool.false_ne_true ((hq _ _ ha).symm.trans ((he u v h.ne).mpr h))
  induction hc with
  | split p x _ _ iz io =>
    have hb : Extends σ (bindBit p x (σ x)) := by
      rintro y b (⟨rfl, rfl⟩ | h)
      · rfl
      · exact hs _ _ h
    cases h : σ x <;> rw [h] at hb
    · exact iz hb
    · exact io hb
  | clash p x hf ht => exact Bool.false_ne_true ((hs _ _ hf).symm.trans (hs _ _ ht))
  | conflict p c hmem bad =>
    obtain ⟨l, hl, hv⟩ := (evalCNF_iff _ _).mp hm c hmem
    have ha := hs _ _ (bad l hl)
    cases l <;> simp [underlying, falsifier] at ha <;> simp [evalLit, ha] at hv
  | cycle p h =>
    exact (avoidsRealizableDyadicCycles_iff_not_hasDyadicCycle G).mp hno
      (HasDyadicCycle.mono (bounds _ hs).1 h)
  | smaller p ρ h =>
    obtain ⟨hl, hu⟩ := bounds _ hs
    have hm' : G.comap ρ ≤ (upper p).comap ρ := fun _ _ ha => hu ha
    have hle := @adjWord_mono n _ _ (comapDec G ρ) (comapDec (upper p) ρ) hm'
    exact (not_lt_of_ge ((adjWord_mono hl).trans ((hlex ρ).trans hle))) h

private noncomputable def support (g : Formula n) : List (Var (Bit n)) :=
  (Finset.univ : Finset (Bit n)).toList.map edgeVar ++
    (cnf g).flatMap fun c => c.map underlying

private theorem close_total {g : Formula n} (hz : NoModel g) (p : Restriction n)
    (full : ∀ x ∈ support g, p x false ∨ p x true) : Closed g p := by
  by_cases hc : ∃ x, p x false ∧ p x true
  · obtain ⟨x, hf, ht⟩ := hc
    exact .clash p x hf ht
  let σ := fun x => decide (p x true)
  have ht (e : Bit n) : ¬p (edgeVar e) false ↔ p (edgeVar e) true := by
    have := full (edgeVar e) (by simp [support])
    exact ⟨fun h => this.resolve_left h, fun h h' => hc ⟨_, h', h⟩⟩
  have eq : upper p = lower p := by
    ext v w
    simp only [upper, lower, fromEdgeSet_adj, Set.mem_ofPred_eq, ht]
  have he : Represents (fun e => σ (edgeVar e)) (lower p) := by
    intro v w h
    simp [σ, lower, fromEdgeSet_adj, h]
  by_cases hcyc : HasDyadicCycle (lower p)
  · exact .cycle p hcyc
  by_cases hlex : IsLexMin (lower p)
  · have hn : ¬evalCNF σ (cnf g) = true := fun hm => hz σ hm _ he hlex
      ((avoidsRealizableDyadicCycles_iff_not_hasDyadicCycle _).mpr hcyc)
    rw [evalCNF_iff] at hn
    push Not at hn
    obtain ⟨c, hc', hall⟩ := hn
    refine .conflict p c hc' ?_
    intro l hl
    have hp := full (underlying l) (List.mem_append_right _
      (List.mem_flatMap.mpr ⟨c, hc', List.mem_map.mpr ⟨l, hl, rfl⟩⟩))
    have hv := hall l hl
    cases l <;> simp [falsifier, underlying, evalLit, σ] at hp hv ⊢ <;> tauto
  · unfold IsLexMin at hlex
    push Not at hlex
    obtain ⟨ρ, hlt⟩ := hlex
    apply Closed.smaller p ρ
    rw [eq]
    exact hlt

/-- A finite splitting tree suffices even though the variable type can be infinite. -/
theorem closed_iff_noModel (g : Formula n) : Closed g (fun _ _ => False) ↔ NoModel g := by
  constructor
  · intro h σ hm G _ he hl hn
    exact h.sound (σ := σ) (fun _ _ hf => hf.elim) hm he hl hn
  intro hz
  suffices ∀ (xs : List (Var (Bit n))) (p : Restriction n),
      (∀ x ∈ support g, x ∈ xs ∨ p x false ∨ p x true) → Closed g p from
    this (support g) _ (fun _ hx => .inl hx)
  intro xs
  induction xs with
  | nil =>
    intro p hp
    exact close_total hz p (fun x hx => (hp x hx).resolve_left (by simp))
  | cons y xs ih =>
    intro p hp
    have child (b : Bool) : Closed g (bindBit p y b) := by
      apply ih
      intro x hx
      have := hp x hx
      cases b <;> simp only [bindBit, List.mem_cons] at * <;> tauto
    exact .split p y (child false) (child true)

/-- A closed search from the empty restriction. -/
def Refutation (g : Formula n) : Prop := Closed g (fun _ _ => False)

theorem refutation_e0 : Refutation (e0 n) ↔ SMSRefuted n (fun H _ => SatE0 H) :=
  (closed_iff_noModel _).trans noModel_e0

theorem refutation_e1 : Refutation (e1 n) ↔ SMSRefuted n (fun H _ => SatE1 H) :=
  (closed_iff_noModel _).trans noModel_e1

theorem refutation_e2 (hn : 3 ≤ n) : Refutation (e2 n) ↔ SMSRefuted n (fun H _ => SatE2 H) :=
  (closed_iff_noModel _).trans (noModel_e2 hn)

end MathProofs.ErdosGyarfas.DiameterFour.DucoffeDumitru.TableOne
