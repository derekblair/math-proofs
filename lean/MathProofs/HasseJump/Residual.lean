import MathProofs.HasseJump.Construct

/-! # Unit augmentations on directed multigraphs

Grow the reached list one crossing arc at a time. On the way back out,
reverse just the arcs that lead to the first reached sink. The certificate
tracks the change across every cut, without storing a separate flow.
-/
namespace HasseJump.Frontier.Residual
variable {V : Type} [DecidableEq V]
abbrev Network (V : Type) := List (V × V)

def crosses (C : Finset V) (e : V × V) : Bool := decide (e.1 ∈ C ∧ e.2 ∉ C)
def cap (E : Network V) (C : Finset V) := (E.filter (crosses C)).length

theorem cons (e : V × V) (E : Network V) (C : Finset V) :
    cap (e :: E) C = cap E C + if e.1 ∈ C ∧ e.2 ∉ C then 1 else 0 := by
  by_cases h : e.1 ∈ C ∧ e.2 ∉ C <;> simp [cap,crosses,h]

def grow (Q : Finset V) : ℕ → Network V → List V → Finset V ⊕ (V × Network V)
  | 0, _, R => .inl R.toFinset
  | n+1, E, R =>
    match R.find? (fun x => decide (x ∈ Q)) with
    | some x => .inr (x,E)
    | none =>
      match E.find? (crosses R.toFinset) with
      | none => .inl R.toFinset
      | some e =>
        match grow Q n (E.erase e) (e.2 :: R) with
        | .inl C => .inl C
        | .inr (x,F) => if x = e.2 then .inr (e.1,e.swap :: F) else .inr (x,e :: F)

def Spec (Q : Finset V) (E : Network V) (R : List V) :
    Finset V ⊕ (V × Network V) → Prop
  | .inl C => (∀ x ∈ R, x ∈ C) ∧ Disjoint C Q ∧ cap E C = 0
  | .inr (x,F) => x ∈ R ∧ ∀ C, Disjoint C Q →
      cap E C = cap F C + if x ∈ C then 1 else 0

theorem grow_spec (Q : Finset V) (n : ℕ) (E : Network V) (R : List V)
    (h : E.length < n) : Spec Q E R (grow Q n E R) := by
  induction n generalizing E R with
  | zero => omega
  | succ n ih =>
    rw [grow]
    cases hs : R.find? _ with
    | some x =>
      have hx : x ∈ Q := of_decide_eq_true (List.find?_some (p := fun y => decide (y ∈ Q)) hs)
      refine ⟨List.mem_of_find?_eq_some hs,fun C d => ?_⟩
      simp [show x ∉ C from fun a => Finset.disjoint_left.mp d a hx]
    | none =>
      cases he : E.find? _ with
      | none =>
        refine ⟨fun x hx => List.mem_toFinset.mpr hx,Finset.disjoint_left.mpr ?_,?_⟩
        · intro x hx hq
          exact List.find?_eq_none.mp hs x (List.mem_toFinset.mp hx) (decide_eq_true hq)
        · simp only [cap,List.length_eq_zero_iff,List.filter_eq_nil_iff]
          exact List.find?_eq_none.mp he
      | some e =>
        have m := List.mem_of_find?_eq_some he
        have a := List.find?_some he
        simp only [crosses,decide_eq_true_eq,List.mem_toFinset] at a
        have eq (C : Finset V) : cap E C = cap (e :: E.erase e) C :=
          ((List.perm_cons_erase m).filter (crosses C)).length_eq
        have i := ih (E.erase e) (e.2 :: R) (by
          rw [List.length_erase_of_mem m]
          have := List.length_pos_of_mem m
          omega)
        simp only
        cases g : grow Q n (E.erase e) (e.2 :: R) with
        | inl C =>
          rw [g,Spec] at i
          refine ⟨fun x hx => i.1 x (by simp [hx]),i.2.1,?_⟩
          rw [eq,cons,i.2.2]
          simp [i.1 e.2 (by simp)]
        | inr p =>
          obtain ⟨x,F⟩ := p
          rw [g,Spec] at i
          simp only
          split
          · next hx =>
            subst x
            refine ⟨a.1,fun C d => ?_⟩
            rw [eq,cons,cons,i.2 C d]
            by_cases b : e.1 ∈ C <;> by_cases c : e.2 ∈ C <;> simp [b,c]
          · next hx =>
            refine ⟨(List.mem_cons.mp i.1).resolve_left hx,fun C d => ?_⟩
            rw [eq,cons,cons,i.2 C d]
            omega

def cut (P : List V) (Q : Finset V) : ℕ → Network V → Finset V
  | 0, _ => ∅
  | n+1, E =>
    match grow Q (E.length+1) E P with
    | .inl C => C
    | .inr (_,F) => cut P Q n F

def Separates (P : List V) (Q C : Finset V) := (∀ x ∈ P, x ∈ C) ∧ Disjoint C Q

theorem cut_spec (P : List V) (Q : Finset V) (n : ℕ) (E : Network V) (C : Finset V)
    (sep : Separates P Q C) (h : cap E C < n) :
    Separates P Q (cut P Q n E) ∧ cap E (cut P Q n E) ≤ cap E C := by
  induction n generalizing E with
  | zero => omega
  | succ n ih =>
    have g := grow_spec Q (E.length+1) E P (Nat.lt_succ_self _)
    rw [cut]
    cases e : grow Q (E.length+1) E P with
    | inl A =>
      rw [e,Spec] at g
      exact ⟨⟨g.1,g.2.1⟩,g.2.2.le.trans (Nat.zero_le _)⟩
    | inr p =>
      obtain ⟨x,F⟩ := p
      rw [e,Spec] at g
      have step := g.2 C sep.2
      rw [ite_eq_left (sep.1 x g.1)] at step
      obtain ⟨s,b⟩ := ih F (by omega)
      refine ⟨s,?_⟩
      change cap E (cut P Q n F) ≤ _
      rw [g.2 _ s.2,ite_eq_left (s.1 x g.1),step]
      omega

end HasseJump.Frontier.Residual
