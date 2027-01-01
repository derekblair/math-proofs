import MathProofs.HasseJump.AnnotationTransport
import MathProofs.HasseJump.AnnotationWrite

/-! # The language of a named directed expression

There is no order or selection argument to the language. When the
presentation is acyclic its words are precisely the vectors of answers
on feasible selections. A complete palette makes the selection unique.
-/

namespace HasseJump.Clique.Verifier
open Term HasseTreedepth

variable {V K X : Type} [DecidableEq K]

def Accepted (ks : List K) (t : Term V K) (w : List Bool) : Prop :=
  ∃ (X : Type) (f : X → V) (s : Script K X), Spells ks t w X f s ∧ Script.Pass (Script.run s)

variable [DecidableEq V] {ks : List K} {t : Term V K} {w : List Bool}
  {D : V → V → Prop} {f : X → V} {s : Script K X} {S T : V → V → Bool}

theorem Spells.bijective (parse : Spells ks t w X f s) (term : t.Presents true D) :
    Function.Bijective f :=
  ⟨(parse.named term.1).inj,fun v => (parse.named term.1).onto v (term.2.1 v)⟩

theorem Spells.selection (parse : Spells ks t w X f s) (term : t.Presents true D) :
    ∃ S, Inside S f (Script.graph s) := by
  classical
  let e := Equiv.ofBijective f (parse.bijective term)
  refine ⟨fun u v => decide ((Script.graph s).edge true (e.symm u) (e.symm v)),?_⟩
  intro x y
  change _ ↔ decide ((Script.graph s).edge true (e.symm (e x)) (e.symm (e y))) = true
  rw [decide_eq_true_eq,e.symm_apply_apply,e.symm_apply_apply]

variable [Fintype V] {lt : V → V → Prop} [DecidableRel lt] [IsStrictOrder V lt]

theorem Spells.pass_named (parse : Spells ks t w X f s) (term : t.Presents true D)
    (reach : ∀ x y, lt x y ↔ Relation.TransGen D x y) (inside : Inside S f (Script.graph s)) :
    Script.Pass (Script.run s) ↔ Script.Legal s ∧ Boundary S t f (Script.graph s) ∧
      Feasible (coversB lt) S := by
  have arcs (x y) := ((parse.named term.1).arc x y).trans (term.2.2 (f x) (f y))
  have empty (b : Bool) (x : X) : f x ∉ ports t S b := by
    intro h
    obtain ⟨_,y,hy,_⟩ := Finset.mem_filter.mp h
    exact hy (term.2.1 y)
  have closed : Closed (machine.view (Script.graph s)) ↔ Boundary S t f (Script.graph s) := by
    rw [closed_iff]
    constructor
    · intro h b x
      exact iff_of_false (Bool.eq_false_iff.mp (h b x)) (empty b x)
    · intro h b x
      exact Bool.eq_false_iff.mpr fun e => empty b x ((h b x).mp e)
  obtain ⟨eq,legal⟩ := Script.run_spec s
  rw [Script.Pass,eq,legal,closed,accept_named _ f (parse.bijective term) arcs inside reach]

omit [DecidableEq V] [Fintype V] [DecidableRel lt] [IsStrictOrder V lt] in
theorem covers_arc (reach : ∀ x y, lt x y ↔ Relation.TransGen D x y) :
    ∀ x y, Covers lt x y → D x y := by
  intro x y h
  exact gen_of_covers ⟨(reach x y).mp h.1,fun z xz zy =>
    h.2 z ((reach x z).mpr xz) ((reach z y).mpr zy)⟩

theorem accepted_iff (term : t.Presents true D) (reach : ∀ x y, lt x y ↔ Relation.TransGen D x y) :
    Accepted ks t w ↔ ∃ S, Feasible (coversB lt) S ∧ answers ks t S = w := by
  constructor
  · rintro ⟨X,f,s,parse,pass⟩
    obtain ⟨S,inside⟩ := parse.selection term
    obtain ⟨legal,flags,ok⟩ := (parse.pass_named term reach inside).mp pass
    exact ⟨S,ok,(parse.read term.1 ok legal inside flags).symm⟩
  · rintro ⟨S,ok,rfl⟩
    obtain ⟨X,f,s,parse,legal,inside,flags⟩ :=
      write ks term.context (covers_arc reach) (fun x y e => (reach x y).mpr (.single e)) ok
    exact ⟨X,f,s,parse,(parse.pass_named term reach inside).mpr ⟨legal,flags,ok⟩⟩

theorem same_bits {A : Type} {a b : A → Bool} {xs : List A}
    (eq : xs.map a = xs.map b) : ∀ x ∈ xs, a x = b x := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons,List.map_cons,List.cons.injEq] at eq
    exact List.forall_mem_cons.mpr ⟨eq.1,ih eq.2⟩

theorem answers_inj (term : t.Presents true D) (reach : ∀ x y, lt x y ↔ Relation.TransGen D x y)
    (all : ∀ i, i ∈ ks) (hs : Feasible (coversB lt) S) (ht : Feasible (coversB lt) T)
    (eq : answers ks t S = answers ks t T) : S = T := by
  have agree := questions_agree all (covers_arc reach) (fun x y e => (reach x y).mpr (.single e))
    hs ht term.context (same_bits eq)
  funext x y
  exact agree.1 x (term.2.1 x) y (term.2.1 y)

theorem accepted_unique (term : t.Presents true D) (reach : ∀ x y, lt x y ↔ Relation.TransGen D x y)
    (all : ∀ i, i ∈ ks) :
    Accepted ks t w ↔ ∃! S, Feasible (coversB lt) S ∧ answers ks t S = w := by
  rw [accepted_iff term reach]
  constructor
  · rintro ⟨S,ok,rfl⟩
    exact ⟨S,⟨ok,rfl⟩,fun T h => answers_inj term reach all h.1 ok h.2⟩
  · exact fun h => h.exists

end HasseJump.Clique.Verifier
