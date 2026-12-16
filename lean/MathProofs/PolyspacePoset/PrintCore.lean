import MathProofs.PolyspacePoset.PrintFalling

/-! The same printer covers every core, including a zero
depth paired with a nonempty domain. It emits both the initial
board and the filtered scan order for a recursive split. -/
namespace PolyspacePoset.Store.Physical.Builder
open Machine Serial

theorem inside_ids {n : ℕ} {p : Machine.Matrix n} (q l : DomainList p) :
    ids (q.filter (contains (labels p) l)) =
      (ids q).filter (hasLabel (ids l)) := by
  induction q with
  | nil => rfl
  | cons x q ih =>
    rw [List.filter_cons,ids_cons,List.filter_cons,has_ids]
    split <;> simp [ih]

variable {X : Type} {W : Scope X} {n a k : X → ℕ}
  {q o : ∀ x, DomainList (shape (n x))}

theorem print_empty (m : Makes W n) (s : Span W (fun x => ids (q x)))
    (t : Span W (fun x => ids (o x))) (b : Makes W a) :
    PrintsAt W (fun x => rawCode (emptyCode (q x) (o x) (a x))) := by
  simp only [empty_board]
  apply s.boardWrite t m b
  exact m.baseRow t.length

theorem print_split (v : Bool) (m : Makes W n) (d : Makes W k) (s : Span W (fun x => ids (q x)))
    (t : Span W (fun x => ids (o x))) (b : Makes W a) :
    PrintsAt W (fun x => raw (openScan (.inner v (k x) (q x) (o x)) (q x) (a x)
      (boardWrite (q x) (o x) (fun _ => constant (n x) 0) (a x)))) := by
  have init := s.boardWrite t m b (fun x _ _ _ _ => constant (n x) 0)
    (fun e _ _ _ _ _ c _ _ _ _ => (m.pull e).constant (Makes.zero _) c)
  have sel : Span W (fun x => ids ((numbered (shape (n x))).filter
      (contains (labels _) (q x)))) := by
    simp only [inside_ids]
    apply (span_numbered m).filter
    exact s.has
  have kind : Marked W (fun x => putKind (.inner v (k x) (q x) (o x))) :=
    ((((Marked.fixed W [v]).cat d.marked).cat s.marked).cat t.marked).cons true
  exact init.pair (scan_ask kind sel b)

theorem print_core (v : Bool) (m : Makes W n) (d : Makes W k) (s : Span W (fun x => ids (q x)))
    (t : Span W (fun x => ids (o x))) (b : Makes W a) :
    PrintsAt W (fun x => raw (expand (.core v (k x) (q x) (o x) (a x)))) := by
  have base := print_empty m s t b
  have hf : Marked W (fun x => putFilter (.single v (q x) (o x))) :=
    ((((Marked.fixed W [v]).cat s.marked).cat t.marked).cons false).cons false
  have one := pick_ask (l := fun _ => []) hf t (Marked.fixed W [false]) b
  have large := print_split v m (d.sub (Makes.const W 1)) s t b
  apply (d.printIf (s.length.printIf
    ((s.length.sub (Makes.const W 1)).printIf large one) base) base).eq
  intro x
  cases h : k x with
  | zero => rfl
  | succ j =>
    rw [expand]
    split_ifs <;> first | rfl | omega

end PolyspacePoset.Store.Physical.Builder
