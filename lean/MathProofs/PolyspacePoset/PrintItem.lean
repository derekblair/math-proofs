import MathProofs.PolyspacePoset.PrintReduction

/-! Generate one terminal item. The address at which the
recursive core returns its board is also the address used by
the row query. No uniqueness premise on the request is needed. -/
namespace PolyspacePoset.Store.Physical.Builder
open Machine Serial

theorem remove_ids {n : ℕ} {p : Machine.Matrix n} (l : DomainList p) (z : Point p) :
    ids (Serial.remove (labels p) l z) = (ids l).filter (fun i => !(Serial.same i z.index.val)) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    unfold Serial.remove at *
    rw [List.filter_cons,ids_cons,List.filter_cons]
    change ids (if !(Serial.same x.index.val z.index.val) then _ else _) = _
    split <;> simp [ih]

variable {X : Type} {W : Scope X} {n a b i : X → ℕ} {h : ∀ x, Half (shape (n x))}
  {q l : ∀ x, Domain (n x)} {z : ∀ x, Item (n x)}

theorem Span.remove (s : Span W (fun x => ids (l x))) (u : Makes W (fun x => (z x).index.val)) :
    Span W (fun x => ids (Serial.remove (labels _) (l x) (z x))) := by
  simp only [remove_ids]
  apply s.filter
  intro Y V e d j f
  exact (f.matchesNat (u.pull d)).neg

theorem HalfAt.request (p : HalfAt W h) (s : Span W (fun x => ids (q x)))
    (t : Span W (fun x => ids (l x))) (b : Makes W a) :
    PrintsAt W (fun x => raw (.ask (.core (h x).rev (q x).length (q x) (l x) (a x)))) := by
  obtain ⟨v,r⟩ := p.rev
  simp only [r]
  exact (((((Marked.fixed W [v]).cat s.length.marked).cat s.marked).cat t.marked).cat b.marked).cons false
    |>.cons false |>.send

theorem HalfAt.item (p : HalfAt W h) (m : Makes W n) (s : Span W (fun x => ids (q x)))
    (t : Span W (fun x => ids (l x))) (u : Makes W (fun x => (z x).index.val)) (c : Makes W a) :
    PrintsAt W (fun x => raw (terminalItem (h x) (q x) (l x) (z x) (a x))) := by
  have r := t.remove u
  have child := p.request s r c
  have w := m.digits
  have b := c.add (m.board.add w)
  have i := t.length.sub (Makes.const W 1)
  have zero := m.constant (Makes.zero W) b
  have sum := p.keySum m s u c i (s.length.add i) b
  have tail := t.length.printIf ((i.sub r.length).printIf zero sum) zero
  apply (child.pair (tail.pair (b.transfer c w))).eq
  intro x
  simp only [terminalItem,temporary,returning]
  split_ifs <;> first | rfl | omega

theorem batch_read {α : Type} (l : List α) (f : ℕ → α → Source) :
    batch l f = pieces l.length (fun i => if h : i < l.length then f i l[i] else []) := by
  induction l generalizing f with
  | nil => rfl
  | cons a l ih =>
    rw [batch,ih]
    simp [pieces_succ]

theorem Span.each (s : Span W (fun x => ids (l x))) (f : ∀ x, ℕ → Item (n x) → Source)
    (body : ∀ {Y : Type} {V : Scope Y} {e : Y → X}, Extends V W e →
      ∀ {i : Y → ℕ} {z : ∀ y, Item (n (e y))}, Makes V i →
        Makes V (fun y => (z y).index.val) → PrintsAt V (fun y => f (e y) (i y) (z y))) :
    PrintsAt W (fun x => batch (l x) (f x)) := by
  simp only [batch_read]
  refine s.length.loop _ ?_
  intro c hc
  have d := binding hc (fun x => (l x).length)
  have j := s.length.index c
  have k := s.read d j (fun y => by rw [ids_length]; exact y.2.isLt)
  let z := fun y : IndexOf (fun x => (l x).length) => (l y.1)[y.2.val]
  have q : Makes (W.bind c (fun x => (l x).length)) (fun y => (z y).index.val) := by
    apply k.eq
    intro y
    simp [nth,ids,y.2.isLt,z]
  apply (body d j q).eq
  intro y
  rw [dite_eq_left y.2.isLt]

end PolyspacePoset.Store.Physical.Builder
