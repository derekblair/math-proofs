import MathProofs.PolyspacePoset.PrintLayer

/-! Three suppliers of rows for a join. Stored rows scan a
board. Forced and empty rows use falling products and produce
the specified keys directly. -/
namespace PolyspacePoset.Store.Physical.Builder
open Machine Serial

structure RowsAt {X : Type} (W : Scope X) {n : X → ℕ} (r : ∀ x, RowCode (shape (n x))) : Prop where
  run : ∀ {Y : Type} {V : Scope Y} {e : Y → X}, Extends V W e →
    ∀ {i : Y → ℕ} {f : ∀ y, Ask (shape (n (e y)))}, Makes V i → AskAt V f →
      SegmentAt V (fun y => r (e y) (i y) (f y))

variable {X : Type} {W : Scope X} {n a i : X → ℕ}
  {q l : ∀ x, Domain (n x)} {z : ∀ x, Item (n x)}

theorem RowsAt.empty (m : Makes W n) (s : Span W (fun x => ids (l x))) :
    RowsAt W (fun x => zeroRows (l x)) := by
  constructor
  intro Y V e r j f u p
  have h := m.pull r
  have d : SegmentAt V (fun y => fallCode (n (e y)) (l (e y)).length (j y)) :=
    fun {_} b => h.fall (s.length.pull r) u b
  have k := p.run (.refl V) (k := fun _ => (none,none,0))
    ⟨Makes.zero _,Makes.zero _,Makes.zero _⟩
  exact d.combine h k true

theorem forced_at (v : Makes W (fun x => (z x).index.val)) (m : Makes W i) :
    KeyAt W (fun x => forcedKey (z x) (i x)) := by
  refine ⟨v.succ,(m.choose (Makes.zero W) v.succ).eq ?_,
    (m.choose (Makes.const W 1) (Makes.zero W)).eq ?_⟩ <;>
    intro x <;> simp only [forcedKey] <;> split_ifs <;> first | rfl | omega

theorem RowsAt.forced (m : Makes W n) (s : Span W (fun x => ids (q x)))
    (t : Span W (fun x => ids (l x))) : RowsAt W (fun x => forcedRows (q x) (l x)) := by
  constructor
  intro Y V e r j f u p
  have h := m.pull r
  have d : SegmentAt V (fun y => fallCode (n (e y)) (l (e y)).length (j y)) :=
    fun {_} b => h.fall (t.length.pull r) u b
  have sum : SegmentAt V (fun y => sumWords (n (e y))
      (fun v => f y (forcedKey v (j y))) (q (e y))) := by
    intro b c
    simp only [raw_word_sum]
    refine ((s.pull r).each _ ?_).cat (h.reduceEnd c (s.length.pull r))
    intro Z U g w i z l a
    have k := p.run w (forced_at a (u.pull w))
    exact ((k ((c.pull w).add (l.mul (h.digits.pull w)))).cons .seq).cons .seq
  exact d.combine h sum true

theorem RowsAt.stored (m : Makes W n) (s : Span W (fun x => ids (q x)))
    (t : Span W (fun x => ids (l x))) (d : Makes W a) :
    RowsAt W (fun x => storedRows (q x) (l x) (a x)) := by
  constructor
  intro Y V e r j f u p b c
  have h := m.pull r
  have size := (s.length.pull r).add u
  have sum : PrintsAt V (fun y => rawCode (sumWords (n (e y))
      (fun k => combine true (n (e y)) (boardQuery (a (e y)) (j y,k)) (f y k))
      (rowKeys (q (e y)) ((q (e y)).length+j y)) (b y))) := by
    simp only [raw_word_sum,row_count]
    refine ((s.pull r).rowKeys size _ ?_).cat (h.reduceEnd c ((s.length.pull r).keyCount size))
    intro Z U g w i k l v
    have hn := h.pull w
    have read : SegmentAt U (fun z => boardQuery (a (e (g z))) (j (g z),k z)) :=
      fun {_} b => hn.keyQuery (d.pull (r.thenOn w)) (u.pull w) v.first v.last v.score b
    have part := read.combine hn (p.run w v) true
    exact ((part ((c.pull w).add (l.mul hn.digits))).cons .seq).cons .seq
  apply ((u.sub (t.length.pull r)).printIf (h.constant (Makes.zero V) c) sum).eq
  intro y
  simp only [storedRows]
  split_ifs <;> first | rfl | omega

end PolyspacePoset.Store.Physical.Builder
