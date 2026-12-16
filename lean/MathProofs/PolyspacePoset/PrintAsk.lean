import MathProofs.PolyspacePoset.PrintKeys

/-! A row query can be printed under any further loop
bindings. The two mark alternatives compare all three key
components, then use the oriented boundary edge. -/
namespace PolyspacePoset.Store.Physical.Builder
open Machine Serial

structure AskAt {X : Type} (W : Scope X) {n : X → ℕ} (f : ∀ x, Ask (shape (n x))) : Prop where
  run : ∀ {Y : Type} {V : Scope Y} {e : Y → X}, Extends V W e →
    ∀ {k : ∀ y, EntryKey (n (e y))}, KeyAt V k → SegmentAt V (fun y => f (e y) (k y))

variable {X Y : Type} {W : Scope X} {V : Scope Y} {e : Y → X} {n a i : X → ℕ}
  {k u : ∀ x, EntryKey (n x)} {f : ∀ x, Ask (shape (n x))}

theorem AskAt.pull (h : AskAt W f) (d : Extends V W e) : AskAt V (fun y => f (e y)) :=
  ⟨fun g => h.run (d.thenOn g)⟩

theorem AskAt.read (m : Makes W n) (b : Makes W a) :
    AskAt W (fun x => rowRead (p := shape (n x)) (a x)) := by
  constructor
  intro Y V e h k g c l
  exact (m.pull h).keyQuery (b.pull h) (Makes.zero _) g.first g.last g.score l

theorem Knows.both {p q : X → Bool} (l : Knows W p) (r : Knows W q) :
    Knows W (fun x => p x && q x) := by
  apply (l.cond (show Makes W _ from r) (Makes.zero W)).eq
  intro x
  dsimp only
  cases p x <;> rfl

theorem compare_tag {n : ℕ} {p : Machine.Matrix n} (x y : Option (Point p)) :
    (nullable (labels p)).check x y = Serial.same (tagCode x) (tagCode y) := by
  cases x <;> cases y <;> rfl

theorem KeyAt.matching (d : KeyAt W k) (g : KeyAt W u) :
    Makes W (fun x => matchKey (labels _) (k x) (u x)) := by
  have a := (g.first.matchesNat d.first).both
    ((g.last.matchesNat d.last).both (g.score.matchesNat d.score))
  have c := a.cond (Makes.const W 1) (Makes.zero W)
  apply c.eq
  intro x
  simp only [matchKey,compareKey,both,compare_tag,natural]

theorem KeyAt.glue (d : KeyAt W k) (g : KeyAt W u) (l : Makes W i) (b : Bool) :
    KeyAt W (fun x => glueWith (i x) (k x) (u x) b) := by
  refine ⟨(l.choose d.first g.first).eq ?_,g.last,(d.score.add g.score).add (Makes.const W _)⟩
  intro x
  simp only [glueWith]
  split_ifs <;> first | rfl | omega

theorem KeyAt.mark (d : KeyAt W k) (g : KeyAt W u) (m : Makes W n) (l : Makes W i) (v : Bool) :
    AskAt W (fun x => markCode v (k x) (i x) (u x)) := by
  constructor
  intro Y V e h y r b c
  have a := m.pull h
  have p := g.pull h
  have branch := fun z => a.constant ((d.pull h).matching (p.glue r (l.pull h) z)) c
  simp only [markCode,edge_tag,selectCode]
  exact (a.edge v p.last r.first _ c).pair (PrintsAt.branch c (branch true) (branch false))

theorem AskAt.bump (q : AskAt W f) (m : Makes W n) (l : Makes W i) :
    AskAt W (fun x => bumpCode (i x) (f x)) := by
  constructor
  intro Y V e h y r
  have a := m.pull h
  have g := q.run h (k := fun z => ((y z).1,(y z).2.1,(y z).2.2-1))
    ⟨r.first,r.last,r.score.sub (Makes.const _ 1)⟩
  have j := q.run h (k := fun z => ((y z).1,none,(y z).2.2))
    ⟨r.first,Makes.zero _,r.score⟩
  have t := ((l.pull h).sub (Makes.const _ 1)).sub r.score
  exact (((a.litWord r.score).combine a g true).combine a
    ((a.litWord t).combine a (q.run h r) true) false).combine a j false

end PolyspacePoset.Store.Physical.Builder
