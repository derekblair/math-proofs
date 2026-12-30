import MathProofs.HasseJump.AnnotationCompare

/-! # Cost of decoded comparison and removal of duplicates
-/

namespace HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire
open HasseTreedepth Param

variable {M : CostModel} {A B X : Type} [Code A] [Code B] [Code X]

def TestTime (M : CostModel) (p : Test A) :=
  PTS M fun z : ℕ × A × A => p z.1 z.2.1 z.2.2

variable {p : Test A} {q : Test B}

theorem TestTime.use {k : X → ℕ} {x y : X → A} (h : TestTime M p)
    (a : PTS M k) (b : PTS M x) (c : PTS M y) :
    PTS M fun i => p (k i) (x i) (y i) :=
  (a.pair (b.pair c)).comp h

theorem TestTime.pair (h : TestTime M p) (g : TestTime M q) :
    TestTime M (together p q) :=
  (h.use (X := ℕ × (A × B) × A × B) PTS.fst PTS.snd.fst'.fst' PTS.snd.snd'.fst').and'
    (g.use PTS.fst PTS.snd.fst'.snd' PTS.snd.snd'.snd')

theorem TestTime.sub (h : TestTime M p) : TestTime M (contained p) := by
  have t : PTS M fun z : ((ℕ × List A × List A) × A) × A => p z.1.1.1 z.1.2 z.2 :=
    h.use PTS.fst.fst'.fst' PTS.fst.snd' PTS.snd
  exact pts_allB PTS.snd.fst' (pts_anyB PTS.fst.snd'.snd' t)

theorem TestTime.sets (h : TestTime M p) : TestTime M (equalSet p) :=
  (h.sub.use (X := ℕ × List A × List A) PTS.fst PTS.snd.fst' PTS.snd.snd').and'
    (h.sub.use PTS.fst PTS.snd.snd' PTS.snd.fst')

theorem TestTime.raw (h : TestTime M p) : TestTime M (equalRaw p) := by
  have r := (h.pair h).sets
  exact h.sets.pair (r.pair (r.pair r))

theorem time_bit : TestTime M sameBit :=
  (PTS.snd (α := ℕ) (β := Bool × Bool)).comp lookup_bool

theorem time_colour : TestTime M sameColour :=
  PTS.eq' (PTS.snd.fst'.mod PTS.fst) (PTS.snd.snd'.mod PTS.fst)

theorem time_mask : TestTime M sameMask := (time_colour.pair time_colour).sets

set_option synthInstance.maxSize 1024 in
theorem time_entry : TestTime M sameEntry := by
  have u := (time_colour (M := M)).pair (time_bit.pair time_bit)
  have v := u.pair time_bit
  have w := v.pair time_bit
  have x := w.pair time_bit
  have d := x.raw.pair (x.pair time_bit).raw.sets
  have c := w.raw.pair d.sets
  have a := v.raw.pair c.sets
  exact (u.raw.pair a.sets).pair time_bit

/-- The palette is carried as an environment throughout the reverse fold. -/
theorem TestTime.keepList (h : TestTime M p) {l : ℕ → List A} (r : Can M l) :
    Can M fun k => CountProgram.Distinct.keep (p k) (l k) := by
  have cmp : PTS M fun z : (ℕ × List A × A) × A => p z.1.1 z.1.2.2 z.2 :=
    h.use PTS.fst.fst' PTS.fst.snd'.snd' PTS.snd
  have step : PTS M fun z : ℕ × List A × A =>
      bif z.2.1.any (p z.1 z.2.2) then z.2.1 else z.2.2 :: z.2.1 :=
    PTS.cond' (pts_anyB PTS.snd.fst' cmp) PTS.snd.fst' (PTS.cons' PTS.snd.snd' PTS.snd.fst')
  obtain ⟨_,run⟩ := can_pts step
  have rev : PTS M fun xs : List A => xs.reverse := Frontier.pts_reverse PTS.ident
  have prep : Can M fun k => (k,([] : List A),(l k).reverse) :=
    (can_pts PTS.ident).pair ((can_pts (PTS.const [])).pair (r.comp (can_pts rev)))
  obtain ⟨_,a⟩ := prep
  exact ⟨_,M.comp a (M.foldl run)⟩

end HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire
