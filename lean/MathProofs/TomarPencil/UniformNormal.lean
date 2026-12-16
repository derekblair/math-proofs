import MathProofs.TomarPencil.UniformOffsets

/-! Shifting the last two inner coordinates changes neither row targets
nor the result of any of the four finite tests. -/
namespace TomarPencil.Uniform
open Finset Mixed

variable {B : Table} {E : Fifth} {s : Spread} {c : Col} {j : Ix}

def shift (a b : Ix) (c : Col) := if c = 2 then a else if c = 3 then b else 0

def move (a b : Ix) (c : Col) (i : Line) : Line :=
  (i.1,if i.1 = 0 then i.2 else i.2 + shift a b c)

def reset (a b : Ix) (s : Spread) : Spread :=
  ⟨s.rows,fun c => ((s.lines c).1,if (s.lines c).1 = 0 then (s.lines c).2
    else (s.lines c).2 - shift a b c)⟩

variable {a b t : Ix} {x y : Row} {i : Line}

theorem move_reset (a b : Ix) (s : Spread) (c : Col) :
    move a b c ((reset a b s).lines c) = s.lines c := by
  unfold move reset
  simp only
  split
  · rfl
  · simp

theorem move_inj (a b : Ix) (c : Col) : Function.Injective (move a b c) := by
  rintro ⟨i,x⟩ ⟨j,y⟩ e
  simp only [move,Prod.mk.injEq] at e
  obtain ⟨rfl,t⟩ := e
  split at t <;> simp_all

theorem normal_entry (a b t : Ix) (x : Row) (c : Col) :
    entry (normal t a b) c x = ((entry (normal t 0 0) c x).1,
      (entry (normal t 0 0) c x).2 + shift a b c) := by
  rcases four c with rfl|rfl|rfl|rfl <;>
    simp [entry,normal,Law.digit,shift,sub_eq_add_neg,add_comm,add_left_comm]

theorem entry_iff : entry (normal t a b) c x = entry (normal t a b) c y ↔
    entry (normal t 0 0) c x = entry (normal t 0 0) c y := by
  rw [normal_entry a b t x,normal_entry a b t y,Prod.mk.injEq,add_left_inj]
  exact ⟨fun e => Prod.ext e.1 e.2,fun e => ⟨congrArg Prod.fst e,congrArg Prod.snd e⟩⟩

theorem misses_iff : misses (normal t a b) x c (move a b c i) ↔ misses (normal t 0 0) x c i := by
  have w : ∀ (z : Cell) (d : Col) (k l : Ix),
      form d (z.1,z.2+k) ≠ (if d = 0 then l else l+k) ↔ form d z ≠ l := by decide
  unfold misses
  rw [normal_entry]
  exact w _ _ _ _

theorem Valid.reset_rows (v : Valid (normal t a b) E s) :
    Valid (normal t 0 0) E (reset a b s) := by
  refine ⟨⟨v.1.six,fun x h y k n c e => v.1.symbols x h y k n c (entry_iff.mpr e),
    v.1.directions,?_⟩,v.2⟩
  intro x h c
  apply (misses_iff (a := a) (b := b)).mp
  rw [move_reset]
  exact v.1.avoid x h c

theorem Passes.normalize (p : Passes (normal t a b) E) : Passes (normal t 0 0) E := by
  have apart' (x y) (e : apart (normal t 0 0) E x y) : apart (normal t a b) E x y :=
    ⟨e.1,fun c k => e.2 c (entry_iff.mp k)⟩
  refine ⟨fun x y c k e => p.fifth x y c k (entry_iff.mpr e),?_,?_,?_,?_⟩
  · intro c d i j n h
    obtain ⟨s,v,r,w⟩ := p.lines c d (move a b c i) (move a b d j) n h
    exact ⟨_,v.reset_rows,move_inj a b c ((move_reset _ _ _ _).trans r),
      move_inj a b d ((move_reset _ _ _ _).trans w)⟩
  · intro x c i h
    obtain ⟨s,v,r,w⟩ := p.mixed x c (move a b c i) (misses_iff.mpr h)
    exact ⟨_,v.reset_rows,r,move_inj a b c ((move_reset _ _ _ _).trans w)⟩
  · intro x y h
    obtain ⟨s,v,r,w⟩ := p.rows x y (apart' x y h)
    exact ⟨_,v.reset_rows,r,w⟩
  intro A n h
  obtain ⟨s,v,r,w⟩ := p.nine A n (fun x i y j k => apart' x y (h x i y j k))
  exact ⟨_,v.reset_rows,r,w⟩

def Signs : Prop := ∀ B, Supported B → Positive B
def Endings : Prop := ∀ t : Ix, ∀ E, ¬ Passes (normal t 0 0) E

theorem exclusion_of_checks (signs : Signs) (last : Endings) : Exclusion := by
  intro B h E p
  obtain ⟨t,a,b,rfl⟩ := (signs B h).normal_form h
  exact last t E p.normalize

end TomarPencil.Uniform
