import MathProofs.TomarPencil.SignCoordinates

/-! A spread through a vertical line supplies the nine local variables.
Equality in a line of sites would give a repeated symbol, a repeated
direction or a row on its omitted line. -/
namespace TomarPencil.Uniform.Sign
open Finset Mixed Cover

structure Through (B : Table) (f : Frame) (s : Spread) : Prop where
  ok : f.Ok
  fits : Fits B s
  anchor : s.lines (f.dir 0) = (0,f.base 0)

structure Shows (B : Table) (f : Frame) (s : Spread) (X : State) : Prop where
  top : ∀ p : Cell, p.1 = 0 → X p = edgeLine f s (side p.2)
  row : ∀ p : Cell, p.1 ≠ 0 → ∃ z, named B f p z ∈ s.rows ∧ X p = inner p z

variable {B : Table} {f : Frame} {s : Spread} {p q : Cell} {X : State} {d : Col}

theorem away (a : f.Ok) (h : p.1 ≠ 0) : form (f.dir 0) (f.pt (old p)) ≠ f.base 0 := by
  rw [a.affine]
  intro e
  have t : neg (f.fac 0) p.1 = 0 := add_right_cancel (e.trans (zero_add _).symm)
  exact h (ninj (f.fac 0) (t.trans (by simp [neg])))

namespace Through
variable (u : Through B f s)
include u

theorem direction (i : Ix) : (s.lines (f.dir (side i))).1 ≠ 0 := by
  intro e
  have t : (s.lines (f.dir (side i))).1 = (s.lines (f.dir 0)).1 := by rw [u.anchor]; exact e
  exact side_ne i (u.ok.dir_inj (u.fits.directions t))

theorem select (p : Cell) (h : p.1 ≠ 0) : ∃ z, named B f p z ∈ s.rows := by
  have m : f.pt (old p) ∈ s.rows.image Prod.fst := by
    rw [u.fits.cells u.anchor]
    exact mem_filter.mpr ⟨mem_univ _,away u.ok h⟩
  obtain ⟨⟨x,y⟩,a,e⟩ := mem_image.mp m
  change x = f.pt (old p) at e
  subst x
  obtain ⟨z,r⟩ := Finite.surjective_of_injective u.ok.lin_inj (unscale (B (f.pt (old p))) y)
  exact ⟨z,by simpa only [named,r,unscale_inv] using a⟩

theorem state : ∃ X, Shows B f s X := by
  have t (p : Cell) : ∃ y, (p.1 = 0 → y = edgeLine f s (side p.2)) ∧
      (p.1 ≠ 0 → ∃ z, named B f p z ∈ s.rows ∧ y = inner p z) := by
    by_cases h : p.1 = 0
    · exact ⟨_,fun _ => rfl,fun n => (n h).elim⟩
    obtain ⟨z,a⟩ := u.select p h
    exact ⟨inner p z,fun e => (h e).elim,fun _ => ⟨_,a,rfl⟩⟩
  choose X g using t
  exact ⟨X,fun p => (g p).1,fun p => (g p).2⟩

theorem two_rows (w : Shows B f s X) (a : p.1 ≠ 0) (b : q.1 ≠ 0)
    (j : form d p = form d q) (e : value B f X p d = value B f X q d) : p = q := by
  obtain ⟨z,r,x⟩ := w.row _ a
  obtain ⟨t,m,y⟩ := w.row _ b
  obtain ⟨c,k⟩ := same_channel _ _ _ j
  rw [named_second u.ok a x,named_second u.ok b y,c] at e
  have g := named_first u.ok a B z d
  rw [c,k,← named_first u.ok b B t d] at g
  by_contra n
  have v : named B f p z ≠ named B f q t := fun h =>
    n (old_inj _ _ a (u.ok.pt_inj (congrArg Prod.fst h)))
  exact u.fits.symbols _ r _ m v _ (Prod.ext g (ninj _ e))

theorem two_lines (w : Shows B f s X) (a : p.1 = 0) (b : q.1 = 0)
    (j : form d p = form d q) (e : value B f X p d = value B f X q d) : p = q := by
  by_cases n : d = 0
  · subst d
    rw [top_value a,top_value b,w.top _ a,w.top _ b] at e
    have r := line_dir _ _ _ _ _ _ (u.direction p.2) (u.direction q.2) e
    exact Prod.ext (a.trans b.symm) (side_inj _ _ (u.ok.dir_inj (u.fits.directions r)))
  exact top_inj _ _ a b _ n j

theorem line_row (w : Shows B f s X) (a : p.1 = 0) (b : q.1 ≠ 0)
    (j : form d p = form d q) (e : value B f X p d = value B f X q d) : False := by
  have dn : d ≠ 0 := by
    rintro rfl
    exact b (j.symm.trans a)
  have c := (same_channel _ _ _ j).1.symm.trans (top_channel _ a _ dn)
  obtain ⟨z,r,x⟩ := w.row _ b
  rw [top_value a,w.top _ a,named_second u.ok b x,c] at e
  have m := named_first u.ok b B z d
  rw [c,coord,ite_eq_right dn] at m
  apply u.fits.avoid _ r (f.dir (side p.2))
  have l := line_read _ _ _ _ _ (u.direction p.2) dn e
  unfold crossing at m
  rw [← m] at l
  exact l

theorem legal (w : Shows B f s X) :
    Legal (localSign (f.change (paint B))) (localOff (f.offsets (tint B))) X := by
  intro d p q j e
  by_cases a : p.1 = 0 <;> by_cases b : q.1 = 0
  · exact u.two_lines w a b j e
  · exact (u.line_row w a b j e).elim
  · exact (u.line_row w b a j.symm e.symm).elim
  exact u.two_rows w a b j e

end Through
end TomarPencil.Uniform.Sign
