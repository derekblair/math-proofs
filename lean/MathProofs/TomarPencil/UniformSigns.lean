import MathProofs.TomarPencil.SignState
import MathProofs.TomarPencil.CoverEndings
import MathProofs.TomarPencil.SignWhite

/-! Every requested row and every requested omitted line are supported.
These are exactly the values needed at the nine sites of the local test. -/
namespace TomarPencil.Uniform
open Mixed

namespace Sign
variable {B : Table} {f : Frame} {p : Cell} {s : Spread} {X : State}

theorem chosen (u : Through B f s) (w : Shows B f s X) (b : p.1 ≠ 0)
    (z) (m : named B f p z ∈ s.rows) : X p = inner p z := by
  obtain ⟨y,r,e⟩ := w.row _ b
  have h : named B f p y = named B f p z := u.fits.inj r m rfl
  have eq := congrArg (fun x => unscale (B (f.pt (old p))) x.2) h
  simp only [named,unscale_inv] at eq
  rwa [← u.ok.lin_inj eq]

theorem wide (h : Supported B) : Wide (paint B) (tint B) := by
  intro f a p t
  by_cases b : p.1 = 0
  · let c := side p.2
    obtain ⟨l,d,e⟩ := line_surj (f.fac c) (f.base c) t
    obtain ⟨s,r,u,k⟩ := h.line (f.dir 0) (f.base 0) (f.dir c) l
      (a.dir_inj.ne (side_ne p.2).symm) d
    have g : Through B f s := ⟨a,r,u⟩
    obtain ⟨X,w⟩ := g.state
    refine ⟨X,g.legal w,?_⟩
    rw [w.top _ b]
    change siteLine (f.fac c) (f.base c) (s.lines (f.dir c)) = _
    rwa [k]
  obtain ⟨z,g⟩ := inner_onto p b t
  obtain ⟨s,r,u,m⟩ := h.row (f.dir 0) (f.base 0) (named B f p z) (away a b)
  have k : Through B f s := ⟨a,r,u⟩
  obtain ⟨X,w⟩ := k.state
  exact ⟨X,k.legal w,(chosen k w b z m).trans g⟩

end Sign

theorem signs : Signs := by
  intro B h
  have a := Sign.white (S := Sign.paint B) ⟨_,Sign.wide h⟩ (fun _ => rfl)
  intro p
  have b : ∀ u w x : Bool, (!u) = false → (u ^^ w) = false → (u ^^ x) = false →
      u = true ∧ w = true ∧ x = true := by decide
  exact b _ _ _ (a p 1) (a p 2) (a p 3)

theorem exclusion : Exclusion := exclusion_of_checks signs endings

end TomarPencil.Uniform
