import MathProofs.TomarPencil.SignFrame

/-! Localize a global array in any affine frame. A position (0,y)
is the omitted line on side y. A position (u,y) off that triple
represents the cell (u,-uy), and direction j+1 reads side y+uj. -/
namespace TomarPencil.Uniform.Sign
open Finset Mixed Cover

def old (p : Cell) : Cell := (p.1, -(p.1*p.2))
def side (i : Ix) : Col := ⟨i.val+1,by omega⟩
def channel (p : Cell) (d : Col) : Col := if d = 0 then 0 else side (form d p)

def localSign (S : Paint) : Paint := fun p d =>
  if p.1 = 0 then false else S (old p) (channel p d) ^^ decide (d = 0 ∧ p.1 = 2)

def localOff (O : Tint) : Tint := fun p d =>
  if p.1 = 0 then 0 else O (old p) (channel p d)

def Wide (S : Paint) (O : Tint) := ∀ f : Frame, f.Ok →
  Full (localSign (f.change S)) (localOff (f.offsets O))

def Candidate (S : Paint) := ∃ O, Wide S O

variable {S : Paint} {O : Tint}

theorem Wide.move (h : Wide S O) {f} (a : Frame.Ok f) : Wide (f.change S) (f.offsets O) := by
  intro g b
  have t : g.offsets (f.offsets O) = (g.thenDo f).offsets O := by
    funext p d
    simp only [Frame.offsets,Frame.thenDo,nxor]
    rw [ncomm]
  rw [t]
  exact h _ (a.comp b)

theorem Full.invert (h : Full S O) (r : Cell → Bool) :
    Full (fun p d => S p d ^^ r p) O := by
  intro p u
  obtain ⟨X,t,m⟩ := h p (twist (r p) u)
  let Y (q) := twist (r q) (X q)
  refine ⟨Y,?_,by simp [Y,m,twist,ninv]⟩
  have a : ∀ b v d, form d (twist b v) = neg b (form d v) := by decide
  have eq (q d) : read (fun p d => S p d ^^ r p) O Y q d = read S O X q d := by
    simp only [read,Y,a,nxor,ninv]
  intro d q v e w
  rw [eq,eq] at w
  exact t _ _ _ e w

theorem Wide.yflip (h : Wide S O) : Wide (Sign.yflip S) O := by
  intro f a
  have e : localSign (f.change (Sign.yflip S)) = (fun p d =>
      localSign (f.change S) p d ^^ (if p.1 = 0 then false else S (f.pt (old p)) 0)) := by
    funext p d
    simp only [localSign,Frame.change,Sign.yflip]
    split
    · rfl
    exact (by decide : ∀ i j k : Bool, (i ^^ j ^^ k) = (i ^^ k ^^ j)) _ _ _
  rw [e]
  exact (h f a).invert _

theorem Candidate.move (h : Candidate S) {f} (a : Frame.Ok f) :
    Candidate (Sign.yflip (f.change S)) := by
  obtain ⟨O,t⟩ := h
  exact ⟨_,(t.move a).yflip⟩

theorem Candidate.possible (h : Candidate S) {f} (a : Frame.Ok f) :
    Possible (localSign (f.change S)) := by
  obtain ⟨O,t⟩ := h
  exact ⟨_,t f a⟩

end TomarPencil.Uniform.Sign
