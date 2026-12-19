import MathProofs.TomarPencil.SignWide

/-! Coordinate identities for a change of anchor. The six off-anchor
sites read rows. The three other sites encode the slopes and translated
intercepts of the omitted lines. -/
namespace TomarPencil.Uniform.Sign
open Finset Mixed Cover

def negative (l : Law) (d : Col) :=
  if d = 0 then false else if d = 1 then !l.u else if d = 2 then l.u ^^ l.w else l.u ^^ l.x

def shiftOf (l : Law) (d : Col) : Ix := if d = 2 then l.q else if d = 3 then l.r else 0
def paint (B : Table) : Paint := fun p => negative (B p)
def tint (B : Table) : Tint := fun p => shiftOf (B p)

def unscale (l : Law) (v : Cell) : Cell := (v.1,act l.u v.2)

theorem unscale_inv (l v) : unscale l (unscale l v) = v := by
  have h : ∀ b x, act b (act b x) = x := by decide
  simp [unscale,h]

theorem law_digit (l d z) :
    Law.digit l d (unscale l z) = neg (negative l d) (form d z) + shiftOf l d := by
  obtain ⟨u,w,x,q,r⟩ := l
  exact (by decide +kernel : ∀ u w x q r d z,
    Law.digit ⟨u,w,x,q,r⟩ d (unscale ⟨u,w,x,q,r⟩ z) =
      neg (negative ⟨u,w,x,q,r⟩ d) (form d z) + shiftOf ⟨u,w,x,q,r⟩ d) _ _ _ _ _ _ _

def inner (p z : Cell) : Cell := (p.1*z.1,z.2+p.2*z.1)
def index (d : Col) := modI (d.val-1)
def coord (p : Cell) (d : Col) := if d = 0 then p.1 else index d
def crossing (f : Frame) (c : Col) (i : Ix) := neg (f.fac c) i + f.base c
def siteLine (b : Bool) (a : Ix) (l : Line) : Cell :=
  (-index l.1, neg b (l.2 - index l.1*a))
def edgeLine (f : Frame) (s : Spread) (c : Col) :=
  siteLine (f.fac c) (f.base c) (s.lines (f.dir c))

theorem inner_onto : ∀ p : Cell, p.1 ≠ 0 → ∀ v, ∃ z, inner p z = v := by decide
theorem old_inj : ∀ p q : Cell, p.1 ≠ 0 → old p = old q → p = q := by decide
theorem side_ne : ∀ i, side i ≠ 0 := by decide
theorem side_inj : ∀ i j, side i = side j → i = j := by decide
theorem site_coord : ∀ p : Cell, p.1 ≠ 0 → ∀ d, form (channel p d) (old p) = coord p d := by decide
theorem inner_form : ∀ p : Cell, p.1 ≠ 0 → ∀ z d, form (channel p d) z =
    neg (decide (d = 0 ∧ p.1 = 2)) (form d (inner p z)) := by decide
theorem top_channel : ∀ p : Cell, p.1 = 0 → ∀ d, d ≠ 0 → channel p d = side p.2 := by decide
theorem top_inj : ∀ p q : Cell, p.1 = 0 → q.1 = 0 → ∀ d, d ≠ 0 →
    form d p = form d q → p = q := by decide
theorem same_channel : ∀ p q d, form d p = form d q →
    channel p d = channel q d ∧ coord p d = coord q d := by decide
theorem line_surj : ∀ b a v, ∃ l : Line, l.1 ≠ 0 ∧ siteLine b a l = v := by decide
theorem line_dir : ∀ b a e t (l m : Line), l.1 ≠ 0 → m.1 ≠ 0 →
    form 0 (siteLine b a l) = form 0 (siteLine e t m) → l.1 = m.1 := by decide +kernel
theorem line_read : ∀ b a (l : Line) d x, l.1 ≠ 0 → d ≠ 0 →
    form d (siteLine b a l) = neg b x → form l.1 (neg b (index d)+a,x) = l.2 := by decide +kernel

def named (B : Table) (f : Frame) (p z : Cell) : Row :=
  let a := f.pt (old p)
  (a,unscale (B a) (f.lin z))

def value (B : Table) (f : Frame) :=
  read (localSign (f.change (paint B))) (localOff (f.offsets (tint B)))

variable {f : Frame} {B : Table} {p : Cell} {X : State}

theorem named_first (a : f.Ok) (h : p.1 ≠ 0) (B z d) :
    (entry B (f.dir (channel p d)) (named B f p z)).1 =
      crossing f (channel p d) (coord p d) := by
  simp only [entry,named,a.affine,site_coord _ h,crossing]

theorem named_second (a : f.Ok) (h : p.1 ≠ 0) {z} (e : X p = inner p z) (d) :
    value B f X p d = neg (f.fac (channel p d))
      (entry B (f.dir (channel p d)) (named B f p z)).2 := by
  simp only [value,read,localSign,localOff,ite_eq_right h,Frame.change,paint,Frame.offsets,tint,
    named,entry,law_digit,nadd,a.linear,e,nxor,← inner_form p h]
  rw [ncomm (f.fac _),ninv]

theorem top_value (h : p.1 = 0) (B f X d) : value B f X p d = form d (X p) := by
  simp [value,read,localSign,localOff,h,nfalse]

end TomarPencil.Uniform.Sign
