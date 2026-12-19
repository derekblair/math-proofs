import MathProofs.TomarPencil.SignCode

/-! The same affine changes of coordinates act on the array of
tables and on the nine sites of the local test. -/
namespace TomarPencil.Uniform.Sign
open Finset Mixed Cover

theorem nfalse (i) : neg false i = i := (by decide : ∀ i, neg false i = i) _
theorem nadd (b i j) : neg b (i+j) = neg b i + neg b j := add_mul _ _ _
theorem nxor (b c i) : neg (b ^^ c) i = neg b (neg c i) :=
  (by decide : ∀ b c i, neg (b ^^ c) i = neg b (neg c i)) _ _ _
theorem ninv (b i) : neg b (neg b i) = i := (by decide : ∀ b i, neg b (neg b i) = i) _ _
theorem ncomm (b c i) : neg b (neg c i) = neg c (neg b i) :=
  (by decide : ∀ b c i, neg b (neg c i) = neg c (neg b i)) _ _ _
theorem ninj (b) : Function.Injective (neg b) :=
  Function.LeftInverse.injective (g := neg b) (ninv b)

structure Frame where
  pt : State
  lin : State
  dir : Col → Col
  fac : Col → Bool

def Frame.base (f : Frame) (d : Col) := form (f.dir d) (f.pt (0,0))

def Frame.Ok (f : Frame) : Prop :=
  (∀ p q, f.pt p = f.pt q → p = q) ∧ (∀ p q, f.lin p = f.lin q → p = q) ∧
  (∀ d e, f.dir d = f.dir e → d = e) ∧ ∀ d p,
    form (f.dir d) (f.lin p) = neg (f.fac d) (form d p) ∧
    form (f.dir d) (f.pt p) = neg (f.fac d) (form d p) + f.base d

instance (f : Frame) : Decidable f.Ok := by unfold Frame.Ok; infer_instance

namespace Frame
variable {f g : Frame}

theorem Ok.pt_inj (h : f.Ok) : Function.Injective f.pt := fun _ _ => h.1 _ _
theorem Ok.lin_inj (h : f.Ok) : Function.Injective f.lin := fun _ _ => h.2.1 _ _
theorem Ok.dir_inj (h : f.Ok) : Function.Injective f.dir := fun _ _ => h.2.2.1 _ _
theorem Ok.linear (h : f.Ok) (d p) : form (f.dir d) (f.lin p) = neg (f.fac d) (form d p) :=
  (h.2.2.2 d p).1
theorem Ok.affine (h : f.Ok) (d p) :
    form (f.dir d) (f.pt p) = neg (f.fac d) (form d p) + f.base d := (h.2.2.2 d p).2

def thenDo (g f : Frame) : Frame :=
  ⟨fun p => f.pt (g.pt p),fun p => f.lin (g.lin p),fun d => f.dir (g.dir d),
    fun d => f.fac (g.dir d) ^^ g.fac d⟩

theorem Ok.comp (a : f.Ok) (b : g.Ok) : (g.thenDo f).Ok := by
  refine ⟨fun _ _ e => b.pt_inj (a.pt_inj e),fun _ _ e => b.lin_inj (a.lin_inj e),
    fun _ _ e => b.dir_inj (a.dir_inj e),fun d p => ?_⟩
  simp only [thenDo,base,a.linear,b.linear,nxor]
  constructor
  · trivial
  rw [a.affine,b.affine,nadd,add_assoc,a.affine]
  rfl

def change (f : Frame) (S : Paint) : Paint := fun p d => S (f.pt p) (f.dir d)
def signs (f : Frame) (S : Paint) : Paint := fun p d => S (f.pt p) (f.dir d) ^^ f.fac d
def offsets (f : Frame) (O : Tint) : Tint := fun p d => neg (f.fac d) (O (f.pt p) (f.dir d))

theorem possible (a : f.Ok) {S} (h : Possible S) : Possible (f.signs S) := by
  classical
  obtain ⟨O,t⟩ := h
  have onto := Finite.surjective_of_injective a.lin_inj
  choose inv r using onto
  refine ⟨fun p d => O (f.pt p) (f.dir d),fun p v => ?_⟩
  obtain ⟨X,l,x⟩ := t (f.pt p) (f.lin v)
  let Y (q) := inv (X (f.pt q))
  refine ⟨Y,?_,a.lin_inj ((r _).trans x)⟩
  have eq (q d) : read (f.signs S) (fun p d => O (f.pt p) (f.dir d)) Y q d =
      read S O X (f.pt q) (f.dir d) := by
    simp only [read,signs,nxor,← a.linear,Y,r]
  intro d q u e b
  rw [eq,eq] at b
  exact a.pt_inj (l _ _ _ (by rw [a.affine,a.affine,e]) b)

end Frame

def twist (b : Bool) (u : Cell) : Cell := (neg b u.1,neg b u.2)

theorem Possible.switch {S} (h : Possible S) (r : Cell → Bool) (l : Col → Ix → Bool) :
    Possible (fun p d => S p d ^^ r p ^^ l d (form d p)) := by
  obtain ⟨O,g⟩ := h
  refine ⟨fun p d => neg (l d (form d p)) (O p d),fun p x => ?_⟩
  obtain ⟨X,t,v⟩ := g p (twist (r p) x)
  let Y (a) := twist (r a) (X a)
  refine ⟨Y,?_,by simp [Y,v,twist,ninv]⟩
  have eq (q d) : read (fun p d => S p d ^^ r p ^^ l d (form d p))
      (fun p d => neg (l d (form d p)) (O p d)) Y q d =
      neg (l d (form d q)) (read S O X q d) := by
    have a : ∀ b u d, form d (twist b u) = neg b (form d u) := by decide
    have b : ∀ i j k u, neg (i ^^ j ^^ k) (neg j u) = neg k (neg i u) := by decide
    simp only [read,Y,a,b,nadd]
  intro d a b e k
  rw [eq,eq,e] at k
  exact t _ _ _ e (ninj _ k)

theorem Possible.normed {S} (h : Possible S) : Possible (norm S) := by
  let r (p) := S p 0 ^^ eraseTop S (p.1,0) 1
  let l (d : Col) (k : Ix) := if d = 0 then eraseTop S (k,0) 1 else yflip S (0,k) d
  have a := h.switch r l
  suffices (fun p d => S p d ^^ r p ^^ l d (form d p)) = norm S by rwa [this] at a
  funext p d
  by_cases e : d = 0
  · subst d
    have c : ∀ i j : Bool, (i ^^ (i ^^ j) ^^ j) = false := by decide
    change (S p 0 ^^ (S p 0 ^^ eraseTop S (p.1,0) 1) ^^ eraseTop S (p.1,0) 1) = false
    exact c _ _
  have c : ∀ i j k l : Bool, (i ^^ (j ^^ k) ^^ l) = (i ^^ j ^^ l ^^ k) := by decide
  simp only [norm,ite_eq_right e,r,l]
  exact c _ _ _ _

end TomarPencil.Uniform.Sign
