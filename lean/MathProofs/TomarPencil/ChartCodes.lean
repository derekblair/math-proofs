import MathProofs.TomarPencil.ChartNames

/-! A numbered entry has a witness in the physical side triple.
Equalities of entries express agreement in the indicated column. -/
namespace TomarPencil.TD.Skeleton.Selection
open Finset TomarPencil.Mixed
variable {P L : Type*} [DecidableEq P] [DecidableEq L] {T : TD P L}
  {S : T.Skeleton} {U : Finset P} {D : Finset (Finset P)} {o : P}
  {Q M : S.Selection U D o} {t : L} {F : Finset (Finset L)}


variable {V Y : Finset P} {u : Numbering (V ∩ Y)} {l m : L} {i j : ℕ}

def Code (T : TD P L) {W : Finset P} (u : Numbering W) (l : L) (i : ℕ) :=
  ∃ z ∈ W, z ∈ T.symbols l ∧ i = u.code z

omit [DecidableEq L] in
theorem Code.move (h : Code T u l i) (r : l ∈ T.rows) (v : V ∈ T.agreements l m) :
    Code T u m i := by
  obtain ⟨x,a,b,c⟩ := h
  obtain ⟨w,y,d,f,g⟩ := agrees v
  exact ⟨x,a,(same_symbol r w d (mem_inter.mp a).1 f b) ▸ g,c⟩

omit [DecidableEq L] in
theorem Code.iff (h : Code T u l i) (k : Code T u m j) (v : V ∈ T.columns)
    (r : l ∈ T.rows) (s : m ∈ T.rows) : i = j ↔ V ∈ T.agreements l m := by
  constructor
  · intro eq
    obtain ⟨x,a,b,rfl⟩ := h
    obtain ⟨y,d,f,rfl⟩ := k
    exact agree_col v (mem_inter.mp a).1 b ((u.inj a d eq).symm ▸ f)
  intro t
  obtain ⟨x,a,b,rfl⟩ := h.move r t
  obtain ⟨y,d,f,rfl⟩ := k
  exact congrArg u.code (same_symbol s v (mem_inter.mp a).1 (mem_inter.mp d).1 b f)

omit [DecidableEq L] in
theorem Code.small {W : Finset P} {n : Numbering W} (h : Code T n l i) : i < 3 := by
  obtain ⟨x,a,_,rfl⟩ := h
  exact n.bound x a

theorem Corner.read_hub {x e : P} (A : Q.Corner x e) (v : V ∈ Q.sides)
    (s : ∀ m ∈ Q.rows, S.marksIn V Y m = 1)
    (r : Code T u A.Rgt i) (a : Code T u A.Lft j) :
    u.point ((6 - (i+j)) % 3) ∈ T.symbols A.H := by
  obtain ⟨p,b,d,rfl⟩ := r
  obtain ⟨q,c,f,rfl⟩ := a
  have col := (Q.side_col v).1
  have w := (mem_erase.mp col).2
  obtain ⟨z,m,g⟩ := (touches (Q.subset_rows A.h) col).mpr (s _ A.h)
  have pq : p ≠ q := fun eq =>
    Q.no_agreement A.lt A.rt A.edge (agree_col w (mem_inter.mp c).1 f (eq ▸ d))
  have pz : p ≠ z := fun eq =>
    A.far_right _ v (agree_col w (mem_inter.mp m).1 g (eq ▸ d))
  have qz : q ≠ z := fun eq =>
    A.far_left _ v (agree_col w (mem_inter.mp m).1 g (eq ▸ f))
  rw [u.hub b c m pq pz qz]
  exact g

namespace Pairing
variable (B : Q.Pairing)

def zone (Q : S.Selection U D o) (k l : Ix) :=
  Q.sideAt (slot k l) ∩ Q.markAt (diag k l)

structure Tile (B : Q.Pairing) (k l : Ix) where
  num : Numbering (zone Q k l)
  r : Ix → ℕ
  a : Ix → ℕ
  b : Ix → ℕ
  pattern : array3 r ∈ TomarPencil.Mixed.patterns
  first : ∀ i, Code T num (B.left.cell k i).Rgt (r i)
  second : ∀ i, Code T num (B.right.cell l i).Rgt (r i)
  atA : ∀ i, Code T num (B.left.cell k i).Lft (a i)
  atB : ∀ i, Code T num (B.right.cell l i).Lft (b i)

theorem tile_exists (k l : Ix) : Nonempty (B.Tile k l) := by
  have h := Q.joint k l
  obtain ⟨_,y,v,w,s,t⟩ := h
  have col := ((Q.front k).side_col v).1
  obtain ⟨n,u⟩ := mem_erase.mp col
  obtain ⟨M⟩ := Q.parts.small _ y
  have size : (zone Q k l).card = 3 := M.three _ u n
  have readA (m) (r : m ∈ (Q.front k).rows) :
      ∃ z ∈ zone Q k l, z ∈ T.symbols m :=
    (touches ((Q.front k).subset_rows r) col).mpr (s _ r)
  have readB (m) (r : m ∈ (Q.back l).rows) :
      ∃ z ∈ zone Q k l, z ∈ T.symbols m :=
    (touches ((Q.back l).subset_rows r) col).mpr (t _ r)
  choose x hx px using fun i => readA _ (B.left.cell k i).rt
  choose a ha pa using fun i => readA _ (B.left.cell k i).lt
  choose b hb pb using fun i => readB _ (B.right.cell l i).lt
  obtain ⟨num,g⟩ := TomarPencil.Mixed.normalize size (hx 0) (hx 1) (hx 2)
  have r (i) : Code T num (B.left.cell k i).Rgt (num.code (x i)) := ⟨x i,hx i,px i,rfl⟩
  refine ⟨⟨num,num.code ∘ x,num.code ∘ a,num.code ∘ b,g,r,?_,
    fun i => ⟨a i,ha i,pa i,rfl⟩,fun i => ⟨b i,hb i,pb i,rfl⟩⟩⟩
  exact fun i => (r i).move ((Q.front k).subset_rows (B.left.cell k i).rt)
    ((B.left.cell k i).shared_right (B.right.cell l i) (Q.joint k l) (B.shared l i))

noncomputable def tile (k l : Ix) := (B.tile_exists k l).some
noncomputable def r (k l : Ix) := (B.tile k l).r
noncomputable def aGrid (k l : Ix) := (B.tile k l).a
noncomputable def bGrid (l k : Ix) := (B.tile k l).b

end Pairing
end TomarPencil.TD.Skeleton.Selection
