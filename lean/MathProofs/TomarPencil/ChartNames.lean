import MathProofs.TomarPencil.ChartStrip

/-! One alphabet for both orders. First choose the names of the
singletons, then permute them and the class indices to put the first
Latin square in standard form. -/
namespace TomarPencil.TD.Skeleton.Selection
open Finset TomarPencil.Mixed
variable {P L : Type*} [DecidableEq P] [DecidableEq L] {T : TD P L}
  {S : T.Skeleton} {U : Finset P} {D : Finset (Finset P)} {o : P}
  {Q M : S.Selection U D o} {t : L} {F : Finset (Finset L)}

variable {N : Ix → S.Selection U D o} {C : Ix → P} {A : Strip N}

structure Names (A : Strip N) (C : Ix → P) where
  tag : Ix → Ix → Ix
  latin : LatinMap tag
  spec : ∀ k i, C (tag k i) = (A.cell k i).c

namespace Names
variable (g : Names A C)

noncomputable def E (c : Ix) := A.E 0 (g.latin.inv 0 c)

theorem cohort (k c : Ix) : (N k).Cohort (g.E c) (C c) := by
  have h := A.carry 0 (g.latin.inv 0 c) k
  rw [← g.spec,g.latin.inv_eq] at h
  exact h

theorem match_e (k i : Ix) : g.E (g.tag k i) = A.E k i :=
  (g.cohort k (g.tag k i)).label ⟨_,A.cell k i,(g.spec k i).symm⟩

theorem e_inj : Function.Injective g.E := by
  intro i j h
  have u := A.inj ((A.cell 0 (g.latin.inv 0 i)).x_of_e (A.cell 0 (g.latin.inv 0 j)) h)
  exact (g.latin.inv_eq 0 i).symm.trans ((congrArg (g.tag 0) u).trans (g.latin.inv_eq 0 j))

theorem e_mem (c) : g.E c ∈ S.extra := (A.cell 0 (g.latin.inv 0 c)).extra

theorem e_two (c k) : T.freq (N k).rows (g.E c) = 2 := by
  obtain ⟨_,B,_⟩ := g.cohort k c
  exact B.de

theorem inv_e (k c) : g.E c = A.E k (g.latin.inv k c) := by
  have h := g.match_e k (g.latin.inv k c)
  rw [g.latin.inv_eq] at h
  exact h

theorem inv_c (k c) : C c = (A.cell k (g.latin.inv k c)).c := by
  have h := g.spec k (g.latin.inv k c)
  rw [g.latin.inv_eq] at h
  exact h

end Names

def Alphabet (Q : S.Selection U D o) (C : Ix → P) : Prop :=
  Function.Injective C ∧ ∀ c ∈ S.extra, T.freq Q.rows c = 1 → ∃ i, C i = c

theorem name_strip (A : Strip N) (a : Alphabet Q C)
    (freq : ∀ k, ∀ c ∈ S.extra, T.freq (N k).rows c = 1 → T.freq Q.rows c = 1) :
    Nonempty (Names A C) := by
  have label (k i) := a.2 _ (A.cell k i).simple (freq k _ (A.cell k i).simple (A.cell k i).sc)
  let tag (k i) := (label k i).choose
  have eq (k i) : C (tag k i) = (A.cell k i).c := (label k i).choose_spec
  refine ⟨⟨tag,⟨?_,?_⟩,eq⟩⟩
  · intro k i j e
    exact A.row_inj k ((eq k i).symm.trans ((congrArg C e).trans (eq k j)))
  intro i k l e
  exact A.col_inj i ((eq k i).symm.trans ((congrArg C e).trans (eq l i)))

structure Pairing (Q : S.Selection U D o) where
  left : Strip Q.front
  right : Strip Q.back
  shared : ∀ l i, left.X i = (right.cell l i).y
  C : Ix → P
  alphabet : Alphabet Q C
  a : Names left C
  b : Names right C
  std : a.tag = standardMap

theorem pairing (p : Input Q F) : Nonempty Q.Pairing := by
  obtain ⟨A⟩ := first_strip p
  let C (i) := (A.cell 0 i).c
  have alphabet : Q.Alphabet C :=
    ⟨A.row_inj 0,fun c j e => A.has_c 0 (p.layouts _).some e j⟩
  obtain ⟨g⟩ := name_strip A alphabet (fun k c j e => (Q.rot_freq k j).symm.trans e)
  obtain ⟨u,v,h,t,normal⟩ := g.latin.standardize
  let B := A.rename u h
  have rename : Q.Alphabet (C ∘ v) := by
    refine ⟨alphabet.1.comp t,?_⟩
    intro c i e
    obtain ⟨j,rfl⟩ := alphabet.2 _ i e
    obtain ⟨l,rfl⟩ := to3 t j
    exact ⟨l,rfl⟩
  have spec (k i) : (C ∘ v) (standardMap k i) = (B.cell k i).c := by
    rw [Function.comp_apply,← normal]
    exact g.spec k (u i)
  obtain ⟨R,z⟩ := opposite_strip p B
  obtain ⟨b⟩ := name_strip R rename (by
    intro k c j e
    have one := (Q.rev.rot_freq (flip k) j).symm.trans e
    have eq := Q.extra_freq j
    omega)
  exact ⟨⟨B,R,z,_,rename,⟨standardMap,standard_latin,spec⟩,b,rfl⟩⟩

end TomarPencil.TD.Skeleton.Selection
