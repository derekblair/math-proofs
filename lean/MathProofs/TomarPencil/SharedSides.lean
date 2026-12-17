import MathProofs.TomarPencil.MixedCoupling

/-! At a shared side triple the two occurrences of x in the first
square leave just one possible symbol for its occurrence in the
second. This forces equality at the right arms. -/
namespace TomarPencil.TD.Skeleton.Selection
open Finset
variable {P L : Type*} [DecidableEq P] [DecidableEq L] {T : TD P L}
  {S : T.Skeleton} {U V Y : Finset P} {D : Finset (Finset P)} {o : P}
  {Q M : S.Selection U D o} {x e b f : P} {l m : L}

def JoinAt (Q M : S.Selection U D o) (V Y : Finset P) : Prop :=
  Disjoint Q.rows M.rows ∧ Y ∈ D ∧ V ∈ Q.sides ∧ V ∈ M.sides ∧
    (∀ l ∈ Q.rows, S.marksIn V Y l = 1) ∧ (∀ l ∈ M.rows, S.marksIn V Y l = 1)

theorem JoinAt.symm (j : Q.JoinAt M V Y) : M.JoinAt Q V Y :=
  ⟨j.1.symm,j.2.1,j.2.2.2.1,j.2.2.1,j.2.2.2.2.2,j.2.2.2.2.1⟩

theorem join_v (Q : S.Selection U D o) : Q.JoinAt Q.rev Q.V Q.I := by
  refine ⟨disjoint_left.mpr ?_,Q.i,by simp [sides],by simp [sides,rev],
    fun _ h => (Q.mem_rows.mp h).2.2.1,fun _ h => (Q.rev.mem_rows.mp h).2.2.1⟩
  intro l a b
  have p := (Q.positions (Q.subset_rows a)).2.1
  have i := (Q.mem_rows.mp a).2.2.2.1
  have j : S.marksIn Q.W Q.H l = 1 := (Q.rev.mem_rows.mp b).2.2.2.1
  omega

theorem join_w (Q : S.Selection U D o) : Q.JoinAt Q.rev.turn Q.W Q.J := by
  refine ⟨disjoint_left.mpr ?_,Q.j,by simp [sides],by simp [sides,turn,rev],
    fun _ h => (Q.mem_rows.mp h).2.2.2.1,fun _ h => (Q.rev.turn.mem_rows.mp h).2.2.2.1⟩
  intro l a b
  have p := (Q.positions (Q.subset_rows a)).1
  have i := (Q.mem_rows.mp a).2.2.1
  have j : S.marksIn Q.V Q.H l = 1 := (Q.rev.turn.mem_rows.mp b).2.2.1
  omega

theorem join_x (Q : S.Selection U D o) : Q.JoinAt Q.rev.turn.turn Q.X Q.H := by
  refine ⟨disjoint_left.mpr ?_,Q.h,by simp [sides],by simp [sides,turn,rev],
    fun _ h => (Q.mem_rows.mp h).2.2.2.2,fun _ h => (Q.rev.turn.turn.mem_rows.mp h).2.2.2.2⟩
  intro l a b
  have p := (Q.positions (Q.subset_rows a)).1
  have i := (Q.mem_rows.mp a).2.2.1
  have j : S.marksIn Q.V Q.J l = 1 := (Q.rev.turn.turn.mem_rows.mp b).2.2.1
  omega

omit [DecidableEq L] in
theorem agree_symm (h : V ∈ T.agreements l m) : V ∈ T.agreements m l := by
  obtain ⟨v,x,a,b,c⟩ := agrees h
  exact agree_col v a c b

omit [DecidableEq L] in
theorem agree_trans (r : m ∈ T.rows) {n : L} (i : V ∈ T.agreements l m)
    (j : V ∈ T.agreements m n) : V ∈ T.agreements l n := by
  obtain ⟨v,x,a,b,c⟩ := agrees i
  obtain ⟨_,y,d,g,h⟩ := agrees j
  exact agree_col v a b ((same_symbol r v d a g c) ▸ h)

namespace Corner
variable (A : Q.Corner x e) (B : M.Corner b f)

theorem third_value (v : V ∈ Q.sides) (h : Y ∈ D)
    (s : ∀ l ∈ Q.rows, S.marksIn V Y l = 1) :
    ∀ z ∈ V ∩ Y, z ∈ T.symbols A.H ∨ z ∈ T.symbols A.Lft ∨ z ∈ T.symbols A.Rgt := by
  have d := (Q.side_col v).1
  obtain ⟨n,u⟩ := mem_erase.mp d
  obtain ⟨I⟩ := Q.parts.small _ h
  obtain ⟨i,p,a⟩ := (touches (Q.subset_rows A.h) d).mpr (s _ A.h)
  obtain ⟨j,q,c⟩ := (touches (Q.subset_rows A.lt) d).mpr (s _ A.lt)
  obtain ⟨k,r,g⟩ := (touches (Q.subset_rows A.rt) d).mpr (s _ A.rt)
  have ij : i ≠ j := fun e => A.far_left _ v (agree_col u (mem_inter.mp p).1 a (e.symm ▸ c))
  have ik : i ≠ k := fun e => A.far_right _ v (agree_col u (mem_inter.mp p).1 a (e.symm ▸ g))
  have jk : j ≠ k := fun e => Q.no_agreement A.lt A.rt A.edge
    (agree_col u (mem_inter.mp q).1 c (e.symm ▸ g))
  have all : ({i,j,k} : Finset P) = V ∩ Y :=
    eq_of_subset_of_card_le (insert_subset p (insert_subset q (singleton_subset_iff.mpr r)))
      (by rw [I.three _ u n]; simp [ij,ik,jk])
  intro z m
  rw [← all] at m
  simp only [mem_insert,mem_singleton] at m
  rcases m with rfl|rfl|rfl <;> tauto

theorem shared_right (j : Q.JoinAt M V Y) (h : x = B.y) :
    V ∈ T.agreements A.Rgt B.Rgt := by
  obtain ⟨d,i,v,_,s,g⟩ := j
  obtain ⟨t,n⟩ := Q.side_col v
  have u := (mem_erase.mp Q.quad.u).2
  have w := (mem_erase.mp t).2
  obtain ⟨z,p,k⟩ := (touches (M.subset_rows B.rt) t).mpr (g _ B.rt)
  have bad (l) (a : l ∈ Q.rows) (b : x ∈ T.symbols l) (c : z ∈ T.symbols l) : False := by
    have eq := (T.orthogonal _ u _ w n.symm _ A.common _ (mem_inter.mp p).1).unique
      ⟨Q.subset_rows a,b,c⟩ ⟨M.subset_rows B.rt,h.symm ▸ B.ry,k⟩
    exact disjoint_left.mp d a (eq.symm ▸ B.rt)
  have z' := A.third_value v i s z p
  exact agree_col w (mem_inter.mp p).1
    ((z'.resolve_left (bad _ A.h A.hx)).resolve_left (bad _ A.lt A.lx)) k

end Corner
end TomarPencil.TD.Skeleton.Selection
