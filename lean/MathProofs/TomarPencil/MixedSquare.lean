import MathProofs.TomarPencil.MarkedSide

/-! Fix three different labels on the three side columns.
A row through the common marked triple meets at least one of
these side triples. A row of the specified square meets all three. -/
namespace TomarPencil.TD.Skeleton
open Finset
variable {P L : Type*} [DecidableEq P] [DecidableEq L] {T : TD P L}

structure Selection (S : T.Skeleton) (U : Finset P) (D : Finset (Finset P)) (o : P) where
  V : Finset P
  W : Finset P
  X : Finset P
  quad : S.Quad U V W X
  I : Finset P
  J : Finset P
  H : Finset P
  i : I ∈ D
  j : J ∈ D
  h : H ∈ D
  ij : I ≠ J
  ih : I ≠ H
  jh : J ≠ H
  parts : T.Pieces S.extra U D
  lines : ∀ Y ∈ D, ∀ C ∈ S.cols, S.Straight Y C o

namespace Selection
variable {S : T.Skeleton} {U : Finset P} {D : Finset (Finset P)} {o : P}
  (Q : S.Selection U D o) {l : L} {R : Finset L}

def inSquare (l : L) :=
  l ∈ T.rows ∧ S.marksIn U Q.I l = 0 ∧
    S.marksIn Q.V Q.I l = 1 ∧ S.marksIn Q.W Q.J l = 1 ∧ S.marksIn Q.X Q.H l = 1

def weight3 (l : L) :=
  S.marksIn Q.V Q.I l + S.marksIn Q.W Q.J l + S.marksIn Q.X Q.H l

theorem shared {Y} (t : Y ∈ D) : U ∩ Q.I = U ∩ Y := by
  by_cases n : Q.I = Y
  · rw [n]
  exact (Q.parts.parts _ Q.i _ t n).1

theorem through_common (k : l ∈ T.rows) :
    S.marksIn U Q.I l ≤ Q.weight3 l := by
  by_cases z : S.marksIn U Q.I l = 0
  · exact z.le.trans (Nat.zero_le _)
  obtain ⟨y,hy⟩ := card_pos.mp (Nat.pos_of_ne_zero z)
  obtain ⟨g,v⟩ := mem_inter.mp hy
  rw [S.trace _ k] at g
  have u := mem_erase.mp Q.quad.u
  have w := mem_erase.mp Q.quad.v
  obtain ⟨x,hx⟩ := card_pos.mp
    (show 0 < (T.symbols l ∩ Q.V).card by rw [T.one _ k _ w.2]; decide)
  obtain ⟨a,b⟩ := mem_inter.mp hx
  obtain ⟨Y,t,r⟩ := mem_biUnion.mp (show x ∈ D.biUnion (fun J => Q.V ∩ J) by
    rw [Q.parts.covers ⟨w.2,w.1,Q.quad.uv.symm⟩]; exact b)
  obtain ⟨A⟩ := Q.parts.small _ t
  obtain ⟨m,⟨e,c,d⟩,_⟩ := A.pairs _ u.2 u.1 _ w.2 w.1 Q.quad.uv _
    ((Q.shared t) ▸ v) _ r
  have eq := (T.orthogonal _ u.2 _ w.2 Q.quad.uv _ (mem_inter.mp v).1 _ b).unique
    ⟨k,(mem_inter.mp g).1,a⟩ ⟨A.sub e,c,d⟩
  subst m
  apply (mark_bound Q.quad.u k).trans
  have all : D = {Q.I,Q.J,Q.H} :=
    (eq_of_subset_of_card_le (insert_subset Q.i (insert_subset Q.j (singleton_subset_iff.mpr Q.h)))
      (by rw [Q.parts.card]; simp [Q.ij,Q.ih,Q.jh])).symm
  rw [all,mem_insert,mem_insert,mem_singleton] at t
  unfold weight3
  rcases t with rfl|rfl|rfl
  · rw [marks_one Q.quad.v k A e]; omega
  · rw [marks_one Q.quad.w k A e]; omega
  rw [marks_one Q.quad.x k A e]; omega

def pickup (R : Finset L) : Finset L :=
  R.filter (fun l => S.marksIn Q.V Q.I l = 1 ∧ S.marksIn Q.W Q.J l = 1 ∧
    S.marksIn Q.X Q.H l = 1 ∧ S.marksIn U Q.I l = 0)

theorem picks (t : l ∈ R) (k : Q.inSquare l) : l ∈ Q.pickup R :=
  mem_filter.mpr ⟨t,k.2.2.1,k.2.2.2.1,k.2.2.2.2,k.2.1⟩

theorem payoff (hr : R ∈ S.candidates) :
    3*(Q.pickup R).card + ∑ l ∈ R, S.marksIn U Q.I l ≤ ∑ l ∈ R, Q.weight3 l := by
  have t : 3*(Q.pickup R).card = ∑ l ∈ Q.pickup R, 3 := by simp [Nat.mul_comm]
  rw [t,pickup,sum_filter,← sum_add_distrib]
  refine sum_le_sum fun l hl => ?_
  split
  · rename_i a
    unfold weight3
    rw [a.1,a.2.1,a.2.2.1,a.2.2.2]
  rw [zero_add]
  exact Q.through_common ((S.row_set hr).1 hl)

end Selection
end TomarPencil.TD.Skeleton
