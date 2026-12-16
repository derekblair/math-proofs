import MathProofs.TomarPencil.MixedTransfer

/-! Coupling without numbering the symbols. In the next square exactly
one class repeats x, one repeats e and one travels in the same spread.
These are different classes. Consequently the first repeats y and
the second repeats c. -/
namespace TomarPencil.TD.Skeleton.Selection
open Finset
variable {P L : Type*} [DecidableEq P] [DecidableEq L] {T : TD P L}
  {S : T.Skeleton} {U : Finset P} {D : Finset (Finset P)} {o : P}
  {Q : S.Selection U D o} {x e : P} {F : Finset (Finset L)}

namespace Corner
variable (A : Q.Corner x e) (B : Q.turn.Layout)

theorem paired_next (p : S.Packing U D o F) (q : Q.turn.Mixed) :
    ∃ k : ↥Q.turn.heavy, x ≠ k.val ∧ e ≠ B.name k ∧ A.c ≠ (B.cell k).c ∧ A.y ≠ (B.cell k).y := by
  classical
  have pack := p
  obtain ⟨_,_,_,sub,_,_,_,_,cover⟩ := p
  have j : (A.Lft,A.Rgt) ∈ Q.inside S.targets :=
    mem_filter.mpr ⟨A.edge,Q.mem_rows.mp A.lt,Q.mem_rows.mp A.rt⟩
  obtain ⟨R,r,h,_,d,_⟩ := cover Q _ j
  obtain ⟨u,v,_⟩ := TD.pair_iff.mp h
  obtain ⟨k,z⟩ := B.take_rows pack r q (by omega)
  rcases z with ⟨w,_⟩|⟨_,a,b⟩
  · omega
  exact ⟨k,A.apart_labels (B.cell k) (sub r) (complete_row u (Q.subset_rows A.lt))
    (complete_row v (Q.subset_rows A.rt)) a b⟩

theorem coupled_next (p : S.Packing U D o F) (q : Q.turn.Mixed) :
    (∃ i : ↥Q.turn.heavy, x = i.val ∧ A.y = (B.cell i).y) ∧ (∃ j, e = B.name j ∧ A.c = (B.cell j).c) := by
  classical
  have hx : x ∈ Q.turn.heavy := by
    rw [Q.heavy_turn]
    exact mem_filter.mpr ⟨Q.common_out A.h A.common A.hx,A.dx⟩
  let i : ↥Q.turn.heavy := ⟨x,hx⟩
  have he : e ∈ univ.image B.name := by
    rw [B.names q,Q.doubles_turn]
    exact mem_filter.mpr ⟨A.extra,A.de⟩
  obtain ⟨j,_,hj⟩ := mem_image.mp he
  obtain ⟨k,xk,ek,ck,yk⟩ := A.paired_next B p q
  obtain ⟨ei,ci⟩ := (A.latin (B.cell i)).1 rfl
  obtain ⟨_,yj⟩ := (A.latin (B.cell j)).2 hj.symm
  have ij : i ≠ j := fun h => ei (h.symm ▸ hj.symm)
  have ik : i ≠ k := fun h => xk (congrArg Subtype.val h)
  have jk : j ≠ k := fun h => ek (hj.symm.trans (congrArg B.name h))
  have all : ({i,j,k} : Finset ↥Q.turn.heavy) = univ :=
    eq_of_subset_of_card_le (subset_univ _) (by
      rw [card_univ,Fintype.card_coe,Q.turn.heavy_card q]
      simp [ij,ik,jk])
  have cases (t : ↥Q.turn.heavy) : t = i ∨ t = j ∨ t = k := by
    have h := mem_univ t
    rw [← all] at h
    simpa only [mem_insert,mem_singleton] using h
  obtain ⟨u,b,_⟩ := B.contains_singleton q ((Q.turn_freq (.inl A.other)).trans A.sy)
  obtain ⟨v,_,c⟩ := B.contains_singleton q ((Q.turn_freq (.inr A.simple)).trans A.sc)
  have hx := b A.other
  have he := c A.simple
  have ui : u = i := by
    rcases cases u with h|h|h
    · exact h
    · exact (yj (h ▸ hx)).elim
    exact (yk (h ▸ hx)).elim
  have vj : v = j := by
    rcases cases v with h|h|h
    · exact (ci (h ▸ he)).elim
    · exact h
    exact (ck (h ▸ he)).elim
  exact ⟨⟨i,rfl,ui ▸ hx⟩,⟨j,hj.symm,vj ▸ he⟩⟩

end Corner

def Coupled (Q : S.Selection U D o) : Prop :=
  ∀ x e, ∀ A : Q.Corner x e, ∀ B : Q.turn.Layout,
    (∃ i : ↥Q.turn.heavy, x = i.val ∧ A.y = (B.cell i).y) ∧ (∃ j, e = B.name j ∧ A.c = (B.cell j).c)

theorem couple_cycle (p : S.Packing U D o F) (h : Q.cycle ThreePairs) : Q.cycle Coupled :=
  ⟨fun _ _ A B => A.coupled_next B p h.2.1.1,fun _ _ A B => A.coupled_next B p h.2.2.1,
    fun _ _ A B => A.coupled_next B p h.1.1⟩

end TomarPencil.TD.Skeleton.Selection
