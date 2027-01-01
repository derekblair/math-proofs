import MathProofs.HasseJump.BagLeafLayoutProject

/-! # One simultaneous contraction for a separator with several exceptions

For each exception reserve a disjoint connected set outside the child.
It must touch the whole separator and have no neighbours on the retained
open side. Unused deleted vertices keep their names. The map is total,
so its fibres include singleton retired names and may also be empty.
-/

namespace HasseJump.Frontier.Detour.Leaf.Port.Price.Nested
open Finset

variable {n : ℕ} {H : Fin n → Fin n → Bool} {U V X E : Area n}
  {C : Fin n → Area n} {x y z : Fin n}

def saturate (H : Fin n → Fin n → Bool) (X : Area n) (x y : Fin n) : Bool :=
  H x y || decide (x ∈ X ∧ y ∈ X ∧ x ≠ y)

theorem saturate_iff :
    saturate H X x y = true ↔ H x y = true ∨ (x ∈ X ∧ y ∈ X ∧ x ≠ y) := by
  simp [saturate]

theorem saturate_sym (sym : ∀ i j, H i j = H j i) (i j : Fin n) :
    saturate H X i j = saturate H X j i := by
  apply Bool.eq_iff_iff.mpr
  rw [saturate_iff,saturate_iff,sym i j]
  exact or_congr Iff.rfl ⟨fun h => ⟨h.2.1,h.1,h.2.2.symm⟩,
    fun h => ⟨h.2.1,h.1,h.2.2.symm⟩⟩

structure Donors (H : Fin n → Fin n → Bool) (U V X E : Area n)
    (C : Fin n → Area n) : Prop where
  sub : V ⊆ U
  cut : X ⊆ V
  exceptions : E ⊆ X
  clique : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → x ∉ E → y ∉ E → H x y = true
  apart : ∀ z ∈ E, ∀ w ∈ E, z ≠ w → Disjoint (C z) (C w)
  out : ∀ z ∈ E, C z ⊆ U \ V
  con : ∀ z ∈ E, ConnectedSet (fun i j => H i j = true) (C z)
  full : ∀ z ∈ E, ∀ x ∈ X, ∃ i ∈ C z, H i x = true
  border : ∀ z ∈ E, ∀ i ∈ C z, ∀ j ∈ V, H i j = true → j ∈ X

noncomputable def contract (E : Area n) (C : Fin n → Area n) (x : Fin n) : Fin n :=
  if h : ∃ z ∈ E, x ∈ C z then h.choose else x

theorem contract_cases :
    contract E C x = x ∨ (contract E C x ∈ E ∧ x ∈ C (contract E C x)) := by
  unfold contract
  split
  · rename_i h
    exact .inr h.choose_spec
  exact .inl rfl

namespace Donors

variable (d : Donors H U V X E C)
include d

theorem send (hz : z ∈ E) (hx : x ∈ C z) : contract E C x = z := by
  have hit : ∃ w ∈ E, x ∈ C w := ⟨z,hz,hx⟩
  rw [contract,dite_eq_left hit]
  by_contra ne
  exact disjoint_left.mp (d.apart _ hit.choose_spec.1 z hz ne) hit.choose_spec.2 hx

theorem stays (hx : x ∈ V) : contract E C x = x := by
  rcases contract_cases (E := E) (C := C) (x := x) with eq | ⟨h,m⟩
  · exact eq
  exact ((mem_sdiff.mp (d.out _ h m)).2 hx).elim

theorem live (x : Fin n) (hx : contract E C x ∈ V) : x ∈ U := by
  rcases contract_cases (E := E) (C := C) (x := x) with eq | ⟨h,m⟩
  · exact d.sub (eq ▸ hx)
  exact (mem_sdiff.mp (d.out _ h m)).1

theorem fibres : ConnectedFibres (induced H U) (contract E C) := by
  intro z P start closed y hy
  obtain ⟨x,hx,px⟩ := start
  have fx := (mem_filter.mp hx).2
  have fy := (mem_filter.mp hy).2
  have casesF (i : Fin n) (e : contract E C i = z) : i = z ∨ (z ∈ E ∧ i ∈ C z) := by
    rcases contract_cases (E := E) (C := C) (x := i) with same | moved
    · exact .inl (same.symm.trans e)
    exact .inr (e ▸ moved)
  by_cases hz : z ∈ E
  · have vz := d.cut (d.exceptions hz)
    have mz : z ∈ univ.filter (fun t => contract E C t = z) := mem_filter.mpr
      ⟨mem_univ _,d.stays vz⟩
    have member (i : Fin n) (hi : i ∈ C z) :
        i ∈ univ.filter (fun t => contract E C t = z) :=
      mem_filter.mpr ⟨mem_univ _,d.send hz hi⟩
    have inU (i : Fin n) (hi : i ∈ C z) : i ∈ U := (mem_sdiff.mp (d.out _ hz hi)).1
    have spread (i : Fin n) (hi : i ∈ C z) (pi : P i) : ∀ j ∈ C z, P j := by
      refine d.con z hz P ⟨i,hi,pi⟩ ?_
      intro a ma b mb pa e
      exact closed a (member a ma) b (member b mb) pa
        (e.imp (fun h => induced_iff.mpr ⟨inU a ma,inU b mb,h⟩)
               (fun h => induced_iff.mpr ⟨inU b mb,inU a ma,h⟩))
    obtain ⟨i,hi,iz⟩ := d.full _ hz _ (d.exceptions hz)
    have edge := induced_iff.mpr ⟨inU i hi,d.sub vz,iz⟩
    have pi : P i := by
      rcases casesF x fx with eq | m
      · exact closed z mz i (member i hi) (eq ▸ px) (.inr edge)
      exact spread x m.2 px i hi
    rcases casesF y fy with eq | m
    · exact eq.symm ▸ closed i (member i hi) z mz pi (.inl edge)
    exact spread i hi pi y m.2
  have ax := (casesF x fx).resolve_right (fun p => hz p.1)
  have ay := (casesF y fy).resolve_right (fun p => hz p.1)
  exact (ax.trans ay.symm) ▸ px

theorem projection (sym : ∀ i j, H i j = H j i) :
    Projection (induced H U) (saturate H X) V (contract E C) := by
  refine ⟨⟨d.fibres,?_⟩,fun _ m => d.stays m,?_⟩
  · intro a ma b mb e
    have direct (h : H a b = true) :
        ∃ i j, contract E C i = a ∧ contract E C j = b ∧ induced H U i j = true :=
      ⟨a,b,d.stays ma,d.stays mb,induced_iff.mpr ⟨d.sub ma,d.sub mb,h⟩⟩
    rcases saturate_iff.mp e with h | ⟨xa,xb,ne⟩
    · exact direct h
    by_cases ea : a ∈ E
    · obtain ⟨i,hi,ib⟩ := d.full a ea b xb
      exact ⟨i,b,d.send ea hi,d.stays mb,induced_iff.mpr
        ⟨(mem_sdiff.mp (d.out a ea hi)).1,d.sub mb,ib⟩⟩
    by_cases eb : b ∈ E
    · obtain ⟨j,hj,ja⟩ := d.full b eb a xa
      exact ⟨a,j,d.stays ma,d.send eb hj,induced_iff.mpr
        ⟨d.sub ma,(mem_sdiff.mp (d.out b eb hj)).1,(sym a j).trans ja⟩⟩
    exact direct (d.clique a xa b xb ne ea eb)
  intro a b ma mb ne edge
  have ab := (induced_iff.mp edge).2.2
  apply saturate_iff.mpr
  rcases contract_cases (E := E) (C := C) (x := a) with ea | ⟨ea,ha⟩ <;>
    rcases contract_cases (E := E) (C := C) (x := b) with eb | ⟨eb,hb⟩
  · left
    rwa [ea,eb]
  · right
    exact ⟨ea.symm ▸ d.border _ eb b hb a (ea ▸ ma) ((sym b a).trans ab),d.exceptions eb,ne⟩
  · right
    exact ⟨d.exceptions ea,eb.symm ▸ d.border _ ea a ha b (eb ▸ mb) ab,ne⟩
  exact .inr ⟨d.exceptions ea,d.exceptions eb,ne⟩

end Donors

end HasseJump.Frontier.Detour.Leaf.Port.Price.Nested
