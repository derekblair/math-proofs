open Finset

namespace CubicWedge
def hits {W : Type*} (left right : W→Fin 3) (i : Fin 3) (w : W) : Prop :=
  left w = i ∨ right w = i

theorem exact_wedge_counts {W : Type*} [Fintype W] (left right : W→Fin 3)
    (hne : ∀ w, left w ≠ right w)
    (two : ∀ i : Fin 3, ((univ : Finset W).filter (fun w => left w=i ∨ right w=i)).card=2) :
    ∀ i : Fin 3, ((univ : Finset W).filter (fun w => left w≠i ∧ right w≠i)).card=1 := by
  classical
  let miss (i : Fin 3) := (univ : Finset W).filter (fun w => left w≠i ∧ right w≠i)
  have comb (i j k : Fin 3) (hij : i≠j) (hik : i≠k) (hjk : j≠k) :
      (miss j).card + (miss k).card=2 := by
    have cover : miss j ∪ miss k = univ.filter (fun w => left w=i ∨ right w=i) := by
      ext w
      simp only [miss,mem_union,mem_filter,mem_univ,true_and]
      have ne := hne w
      have f (u : Fin 3) : u=i ∨ u=j ∨ u=k := by omega
      grind [f (left w),f (right w)]
    have disj : Disjoint (miss j) (miss k) := by
      apply Finset.disjoint_left.mpr
      intro w hj hk
      simp only [miss,mem_filter,mem_univ,true_and] at hj hk
      have ne := hne w
      have f (u : Fin 3) : u=i ∨ u=j ∨ u=k := by omega
      grind [f (left w),f (right w)]
    rw [← card_union_of_disjoint disj,cover,two]
  have a := comb 0 1 2 (by decide) (by decide) (by decide)
  have b := comb 1 0 2 (by decide) (by decide) (by decide)
  have c := comb 2 0 1 (by decide) (by decide) (by decide)
  intro i
  change (miss i).card=1
  have A : (miss 0).card=1 := by omega
  have B : (miss 1).card=1 := by omega
  have C : (miss 2).card=1 := by omega
  fin_cases i <;> first | exact A | exact B | exact C

theorem matching_wedges_eq {W : Type*} [Fintype W] (left right : W→Fin 3)
    (hne : ∀ w, left w ≠ right w)
    (two : ∀ i : Fin 3, ((univ : Finset W).filter (fun w => left w=i ∨ right w=i)).card=2)
    {x y : W}
    (same : (left x=left y ∧ right x=right y) ∨ (left x=right y ∧ right x=left y)) :
    x=y := by
  classical
  have z : ∃ i : Fin 3, left x≠i ∧ right x≠i := by
    have hx := hne x
    by_contra h
    push_neg at h
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    omega
  obtain ⟨i,hL,hR⟩ := z
  let s := (univ : Finset W).filter (fun w => left w≠i ∧ right w≠i)
  have hx : x∈s := by simp [s,hL,hR]
  have hy : y∈s := by
    simp only [s,mem_filter,mem_univ,true_and]
    grind
  obtain ⟨u,hu⟩ := Finset.card_eq_one.mp (exact_wedge_counts left right hne two i)
  change s = {u} at hu
  rw [hu,mem_singleton] at hx hy
  exact hx.trans hy.symm

#print axioms exact_wedge_counts
#print axioms matching_wedges_eq
end CubicWedge
namespace CubicWedge
variable {S V : Type*}

def edge (z : S → V) (R : Equiv.Perm S) (s : S) : Sym2 V :=
   Sym2.mk (z s,z (R s))

abbrev Touches (z : S → V) (R : Equiv.Perm S) (v u : V) :=
   {s : S // z s=v ∧ (z (R.symm s)=u ∨ z (R s)=u)}

theorem edge_bijection (z : S → V) (R : Equiv.Perm S) (v u : V)
    (vu : v ≠ u) (nb : ∀ s, z (R.symm s) ≠ z (R s)) :
    Nonempty (Touches z R v u ≃ {s : S // edge z R s = Sym2.mk (v,u)}) := by
  classical
  let next (x : Touches z R v u) : {s : S // edge z R s = Sym2.mk (v,u)} :=
    ⟨if z (R x.val)=u then x.val else R.symm x.val, by
      by_cases h : z (R x.val)=u
      · simp [h,edge,x.property.1]
      · simp [h,edge,x.property.1,x.property.2.resolve_right h]⟩
  refine ⟨Equiv.ofBijective next ⟨?_,?_⟩⟩
  · intro x y e
    have e0 := congrArg Subtype.val e
    change (if z (R x.val)=u then x.val else R.symm x.val) =
      (if z (R y.val)=u then y.val else R.symm y.val) at e0
    by_cases hx : z (R x.val)=u <;> by_cases hy : z (R y.val)=u
    · exact Subtype.ext (by simpa [hx,hy] using e0)
    · simp [hx,hy] at e0
      have eq : R x.val = y.val := by rw [e0]; simp
      exact False.elim (vu (y.property.1.symm.trans (eq ▸ hx)))
    · simp [hx,hy] at e0
      have eq : R y.val = x.val := by rw [← e0]; simp
      exact False.elim (vu (x.property.1.symm.trans (eq ▸ hy)))
    · exact Subtype.ext (R.symm.injective (by simpa [hx,hy] using e0))
  · intro t
    have hh : (z t.val=v ∧ z (R t.val)=u) ∨ (z t.val=u ∧ z (R t.val)=v) := by
      simpa only [edge,Sym2.eq_iff] using t.property
    rcases hh with ⟨h1,h2⟩|⟨h1,h2⟩
    · exact ⟨⟨t.val,h1,.inr h2⟩,Subtype.ext (by simp [next,h2])⟩
    · let x : Touches z R v u :=
        ⟨R t.val,h2,.inl (by simpa using h1)⟩
      have hn : z (R x.val)≠u := by
        intro h
        exact nb x.val ((show z (R.symm x.val)=u by simpa [x] using h1).trans h.symm)
      exact ⟨x,Subtype.ext (by simp [next,hn,x])⟩

#print axioms edge_bijection
end CubicWedge
namespace CubicWedge
variable {S V : Type*}

theorem unique_at_vertex [Fintype S] [DecidableEq V]
    (z : S→V) (R : Equiv.Perm S) (v : V) (port : Fin 3→V)
    (inj : Function.Injective port) (ne : ∀ i, v≠port i)
    (nbr : ∀ s, z s=v → (∃ i, port i=z (R.symm s)) ∧ (∃ i, port i=z (R s)))
    (nb : ∀ s, z (R.symm s) ≠ z (R s))
    (twice : ∀ i, Fintype.card {s : S // edge z R s=Sym2.mk (v,port i)} = 2)
    {x y : S} (xv : z x=v) (yv : z y=v)
    (same : (z (R.symm x)=z (R.symm y) ∧ z (R x)=z (R y)) ∨
        (z (R.symm x)=z (R y) ∧ z (R x)=z (R.symm y))) :
    x=y := by
  classical
  let W := {s : S // z s=v}
  let left (w : W) := Classical.choose (nbr w.val w.property).1
  let right (w : W) := Classical.choose (nbr w.val w.property).2
  have l (w : W) : port (left w)=z (R.symm w.val) := Classical.choose_spec (nbr w.val w.property).1
  have r (w : W) : port (right w)=z (R w.val) := Classical.choose_spec (nbr w.val w.property).2
  have hne (w : W) : left w≠right w := by
    intro h
    exact nb w.val ((l w).symm.trans ((congrArg port h).trans (r w)))
  have each (i : Fin 3) : ((Finset.univ : Finset W).filter (fun w => left w=i ∨ right w=i)).card=2 := by
    let e : {w : W // left w=i ∨ right w=i} ≃ Touches z R v (port i) := {
      toFun := fun w => ⟨w.val.val,w.val.property,by
        rcases w.property with h|h
        · exact .inl ((l w.val).symm.trans (congrArg port h))
        · exact .inr ((r w.val).symm.trans (congrArg port h))⟩
      invFun := fun s => ⟨⟨s.val,s.property.1⟩,by
        rcases s.property.2 with h|h
        · exact .inl (inj ((l ⟨s.val,s.property.1⟩).trans h))
        · exact .inr (inj ((r ⟨s.val,s.property.1⟩).trans h))⟩
      left_inv := by intro w; rfl
      right_inv := by intro w; rfl }
    obtain ⟨f⟩ := edge_bijection z R v (port i) (ne i) nb
    have h := (Fintype.card_congr (e.trans f)).trans (twice i)
    rwa [Fintype.card_subtype] at h
  let x' : W := ⟨x,xv⟩
  let y' : W := ⟨y,yv⟩
  have same' : (left x'=left y' ∧ right x'=right y') ∨
      (left x'=right y' ∧ right x'=left y') := by
    rcases same with ⟨h1,h2⟩|⟨h1,h2⟩
    · exact .inl ⟨inj ((l x').trans (h1.trans (l y').symm)),
        inj ((r x').trans (h2.trans (r y').symm))⟩
    · exact .inr ⟨inj ((l x').trans (h1.trans (r y').symm)),
        inj ((r x').trans (h2.trans (l y').symm))⟩
  exact congrArg Subtype.val (matching_wedges_eq left right hne each same')

#print axioms unique_at_vertex
end CubicWedge
