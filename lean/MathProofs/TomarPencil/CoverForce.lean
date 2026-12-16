import MathProofs.TomarPencil.CoverSpread

/-! Turn the existential clauses of Passes into the responses used by
the search. In the nine-row clause, meeting in fewer than six rows
supplies a row outside the target. -/
namespace TomarPencil.Uniform.Cover
open Finset
namespace View
variable {B : Board} {T : Table} {E : Fifth} {D : Bag} (v : View B T)

def Clear (E : Fifth) (D : Bag) := ∀ e, ¬ Twin (group E e) D

theorem sep (h : Clear E D) {x y} (a : num x ∈ D) (b : num y ∈ D) (n : num x ≠ num y) :
    E x ≠ E y := fun g => h (E y) ⟨_,group_num.mpr g,_,group_num.mpr rfl,n,a,b⟩

include v
theorem pair (p : Passes T E) (r : Request B D) (h : Clear E D) (size : D.card = 2) :
    ∃ s, Valid T E s ∧ Twin (bundle s) D := by
  obtain ⟨i,a,j,b,n⟩ := one_lt_card.mp (show 1 < D.card by omega)
  have d := r.2.2 i a j b n
  have answer (s) (w : Valid T E s) (u : i ∈ bundle s) (t : j ∈ bundle s) :
      ∃ s, Valid T E s ∧ Twin (bundle s) D := ⟨s,w,i,u,j,t,n,a,b⟩
  have bi := r.2.1 i a
  have bj := r.2.1 j b
  rcases block_kind _ bi with ⟨x,rfl⟩|⟨c,l,rfl⟩ <;>
    rcases block_kind _ bj with ⟨y,rfl⟩|⟨m,k,rfl⟩
  · obtain ⟨s,w,u,t⟩ := p.rows _ _ ⟨sep h a b n,v.apart_rows d⟩
    exact answer s w (bundle_num.mpr u) (bundle_num.mpr t)
  · obtain ⟨s,w,u,t⟩ := p.mixed _ _ _ (v.skip d)
    exact answer s w (bundle_num.mpr u) (bundle_lin.mpr t)
  · rw [Nat.and_comm] at d
    obtain ⟨s,w,u,t⟩ := p.mixed _ _ _ (v.skip d)
    exact answer s w (bundle_lin.mpr t) (bundle_num.mpr u)
  obtain ⟨s,w,u,t⟩ := p.lines _ _ _ _ (v.skew d).1 (v.skew d).2
  exact answer s w (bundle_lin.mpr u) (bundle_lin.mpr t)

theorem nine (p : Passes T E) (r : Request B D) (h : Clear E D) (size : D.card = 9)
    (b : ∀ i ∈ D, i < 81) :
    ∃ s, Valid T E s ∧ Twin (bundle s) D ∧ ∃ i ∈ bundle s, i < 81 ∧ i ∉ D := by
  let A := univ.filter (fun x => num x ∈ D)
  have mem (x) : x ∈ A ↔ num x ∈ D := by simp [A]
  have eq : A.image num = D := by
    ext i
    constructor
    · intro u
      obtain ⟨x,t,rfl⟩ := mem_image.mp u
      exact (mem _).mp t
    intro u
    obtain ⟨x,rfl⟩ := num_surj i (b _ u)
    exact mem_image_of_mem _ ((mem _).mpr u)
  have nineA : A.card = 9 := by rw [← card_image_of_injective _ num_inj,eq,size]
  have apart' : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → apart T E x y := by
    intro x u y t d
    have m := (mem _).mp u
    have n := (mem _).mp t
    exact ⟨sep h m n (num_inj.ne d),v.apart_rows (r.2.2 _ m _ n (num_inj.ne d))⟩
  obtain ⟨s,k,f,g⟩ := p.nine A nineA apart'
  obtain ⟨x,u,y,t,d⟩ := one_lt_card.mp f
  refine ⟨s,k,⟨_,bundle_num.mpr (mem_inter.mp u).1,_,bundle_num.mpr (mem_inter.mp t).1,
    num_inj.ne d,(mem _).mp (mem_inter.mp u).2,(mem _).mp (mem_inter.mp t).2⟩,?_⟩
  have outside : ¬ s.rows ⊆ A := by
    intro sub
    exact g ((congrArg card (inter_eq_left.mpr sub)).trans k.1.six)
  obtain ⟨z,a,n⟩ := not_subset.mp outside
  exact ⟨num z,bundle_num.mpr a,num_lt _,fun l => n ((mem _).mpr l)⟩

def choice (v : View B T) (p : Passes T E) : Choice B where
  fiber := group E
  nine := group_card p.fifth
  exact := v.transversal p.fifth
  unique := group_unique E
  force D r := by
    by_cases a : ∃ e, Twin (group E e) D
    · exact .inl a
    have h : Clear E D := fun e k => a ⟨e,k⟩
    right
    rcases r.1 with d|⟨d,b⟩
    · obtain ⟨s,k,t⟩ := v.pair p r h d
      exact ⟨_,v.spread k.1,bundle_card k.1,bundle_single k,t,by omega⟩
    obtain ⟨s,k,t,o⟩ := v.nine p r h d b
    exact ⟨_,v.spread k.1,bundle_card k.1,bundle_single k,t,fun _ => o⟩

end View
end TomarPencil.Uniform.Cover
