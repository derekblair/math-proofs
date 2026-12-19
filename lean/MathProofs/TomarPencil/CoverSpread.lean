import MathProofs.TomarPencil.CoverView

/-! Compatibility gives a partition into transversals. A valid spread
gives a ten-block exact cover meeting each class in at most one row. -/
namespace TomarPencil.Uniform.Cover
open Finset

def group (E : Fifth) (e : Cell) := (univ.filter (fun x => E x = e)).image num

def bundle (s : Spread) := s.rows.image num ∪ univ.image (fun c => lin c (s.lines c))

variable {B : Board} {T : Table} {E : Fifth} {s : Spread} {e : Cell} {x : Row} {c : Col} {l : Line}

theorem grouped {i : ℕ} : i ∈ group E e ↔ ∃ x, E x = e ∧ num x = i := by
  simp [group]

theorem group_num : num x ∈ group E e ↔ E x = e := by
  simp [grouped,num_inj.eq_iff]

theorem group_unique (E : Fifth) (i) (h : i < 81) : ∃! e, i ∈ group E e := by
  obtain ⟨x,rfl⟩ := num_surj _ h
  exact ⟨E x,group_num.mpr rfl,fun _ m => (group_num.mp m).symm⟩

theorem onto (p : Compatible T E) (e c y) : ∃ x, E x = e ∧ entry T c x = y := by
  let f (x : Row) : Row := (E x,entry T c x)
  have inj : Function.Injective f := fun x y h =>
    p _ _ c (congrArg Prod.fst h) (congrArg Prod.snd h)
  obtain ⟨x,g⟩ := (Finite.surjective_of_injective inj) (e,y)
  exact ⟨x,congrArg Prod.fst g,congrArg Prod.snd g⟩

theorem group_card (p : Compatible T E) (e) : (group E e).card = 9 := by
  let A := univ.filter (fun x => E x = e)
  have inj : Set.InjOn (entry T 0) A := by
    intro x a y b h
    exact p x y 0 ((mem_filter.mp a).2.trans (mem_filter.mp b).2.symm) h
  have eq : A.image (entry T 0) = univ := by
    apply eq_univ_iff_forall.mpr
    intro y
    obtain ⟨x,t,u⟩ := onto p e 0 y
    exact mem_image.mpr ⟨_,mem_filter.mpr ⟨mem_univ _,t⟩,u⟩
  rw [group,card_image_of_injective _ num_inj]
  change A.card = 9
  rw [← card_image_iff.mpr inj,eq]
  decide

theorem bundle_num : num x ∈ bundle s ↔ x ∈ s.rows := by
  simp [bundle,num_inj.eq_iff,Ne.symm (different _ _ _)]

theorem bundle_lin : lin c l ∈ bundle s ↔ s.lines c = l := by
  simp [bundle,different,lin_eq]

theorem bundle_card (f : Fits T s) : (bundle s).card = 10 := by
  have d : Disjoint (s.rows.image num) (univ.image fun c => lin c (s.lines c)) := by
    rw [disjoint_left]
    intro i a b
    obtain ⟨x,_,rfl⟩ := mem_image.mp a
    obtain ⟨c,_,h⟩ := mem_image.mp b
    exact different _ _ _ h.symm
  have inj : Function.Injective (fun c => lin c (s.lines c)) := fun _ _ h => (lin_eq.mp h).1
  rw [bundle,card_union_of_disjoint d,card_image_of_injective _ num_inj,
    card_image_of_injective _ inj,f.six]
  decide

theorem bundle_single (h : Valid T E s) (e) : ¬ Twin (group E e) (bundle s) := by
  rintro ⟨i,a,j,b,d,m,n⟩
  obtain ⟨x,u,rfl⟩ := grouped.mp a
  obtain ⟨y,v,rfl⟩ := grouped.mp b
  exact d (congrArg num (h.2 (bundle_num.mp m) (bundle_num.mp n) (u.trans v.symm)))

namespace View
variable (v : View B T)
include v

theorem transversal (p : Compatible T E) (e) : B.T.Exact (group E e) := by
  constructor
  · intro i m
    obtain ⟨x,_,rfl⟩ := grouped.mp m
    exact num_lt x
  intro i b
  obtain ⟨c,y,rfl⟩ := label_surj i b
  obtain ⟨x,t,u⟩ := onto p e c y
  refine ⟨num x,⟨group_num.mpr t,(v.symbol _ _ _).mpr u⟩,?_⟩
  rintro j ⟨a,d⟩
  obtain ⟨z,r,rfl⟩ := grouped.mp a
  exact congrArg num (p z x c (r.trans t.symm) (((v.symbol z c y).mp d).trans u.symm))

theorem spread (f : Fits T s) : B.S.Exact (bundle s) := by
  have split (i) (m : i ∈ bundle s) :
      (∃ x ∈ s.rows, num x = i) ∨ ∃ c, lin c (s.lines c) = i := by
    simpa only [bundle,mem_union,mem_image,mem_univ,true_and] using m
  constructor
  · intro i a
    rcases split i a with ⟨x,_,rfl⟩|⟨c,rfl⟩
    · exact lt_trans (num_lt x) (by decide : 81 < 129)
    exact lin_lt _ _
  intro i k
  change i < 40 at k
  by_cases t : i < 36
  · obtain ⟨c,y,rfl⟩ := label_surj i t
    by_cases h : form (s.lines c).1 y = (s.lines c).2
    · refine ⟨lin c (s.lines c),⟨bundle_lin.mpr rfl,(v.line _ _ _ _).mpr ⟨rfl,h⟩⟩,?_⟩
      rintro j ⟨a,d⟩
      rcases split j a with ⟨x,b,rfl⟩|⟨m,rfl⟩
      · exact (f.avoid x b c (by rw [(v.symbol x c y).mp d,h])).elim
      exact congrArg (fun c => lin c (s.lines c)) ((v.line _ _ _ _).mp d).1
    obtain ⟨x,b,u⟩ := mem_image.mp (show y ∈ s.rows.image (entry T c) by
      rw [f.project]; exact mem_filter.mpr ⟨mem_univ _,h⟩)
    refine ⟨num x,⟨bundle_num.mpr b,(v.symbol _ _ _).mpr u⟩,?_⟩
    rintro j ⟨a,d⟩
    rcases split j a with ⟨z,m,rfl⟩|⟨l,rfl⟩
    · by_contra n
      exact f.symbols _ m _ b (fun e => n (congrArg num e)) c (((v.symbol _ _ _).mp d).trans u.symm)
    obtain ⟨rfl,h'⟩ := (v.line _ _ _ _).mp d
    exact (h h').elim
  obtain ⟨d,rfl⟩ : ∃ d, i = axis d := ⟨⟨i-36,by omega⟩,by simp only [axis]; omega⟩
  obtain ⟨c,h⟩ := Finite.surjective_of_injective f.directions d
  refine ⟨lin c (s.lines c),⟨bundle_lin.mpr rfl,(v.dir _ _ _).mpr h.symm⟩,?_⟩
  rintro j ⟨a,u⟩
  rcases split j a with ⟨x,_,rfl⟩|⟨m,rfl⟩
  · exact (v.no_axis x d u).elim
  exact congrArg (fun c => lin c (s.lines c)) (f.directions
    (((v.dir _ _ _).mp u).symm.trans h.symm))

end View
end TomarPencil.Uniform.Cover
