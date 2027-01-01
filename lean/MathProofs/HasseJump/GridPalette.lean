import MathProofs.HasseJump.CliqueBatch
import MathProofs.HasseJump.SlotColours
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod

/-! # A palette independent of the number of values

Introduce one entire value class at a time. Each block has lower and
upper colours in two banks. A reverse contact that requires unequal
values can be added exactly when its ends are in different banks.
-/

namespace HasseJump.Clique.Grid
open Term Finset

variable {V B X : Type}

private abbrev Dye (B : Type) := Option (B × Bool × Bool)

private def retire : Dye B → Dye B
  | none => none
  | some (i,u,_) => some (i,u,false)

private def wire (F : B → B → Prop) : Dye B → Dye B → Prop
  | some (i,u,p), some (j,w,q) =>
    u = false ∧ w = true ∧ (i = j ∨ F i j ∨ (F j i ∧ p ≠ q))
  | _, _ => False

private theorem wire_ne (F : B → B → Prop) (i : Dye B) : ¬ wire F i i := by
  cases i with
  | none => exact id
  | some q =>
    rcases q with ⟨i,u,p⟩
    intro h
    rw [wire] at h
    exact Bool.false_ne_true (h.1.symm.trans h.2.1)

private theorem isolates [DecidableEq V] [DecidableEq B] (k : V → Dye B) (s : Finset V) :
    ∃ t : Term V (Dye B), t.Valid ∧ t.verts = s ∧
      (∀ a ∈ s, t.color a = k a) ∧ ∀ a c, ¬ t.edge true a c := by
  induction s using Finset.induction_on with
  | empty => exact ⟨.empty none,trivial,rfl,by simp,fun _ _ => id⟩
  | @insert x s hx ih =>
    obtain ⟨t,ok,supp,col,absent⟩ := ih
    refine ⟨.fork (.leaf x (k x)) t,⟨trivial,ok,?_⟩,?_,?_,?_⟩
    · simp [verts,supp,hx]
    · rw [verts,verts,supp,singleton_union]
    · intro a ha
      by_cases e : a = x
      · subst a
        simp [color,verts]
      · rw [color,verts,ite_eq_right (show a ∉ ({x} : Finset V) from
          fun h => e (mem_singleton.mp h))]
        exact col a ((mem_insert.mp ha).resolve_left e)
    · intro a c
      simp [edge,absent]

private theorem finish [DecidableEq V] [Fintype B] [DecidableEq B]
    (F : B → B → Prop) (t : Term V (Dye B)) (valid : t.Valid) :
    ∃ u : Term V (Dye B), u.Valid ∧ u.verts = t.verts ∧
      (∀ a, u.color a = retire (t.color a)) ∧
      ∀ a c, u.edge true a c ↔ t.edge true a c ∨ wire F (t.color a) (t.color c) := by
  classical
  let ps := (univ.filter fun p : Dye B × Dye B => wire F p.1 p.2).toList
  have mem (p : Dye B × Dye B) : p ∈ ps ↔ wire F p.1 p.2 := by simp [ps]
  have ne (p : Dye B × Dye B) (hp : p ∈ ps) : p.1 ≠ p.2 := by
    have h := (mem p).mp hp
    intro e
    rw [e] at h
    exact wire_ne F _ h
  have add := links_spec ps ne t valid
  have idem (i : Dye B) : retire (retire i) = retire i := by
    cases i with
    | none => rfl
    | some q => rcases q with ⟨i,u,p⟩; rfl
  have paint := paints_spec retire idem univ.toList (by simp) _ add.valid
  refine ⟨_,paint.valid,paint.support.trans add.support,?_,?_⟩
  · intro a
    rw [paint.colors,add.colors]
  · intro a c
    rw [paint.arcs,add.arcs,mem]

variable [Fintype V] [DecidableEq V] [Fintype B] [DecidableEq B] [DecidableEq X]
  (b : V → B) (v : V → X) (up : V → Bool) (F : B → B → Prop) (R : V → V → Prop)
  (h : ∀ a c, R a c ↔ up a = false ∧ up c = true ∧
    (b a = b c ∨ F (b a) (b c) ∨ (F (b c) (b a) ∧ v a ≠ v c)))

include h in
private theorem batches (s : Finset X) :
    ∃ t : Term V (Dye B), t.Valid ∧ (∀ a, a ∈ t.verts ↔ v a ∈ s) ∧
      (∀ a ∈ t.verts, t.color a = some (b a,up a,false)) ∧
      ∀ a ∈ t.verts, ∀ c ∈ t.verts, t.edge true a c ↔ R a c := by
  induction s using Finset.induction_on with
  | empty => exact ⟨.empty none,trivial,by simp [verts],by simp [verts],by simp [verts]⟩
  | @insert x s fresh ih =>
    obtain ⟨t,ok,supp,col,arcs⟩ := ih
    let A := univ.filter fun a => v a = x
    obtain ⟨u,valid,hu,cu,absent⟩ := isolates (B := B) (fun a => some (b a,up a,true)) A
    have batch (a) : a ∈ u.verts ↔ v a = x := by simp [hu,A]
    have old (a) (ha : a ∈ t.verts) : v a ≠ x := fun eq =>
      fresh (eq ▸ (supp a).mp ha)
    let w := fork t u
    have good : w.Valid := ⟨ok,valid,fun a ha m => old a ha ((batch a).mp m)⟩
    have inside (a) : a ∈ w.verts ↔ a ∈ t.verts ∨ a ∈ u.verts := mem_union
    have tag (a) (ha : a ∈ w.verts) : w.color a = some (b a,up a,decide (v a = x)) := by
      rw [show w = fork t u from rfl,color]
      by_cases m : a ∈ t.verts
      · rw [ite_eq_left m,col a m,decide_eq_false (old a m)]
      · have n := ((inside a).mp ha).resolve_left m
        rw [ite_eq_right m,cu a (hu ▸ n),decide_eq_true ((batch a).mp n)]
    obtain ⟨z,vz,sz,cz,ez⟩ := finish F w good
    refine ⟨z,vz,?_,?_,?_⟩
    · intro a
      rw [sz,inside,supp,batch,mem_insert,or_comm]
    · intro a ha
      rw [sz] at ha
      rw [cz,tag a ha] <;> rfl
    · intro a ha c hc
      rw [sz] at ha hc
      rw [ez,tag a ha,tag c hc]
      change ((a ∈ t.verts ∧ c ∈ t.verts ∧ t.edge true a c) ∨
        (a ∈ u.verts ∧ c ∈ u.verts ∧ u.edge true a c)) ∨
        (up a = false ∧ up c = true ∧ (b a = b c ∨ F (b a) (b c) ∨
          (F (b c) (b a) ∧ decide (v a = x) ≠ decide (v c = x)))) ↔ R a c
      constructor
      · rintro ((⟨m,n,e⟩ | ⟨_,_,e⟩) | ⟨l,r,g⟩)
        · exact (arcs a m c n).mp e
        · exact (absent a c e).elim
        · refine (h a c).mpr ⟨l,r,?_⟩
          rcases g with e | e | ⟨f,ne⟩
          · exact .inl e
          · exact .inr (.inl e)
          · exact .inr (.inr ⟨f,fun eq => ne (by rw [eq])⟩)
      · intro e
        by_cases m : a ∈ t.verts ∧ c ∈ t.verts
        · exact .inl (.inl ⟨m.1,m.2,(arcs a m.1 c m.2).mpr e⟩)
        obtain ⟨l,r,g⟩ := (h a c).mp e
        refine .inr ⟨l,r,?_⟩
        rcases g with eq | f | ⟨f,ne⟩
        · exact .inl eq
        · exact .inr (.inl f)
        · refine .inr (.inr ⟨f,?_⟩)
          by_cases i : v a = x
          · have j : v c ≠ x := fun j => ne (i.trans j.symm)
            rw [decide_eq_true i,decide_eq_false j]
            decide
          · have ma := ((inside a).mp ha).resolve_right (mt (batch a).mp i)
            have j := (batch c).mp (((inside c).mp hc).resolve_left (fun mc => m ⟨ma,mc⟩))
            rw [decide_eq_false i,decide_eq_true j]
            decide

include h in
/-- The bound also covers empty inputs and arbitrary multiplicities
of the same block, side and value. No finiteness of `X` is needed. -/
theorem palette :
    ∃ t : Term V (Fin (4 * Fintype.card B + 1)), t.Presents true R := by
  obtain ⟨t,ok,supp,_,arcs⟩ := batches b v up F R h (univ.image v)
  have full (a) : a ∈ t.verts := (supp a).mpr (mem_image_of_mem v (mem_univ _))
  have pres : t.Presents true R := ⟨ok,full,fun a c => arcs a (full a) c (full c)⟩
  have card : Fintype.card (Dye B) = 4 * Fintype.card B + 1 := by
    simp only [Dye,Fintype.card_option,Fintype.card_prod,Fintype.card_bool]
    ring
  exact ⟨_,Slots.Syntax.Compiler.number_presents (Fintype.equivFinOfCardEq card).injective pres⟩

end HasseJump.Clique.Grid
