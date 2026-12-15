import MathProofs.TomarPencil.Exceptions

/-! Cut the eight-type list in half. The first two exclusions use all
three packets. The other two use two exceptional pairs in one grid. -/
namespace TomarPencil
open Finset Columns Tiles Patterns
variable {P L : Type*} [DecidableEq P] [DecidableEq L]
variable {B : Board P L} {T : Test}

namespace Board.Frame
variable (F : B.Frame T)
include F

theorem exclude_cycle (h : T.codes ∈ cycles) : False := by
  obtain ⟨a,_,k⟩ := cycle_read _ h
  obtain ⟨l,nd,sub,rest,e⟩ := F.extract k
  obtain ⟨x,_,rfl,ex,e⟩ := List.map_eq_cons_iff.mp e
  obtain ⟨y,_,rfl,ey,e⟩ := List.map_eq_cons_iff.mp e
  obtain ⟨z,l,rfl,ez,e⟩ := List.map_eq_cons_iff.mp e
  have nl : l = [] := List.map_eq_nil_iff.mp e
  subst l
  simp only [stamp,Prod.mk.injEq] at ex ey ez
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at nd
  have hx := sub x (by simp)
  have hy := sub y (by simp)
  have hz := sub z (by simp)
  have eq (u) (hu : u ∈ B.Z) :
      (B.deficit F.p u + tag x u = 1 + tag y u) ∧
      (B.deficit F.q u + tag y u = 1 + tag z u) ∧
      (B.deficit F.r u + tag z u = 1 + tag x u) := by
    by_cases j : u ∈ [x,y,z]
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at j
      rcases j with rfl | rfl | rfl <;>
        simp [tag,ex.2.1,ex.2.2.1,ex.2.2.2,ey.2.1,ey.2.2.1,ey.2.2.2,
          ez.2.1,ez.2.2.1,ez.2.2.2,nd.1.1,nd.1.2,nd.2.1,Ne.symm nd.1.1,
          Ne.symm nd.1.2,Ne.symm nd.2.1]
    obtain ⟨i,v,w⟩ := rest _ hu j
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at j
    simp [tag,i,v,w,Ne.symm j.1,Ne.symm j.2.1,Ne.symm j.2.2]
  obtain ⟨d,f,g⟩ := F.diff
  have p := F.h.single_contact d f g hx hz nd.1.2 ex.2.1 ez.2.1
    (fun u k => (eq u k).2.1) (fun u k => (eq u k).2.2)
  have q := F.h.single_contact g d.symm f.symm hy hx (Ne.symm nd.1.1) ey.2.2.1 ex.2.2.1
    (fun u k => (eq u k).2.2) (fun u k => (eq u k).1)
  have r := F.h.single_contact f.symm g.symm d hz hy (Ne.symm nd.2.1) ez.2.2.2 ey.2.2.2
    (fun u k => (eq u k).1) (fun u k => (eq u k).2.1)
  have n (i) := F.apart_idx (p := i) nd.2.1 (ey.1.trans ez.1.symm)
  have u := p.resolve_right (n _)
  have v := r.resolve_left (fun a => n _ a.swap)
  rcases q with k|k
  · exact g (Together.unique F.h.valid nd.1.1 k.swap v)
  exact d (Together.unique F.h.valid nd.1.2 u k.swap)

theorem exclude_double (h : T.codes ∈ doubles) : False := by
  obtain ⟨a,ha,k⟩ := double_read _ h
  obtain ⟨l,nd,sub,rest,e⟩ := F.extract k
  obtain ⟨x,_,rfl,ex,e⟩ := List.map_eq_cons_iff.mp e
  obtain ⟨z,_,rfl,ez,e⟩ := List.map_eq_cons_iff.mp e
  obtain ⟨t,_,rfl,et,e⟩ := List.map_eq_cons_iff.mp e
  obtain ⟨w,_,rfl,ew,e⟩ := List.map_eq_cons_iff.mp e
  obtain ⟨y,l,rfl,ey,e⟩ := List.map_eq_cons_iff.mp e
  have nl : l = [] := List.map_eq_nil_iff.mp e
  subst l
  simp only [stamp,Prod.mk.injEq] at ex ez et ew ey
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at nd
  have hx := sub x (by simp)
  have hz := sub z (by simp)
  have ht := sub t (by simp)
  have hw := sub w (by simp)
  have eq (u) (hu : u ∈ B.Z) : B.deficit F.r u + tag z u + tag t u =
      1 + tag x u + tag w u := by
    by_cases j : u ∈ [x,z,t,w,y]
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at j
      have xz := nd.1.1
      have xt := nd.1.2.1
      have xw := nd.1.2.2.1
      have zt := nd.2.1.1
      have zw := nd.2.1.2.1
      have tw := nd.2.2.1.1
      rcases j with rfl | rfl | rfl | rfl | rfl <;>
        simp [tag,ex.2.2.2,ez.2.2.2,et.2.2.2,ew.2.2.2,ey.2.2.2,xz,xt,xw,zt,zw,tw,
          Ne.symm xz,Ne.symm xt,Ne.symm xw,Ne.symm zt,Ne.symm zw,Ne.symm tw,
          nd.1.2.2.2,nd.2.1.2.2,nd.2.2.1.2,nd.2.2.2.1]
    have v := (rest _ hu j).2.2
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at j
    simp [tag,v,Ne.symm j.1,Ne.symm j.2.1,Ne.symm j.2.2.1,Ne.symm j.2.2.2.1]
  obtain ⟨d,f,g⟩ := F.diff
  have avoid : ¬ B.Together F.p x w := by
    rintro ⟨l,hl,i,j⟩
    have k := (F.h.bounds _ _ f _ hl).2
    rw [F.h.valid.ends_eq hl i j nd.1.2.2.1,sum_insert (by simp [nd.1.2.2.1]),
      sum_singleton,ex.2.2.2,ew.2.2.2] at k
    contradiction
  obtain ⟨u,v⟩ := F.h.double_contact d f g hx hz ht hw nd.1.1 nd.1.2.1 nd.1.2.2.1
    nd.2.1.2.1 nd.2.2.1.1 ex.2.1 ez.2.1 et.2.1 ew.2.1 eq
    (F.apart_idx nd.2.1.1 (ez.1.trans et.1.symm)) avoid
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl | rfl
  · exact u.elim (F.apart_idx nd.1.1 (ex.1.trans ez.1.symm))
      (F.apart_idx nd.1.2.1 (ex.1.trans et.1.symm))
  exact v.elim (F.apart_idx nd.2.1.2.1 (ez.1.trans ew.1.symm))
    (F.apart_idx nd.2.2.1.1 (et.1.trans ew.1.symm))

end Board.Frame

namespace Tiles
def remaining : List TypeCode := [
  (1573958,25168065,2550143010), (1082469,16812194,2550143010),
  (591972,16812194,268473379), (591972,8457346,134287427)]

theorem four_count : remaining.length = 4 := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 15000000 in
theorem split_four : ∀ t ∈ candidates, separated t = true → ∃ p ∈ orders,
    act p t ∈ remaining ∨ (∃ s ∈ (cycles ++ doubles), s ∈ ordered p t) ∨
      ∃ T ∈ tests, T.codes ∈ ordered p t := by decide +kernel
end Tiles

namespace Board.Sieved
theorem four (h : B.Sieved) : ∃ t ∈ remaining, B.HasType t := by
  obtain ⟨t,ht,hm⟩ := h.pattern
  obtain ⟨p,hp,hp'⟩ := split_four _ ht (h.separated_parts hm)
  obtain ⟨X,Y,Z,e,rfl⟩ := hm
  have x := h.signature_eq (U := X) (by simp [e]) hp
  have y := h.signature_eq (U := Y) (by simp [e]) hp
  have z := h.signature_eq (U := Z) (by simp [e]) hp
  rcases hp' with a|⟨s,hs,k⟩|⟨T,hT,k⟩
  · refine ⟨_,a,p,hp,X,Y,Z,e,?_⟩
    rw [x,y,z]
    rfl
  · have fail (U V W) (t : B.parts = {U,V,W})
        (r : s = (B.signature p U,B.signature p V,B.signature p W)) : False := by
      have F : B.Frame (Test.mk s 0 []) := ⟨h,p.1,p.2.1,p.2.2,hp,U,V,W,t,r⟩
      exact (List.mem_append.mp hs).elim F.exclude_cycle F.exclude_double
    change s ∈ shuffles (relabel p (B.code X)) (relabel p (B.code Y)) (relabel p (B.code Z)) at k
    rw [← x,← y,← z] at k
    simp only [shuffles,List.mem_cons,List.not_mem_nil,or_false] at k
    exfalso
    rcases k with k|k|k|k|k|k
    all_goals apply fail _ _ _ _ k
    all_goals first | exact e | (ext u; rw [e]; simp only [mem_insert,mem_singleton]; tauto)
  exact (h.reject hp e hT (by rw [x,y,z]; exact k)).elim

end Board.Sieved

def FourCensus (P L : Type*) [DecidableEq P] [DecidableEq L] (tables : List Entry) : Prop :=
  ∀ t ∈ remaining, ∀ B : Board P L, B.Sieved → B.HasType t →
    ∃ e ∈ tables, ∃ key choose dirs, B.Listed key choose e.choices dirs

theorem eight_of_four {tables : List Entry} (h : FourCensus P L tables) :
    EightCensus P L tables := by
  intro _ _ B hb _
  obtain ⟨t,ht,k⟩ := hb.four
  exact h t ht B hb k

end TomarPencil
