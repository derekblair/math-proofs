import MathProofs.CompressedJump.Round
import MathProofs.CompressedJump.Batch

/-! # Greedy walks on a fixed active set -/
namespace CompressedJump.Scheduler
open Batch
variable {α : Type*}

def after (ban : Bool) (x : α) : Option α := if ban then some x else none

def Pick (R : α → α → Prop) (A : List α) (p : Option α) (f : α → Int) (x : α) :=
  x ∈ A ∧ p ≠ some x ∧ ∀ y ∈ A, p ≠ some y →
    f y < f x ∨ (f y = f x ∧ R y x)

structure Top (A : List α) (f : α → Int) (H : Int) (T : List α) : Prop where
  nd : T.Nodup
  mem : ∀ x, x ∈ T ↔ x ∈ A ∧ f x = H
  bound : ∀ x ∈ A, f x ≤ H

variable {A T : List α} {f : α → Int} {H : Int} {R : α → α → Prop}
    {ban : Bool} {p : Option α} {x : α}

theorem Top.sub (t : Top A f H T) : T ⊆ A :=
  fun _ m => ((t.mem _).mp m).1

theorem Top.hit (t : Top A f H T) (pick : Pick R A p f x)
    (free : ∃ a ∈ T, p ≠ some a) :
    x ∈ T ∧ ∀ b ∈ T, p ≠ some b → R b x := by
  obtain ⟨a,m,ap⟩ := free
  obtain ⟨ma,ha⟩ := (t.mem _).mp m
  have hx := t.bound _ pick.1
  have cmp := pick.2.2 _ ma ap
  have eq : f x = H := by omega
  refine ⟨(t.mem _).mpr ⟨pick.1,eq⟩,fun b hb bp => ?_⟩
  obtain ⟨mb,eb⟩ := (t.mem _).mp hb
  exact ((pick.2.2 b mb bp).resolve_left (by omega)).2

theorem room (nd : T.Nodup) (many : 2 ≤ T.length) (p : Option α) :
    ∃ a ∈ T, p ≠ some a := by
  cases T with
  | nil => simp at many
  | cons a t =>
    cases t with
    | nil => simp at many
    | cons b t =>
      by_cases h : p = some a
      · have ne : a ≠ b := fun eq => (List.nodup_cons.mp nd).1 (by simp [eq])
        exact ⟨b,by simp,by simp [h,ne]⟩
      · exact ⟨a,by simp,h⟩

variable [DecidableEq α]

def Walk (R : α → α → Prop) (ban : Bool) (A : List α) :
    Option α → (α → Int) → List α → Prop
  | _, _, [] => True
  | p, f, a :: w => Pick R A p f a ∧ Walk R ban A (after ban a) (spend f [a]) w

theorem use_one (f : α → Int) (a b : α) :
    spend f [a] b = if a = b then f b - 1 else f b := by
  by_cases eq : a = b <;> simp [spend,eq]

theorem Top.pop (t : Top A f H T) (m : x ∈ T) :
    Top A (spend f [x]) H (T.erase x) := by
  refine ⟨t.nd.erase _,fun a => ?_,fun a ha => ?_⟩
  · by_cases eq : x = a
    · subst a
      have e := ((t.mem _).mp m).2
      simp [t.nd.not_mem_erase,use_one,e]; omega
    · rw [List.mem_erase_of_ne (Ne.symm eq),t.mem,use_one,ite_eq_right eq]
  · have := t.bound _ ha
    rw [use_one]; split <;> omega

omit [DecidableEq α] in
theorem stop_cons (ban : Bool) (x : α) {s : List α} (ne : s ≠ []) :
    stop ban (x :: s) = stop ban s := by
  cases s with
  | nil => contradiction
  | cons => rfl

theorem extract {w : List α} (walk : Walk R ban A p f w)
    (t : Top A f H T) (free : ∃ a ∈ T, p ≠ some a)
    (len : T.length ≤ w.length) :
    ∃ u v, w = u ++ v ∧ u.Perm T ∧ Block R p u ∧
      Walk R ban A (stop ban u) (spend f u) v := by
  generalize ndef : w.length = n
  induction n generalizing p f w T with
  | zero =>
    obtain ⟨a,ha,_⟩ := free
    have := List.length_pos_of_mem ha
    omega
  | succ n ih =>
    cases w with
    | nil => simp at ndef
    | cons x w =>
      rw [Walk] at walk
      obtain ⟨m,best⟩ := t.hit walk.1 free
      have e := List.perm_cons_erase m
      have nt := t.nd.not_mem_erase (a := x)
      by_cases empty : T.erase x = []
      · rw [empty] at e
        exact ⟨[x],w,rfl,e.symm,by simp [Block,walk.1.2.1],walk.2⟩
      obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil _ empty
      have ap (a : α) (ma : a ∈ T.erase x) : after ban x ≠ some a := by
        have ne : x ≠ a := fun h => nt (h.symm ▸ ma)
        simp [after,ne]
      have l := e.length_eq
      rw [List.length_cons] at l len ndef
      obtain ⟨s,v,ev,es,bs,rest⟩ := ih walk.2 (t.pop m) ⟨a,ha,ap _ ha⟩ (by omega) (by omega)
      have sn : s ≠ [] := List.ne_nil_of_mem (es.symm.subset ha)
      refine ⟨x :: s,v,by rw [ev]; rfl,(es.cons _).trans e.symm,?_,?_⟩
      · rw [Block]
        refine ⟨walk.1.2.1,fun y hy => best _ (List.mem_of_mem_erase (es.subset hy)),?_⟩
        cases s with
        | nil => exact .nil
        | cons y s =>
          rw [Block] at bs
          exact List.pairwise_cons.mpr ⟨fun z hz =>
            bs.2.1 _ hz (ap _ (es.subset (List.mem_cons_of_mem _ hz))),bs.2.2⟩
      · rw [stop_cons _ _ sn,show x :: s = [x] ++ s by rfl,spend_append]
        exact rest

theorem Top.advance (t : Top A f H T) (nd : A.Nodup) {u : List α} (e : u.Perm T) :
    ∃ U, Top A (spend f u) (H-1) U ∧ T ⊆ U ∧ (U = T ∨ T.length < U.length) := by
  let U := A.filter (fun x => decide (spend f u x = H-1))
  have top : Top A (spend f u) (H-1) U := by
    refine ⟨nd.filter _,by simp [U],fun a ma => ?_⟩
    have bound := t.bound a ma
    by_cases eq : f a = H
    · have m := (t.mem a).mpr ⟨ma,eq⟩
      simp [spend,e.count_eq,t.nd.count_of_mem m,eq]
    · unfold spend; omega
  have sub : T ⊆ U := by
    intro a m
    obtain ⟨ma,eq⟩ := (t.mem _).mp m
    exact (top.mem _).mpr ⟨ma,by simp [spend,e.count_eq,t.nd.count_of_mem m,eq]⟩
  by_cases lt : T.length < U.length
  · exact ⟨U,top,sub,.inr lt⟩
  have rev : U ⊆ T := by
    intro y hy
    by_contra out
    have d := (List.nodup_cons.mpr ⟨out,t.nd⟩).length_le_of_subset (l₂ := U) (by
      intro z hz; rcases List.mem_cons.mp hz with rfl | h
      · exact hy
      · exact sub h)
    rw [List.length_cons] at d; omega
  exact ⟨T,⟨t.nd,fun a => (show a ∈ T ↔ a ∈ U from ⟨@sub a,@rev a⟩).trans (top.mem a),
    top.bound⟩,List.Subset.refl _,.inl rfl⟩

end CompressedJump.Scheduler
