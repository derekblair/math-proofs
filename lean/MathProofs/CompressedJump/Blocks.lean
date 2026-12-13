import MathProofs.CompressedJump.Alternate
import MathProofs.CompressedJump.Target

/-! # Compressing the run representatives of an antichain -/
namespace CompressedJump
open Pairs
variable {α : Type*}

def Clean : List α → Prop
  | [] | [_] => True
  | a :: b :: w => a ≠ b ∧ Clean (b :: w)

theorem clean_ends (a b : α) (w : List α) :
    Clean (a :: (w ++ [b])) ↔ Fresh a w b := by
  induction w generalizing a with
  | nil => simp [Clean, Fresh]
  | cons x w ih =>
    rw [List.cons_append,Clean,Fresh,ih]

theorem ends (w : List α) (p : Option α) (b : α) : last p (w ++ [b]) = some b := by
  rw [last_append]; rfl

/-- Compress the interior of a word without stutters. On odd length
retain the first interior letter and pair the remaining even part. -/
theorem clean_code [DecidableEq α] (a b : α) (w : List α) (h : Fresh a w b) :
    ∃ c : Code α, Narrow 2 c ∧ c.length ≤ 2*w.dedup.length + 1 ∧
      Fresh a (decode c) b ∧ (decode c).Perm w := by
  by_cases even : w.length = 2*(w.length/2)
  · obtain ⟨c,hc,lc,hf,e⟩ := reassemble a b w _ even h
    exact ⟨c,hc,by omega,hf,e⟩
  cases w with
  | nil => exact (even (by simp)).elim
  | cons x w =>
    rw [List.length_cons] at even
    rw [Fresh] at h
    obtain ⟨c,hc,lc,hf,e⟩ := reassemble x b w (w.length/2) (by omega) h.2
    have size := type_bound (v := x :: w) (u := w) (fun _ hx => List.mem_cons_of_mem _ hx)
    exact ⟨([x],1) :: c,narrow_cons.mpr ⟨by simp,hc⟩,by rw [List.length_cons]; omega,
      ⟨h.1,hf⟩,e.cons x⟩

variable [PartialOrder α] [DecidableLE α]

/-- Two pieces have the same effect on the score in every context. -/
structure Same (u v : List α) : Prop where
  cost : ∀ p, score p u = score p v
  exit : ∀ p, last p u = last p v

theorem Same.refl (w : List α) : Same w w := ⟨fun _ => rfl,fun _ => rfl⟩

theorem Same.trans {u v w : List α} (a : Same u v) (b : Same v w) : Same u w :=
  ⟨fun p => (a.cost p).trans (b.cost p),fun p => (a.exit p).trans (b.exit p)⟩

theorem Same.join {u v s t : List α} (a : Same u v) (b : Same s t) : Same (u ++ s) (v ++ t) :=
  ⟨fun p => by rw [score_append,score_append,a.cost,a.exit,b.cost],
   fun p => by rw [last_append,last_append,a.exit,b.exit]⟩

def Free (w : List α) := ∀ x ∈ w, ∀ y ∈ w, ¬ x < y

omit [DecidableLE α] in
theorem Free.mono {u v : List α} (h : Free v) (sub : u ⊆ v) : Free u :=
  fun x hx y hy => h x (sub hx) y (sub hy)

omit [DecidableLE α] in
theorem Free.legal {u : List α} (h : Free u) : Legal u :=
  List.pairwise_of_forall_mem_list (fun x hx y hy => h y hy x hx)

theorem clean_score (a : α) (w : List α) (h : Clean (a :: w)) (f : Free (a :: w))
    (p : Option α) : score p (a :: w) = edge p a + w.length := by
  induction w generalizing a p with
  | nil => rfl
  | cons b w ih =>
    rw [Clean] at h
    have ab : ¬ a ≤ b := fun he => f a (by simp) b (by simp) (lt_of_le_of_ne he h.1)
    have sub : b :: w ⊆ a :: b :: w := fun _ hx => List.mem_cons_of_mem _ hx
    rw [score_cons, ih b h.2 (f.mono sub), List.length_cons,
      show edge (some a) b = 1 by simp [edge, ab]]
    omega

variable [DecidableEq α]

theorem pack_clean (u : List α) (h : Clean u) (f : Free u) :
    ∃ d : Code α, Narrow 2 d ∧ d.length ≤ 2*u.dedup.length + 3 ∧
      (decode d).Perm u ∧ Same (decode d) u := by
  cases u with
  | nil => exact ⟨[],by simp [Narrow],by simp,.rfl,Same.refl _⟩
  | cons a u =>
    rcases List.eq_nil_or_concat u with rfl | ⟨w,b,he⟩
    · exact ⟨[([a],1)],by simp [Narrow],by simp,.rfl,Same.refl _⟩
    rw [List.concat_eq_append] at he
    subst u
    obtain ⟨c,hc,lc,hf,e⟩ := clean_code a b w ((clean_ends a b w).mp h)
    let d : Code α := ([a],1) :: (c ++ [([b],1)])
    have ds : decode d = a :: (decode c ++ [b]) := by simp [d,copies]
    have perm := (e.append_right [b]).cons a
    have sz := type_bound (u := w) (v := a :: (w ++ [b])) (fun _ hw =>
      List.mem_cons_of_mem _ (List.mem_append_left _ hw))
    refine ⟨d,narrow_cons.mpr ⟨by simp,narrow_append hc (by simp [Narrow])⟩,?_,?_⟩
    · simp only [d,List.length_cons,List.length_append,List.length_nil]; omega
    rw [ds]
    refine ⟨perm, fun p => ?_,fun p => ?_⟩
    · rw [clean_score _ _ ((clean_ends _ _ _).mpr hf) (f.mono perm.subset),clean_score _ _ h f]
      simp [e.length_eq]
    · exact (ends (decode c) (some a) b).trans (ends w (some a) b).symm

/-- Keep one letter per constant run. -/
theorem shrink (u : List α) :
    ∃ v, Clean v ∧ v.Sublist u ∧ u ⊆ v ∧ Same v u := by
  induction u with
  | nil => exact ⟨[],trivial,.slnil,fun _ hx => hx,Same.refl _⟩
  | cons a u ih =>
    obtain ⟨v,hv,sub,cover,eq⟩ := ih
    have eq' : Same (a :: v) (a :: u) := (Same.refl [a]).join eq
    have sub' := sub.cons_cons a
    have cover' : a :: u ⊆ a :: v := by
      intro x hx
      simpa only [List.mem_cons] using (List.mem_cons.mp hx).imp_right (@cover x)
    cases v with
    | nil => exact ⟨[a],trivial,sub',cover',eq'⟩
    | cons b v =>
      by_cases ab : a = b
      · subst b
        refine ⟨a :: v,hv,sub.cons a,?_,Same.trans ?_ eq'⟩
        · intro x hx; simpa using cover' hx
        · exact ⟨fun p => by simp,fun _ => rfl⟩
      exact ⟨a :: b :: v,⟨ab,hv⟩,sub',cover',eq'⟩

end CompressedJump
