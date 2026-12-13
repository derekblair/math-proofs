import MathProofs.CompressedJump.Blocks

/-! # Restoring constant runs without expanding a power -/
namespace CompressedJump
variable {α : Type*} [PartialOrder α] [DecidableLE α]

theorem singleton_power (x : α) (k : Nat) : Same (copies [x] (k+1)) [x] := by
  refine ⟨fun p => ?_,fun p => last_copies p _ _⟩
  rw [score_copies]; simp [last]

variable [DecidableEq α]

/-- Open one copy of one factor. A prefix, a constant power, a suffix
and the remaining whole copies replace that factor. -/
theorem pad_one (c : Code α) (hc : Narrow 2 c) (x : α) (hx : x ∈ decode c) (k : Nat) :
    ∃ d : Code α, Narrow 2 d ∧ d.length ≤ c.length + 3 ∧ Same (decode d) (decode c) ∧
      ∀ y, (decode d).count y = (decode c).count y + (if y = x then k else 0) := by
  obtain ⟨⟨w,n⟩, hf, hm⟩ := List.mem_flatMap.mp hx
  change x ∈ copies w n at hm
  cases n with
  | zero => simp [copies] at hm
  | succ n =>
    have size : w.length ≤ 2 := hc _ hf
    obtain ⟨l,r,hwr⟩ := List.append_of_mem (copies_mem.mp hm)
    obtain ⟨p,s,he⟩ := List.append_of_mem hf
    subst c
    have hp : Narrow 2 p := fun f h => hc f (List.mem_append_left _ h)
    have hs : Narrow 2 s := fun f h => hc f (List.mem_append_right _ (List.mem_cons_of_mem _ h))
    have sizes := size
    rw [hwr, List.length_append,List.length_cons] at sizes
    let d : Code α := p ++ (l,1) :: ([x],k+1) :: (r,1) :: (w,n) :: s
    refine ⟨d,narrow_append hp (narrow_cons.mpr ⟨by omega,narrow_cons.mpr
      ⟨by simp,narrow_cons.mpr ⟨by omega,narrow_cons.mpr ⟨size,hs⟩⟩⟩⟩),?_,?_⟩
    · simp only [d,List.length_append,List.length_cons]; omega
    let pre := decode p ++ l
    let rest := r ++ copies w n ++ decode s
    have old : decode (p ++ (w,n+1) :: s) = pre ++ [x] ++ rest := by
      rw [decode_append,decode_cons,copies_front]
      simp only [hwr, pre,rest,List.append_assoc,List.cons_append,List.nil_append]
    have new : decode d = pre ++ copies [x] (k+1) ++ rest := by
      simp only [d,decode_append,decode_cons,pre,rest,List.append_assoc]
      simp [copies]
    rw [old,new]
    refine ⟨((Same.refl pre).join (singleton_power x k)).join (Same.refl rest), fun y => ?_⟩
    by_cases eq : y = x
    · subst y; simp only [List.count_append, copies_count, ite_true]; simp; omega
    · simp [copies_count, eq, Ne.symm eq]

theorem restore (w : List α) (types : List α) (c : Code α) (hc : Narrow 2 c)
    (cover : w ⊆ decode c) (small : ∀ y, (decode c).count y ≤ w.count y)
    (fixed : ∀ y, y ∉ types → (decode c).count y = w.count y) :
    ∃ d : Code α, Narrow 2 d ∧ d.length ≤ c.length + 3*types.length ∧
      Same (decode d) (decode c) ∧ (decode d).Perm w := by
  induction types generalizing c with
  | nil =>
    exact ⟨c,hc,by simp,Same.refl _,List.perm_iff_count.mpr fun y => fixed y (by simp)⟩
  | cons x types ih =>
    by_cases hx : x ∈ w
    · obtain ⟨e,he,le,se,ce⟩ := pad_one c hc x (cover hx) (w.count x - (decode c).count x)
      have cx : (decode e).count x = w.count x := by
        rw [ce,ite_eq_left rfl]
        have := small x
        omega
      have other (y : α) (hy : y ≠ x) : (decode e).count y = (decode c).count y := by
        rw [ce,ite_eq_right hy,Nat.add_zero]
      have cv : w ⊆ decode e := by
        intro y hy
        apply List.count_pos_iff.mp
        rw [ce]
        exact Nat.lt_of_lt_of_le (List.count_pos_iff.mpr (cover hy)) (Nat.le_add_right _ _)
      have sm (y : α) : (decode e).count y ≤ w.count y := by
        by_cases eq : y = x
        · subst y; exact cx.le
        rw [other y eq]; exact small y
      have fx (y : α) (hy : y ∉ types) : (decode e).count y = w.count y := by
        by_cases eq : y = x
        · subst y; exact cx
        rw [other y eq]; exact fixed y (by simp [hy,eq])
      obtain ⟨d,hd,ld,sd,ed⟩ := ih e he cv sm fx
      exact ⟨d,hd,by rw [List.length_cons]; omega,sd.trans se,ed⟩
    · have fx (y : α) (hy : y ∉ types) : (decode c).count y = w.count y := by
        by_cases eq : y = x
        · subst y
          exact Nat.le_antisymm (small x) (by rw [List.count_eq_zero_of_not_mem hx]; omega)
        exact fixed y (by simp [hy,eq])
      obtain ⟨d,hd,ld,sd,ed⟩ := ih c hc cover small fx
      exact ⟨d,hd,by rw [List.length_cons]; omega,sd,ed⟩

theorem pack_free (w : List α) (f : Free w) :
    ∃ c : Code α, Narrow 2 c ∧ c.length ≤ 5*w.dedup.length + 3 ∧
      (decode c).Perm w ∧ Same (decode c) w := by
  obtain ⟨v,hv,sub,cover,sv⟩ := shrink w
  obtain ⟨c,hc,lc,e,sc⟩ := pack_clean v hv (f.mono sub.subset)
  have small (x : α) : (decode c).count x ≤ w.count x := by
    rw [e.count_eq]; exact sub.count_le _
  have fixed (x : α) (hx : x ∉ w.dedup) : (decode c).count x = w.count x := by
    exact Nat.le_antisymm (small x) (by
      rw [List.count_eq_zero_of_not_mem (mt List.mem_dedup.mpr hx)]; omega)
  obtain ⟨d,hd,ld,sd,ed⟩ := restore w w.dedup c hc
    (fun _ hx => e.symm.subset (cover hx)) small fixed
  have := type_bound sub.subset
  exact ⟨d,hd,by omega,ed,sd.trans (sc.trans sv)⟩

end CompressedJump
