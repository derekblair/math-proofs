import MathProofs.HasseJump.BagGrowthTail

/-! # Sending zero or one residual question per step

Even under strict evaluation, the easy branch calls the external
subroutine zero times. On that branch its argument list is empty.
-/

namespace HasseJump.Frontier.Exact.Incidence.Coded.Growth
open HasseTreedepth Param

variable (K : ℕ) {M : CostModel}

def requests (q : Input) : List (Hard K) :=
  if h : ready K q = true then [] else [⟨q,h⟩]

theorem pts_requests : PTS M (requests K) := by
  have emit : PTS M fun q : Input => [q] := PTS.cons' PTS.ident (PTS.const [])
  refine (PTS.cond' (pts_ready K) (PTS.const []) emit).recode fun q => ?_
  by_cases h : ready K q = true
  · rw [requests,dif_pos h,h] <;> rfl
  · rw [requests,dif_neg h,Bool.eq_false_iff.mpr h] <;> rfl

def extend (d : Hard K → Bool) (q : Input) :=
  bif ready K q then localBit K q else ((requests K q).map d).any id

theorem extend_correct {d : Hard K → Bool}
    (ok : ∀ q, d q = true ↔ actual q.val.val.2 ≤ q.val.val.1) :
    Answers (extend K d) := by
  intro q
  by_cases h : ready K q = true
  · rw [extend,h,Bool.cond_true]
    exact local_correct K q h
  · rw [extend,requests,dif_neg h,Bool.eq_false_iff.mpr h,Bool.cond_false]
    simpa using ok ⟨q,h⟩

theorem extend_time {d : Hard K → Bool} {t : Hard K → ℕ} {f : ℕ → ℕ} {e : ℕ}
    (run : M.Runs d t) (lim : ∀ q, t q ≤ f q.val.val.1 * (csize q+1)^e) :
    ∃ b : ℕ → ℕ, ∃ u, M.Runs (extend K d) u ∧
      PolyIn u (fun q => b q.val.1 + csize q) := by
  obtain ⟨g,_,low,hl⟩ := local_time (M := M) K
  obtain ⟨_,test,ht⟩ := (pts_ready (M := M) K).1
  obtain ⟨_,make,hm⟩ := (pts_requests (M := M) K).1
  obtain ⟨c,mapped⟩ := M.mapList run
  obtain ⟨a,read⟩ := M.any
  let b := fun k => g k + f k
  let scale := fun q : Input => b q.val.1 + csize q
  have self : PolyIn scale scale := PolyIn.self
  have raw : PolyIn (fun q : Input => csize q) scale :=
    self.mono fun _ => Nat.le_add_left _ _
  have budget : PolyIn (fun q : Input => f q.val.1) scale :=
    self.mono fun _ => (Nat.le_add_left _ _).trans (Nat.le_add_right _ _)
  have small : PolyIn (fun q : Input => g q.val.1 + csize q) scale :=
    self.mono fun _ => Nat.add_le_add_right (Nat.le_add_right _ _) _
  have count : PolyIn (fun q => (requests K q).length) scale := by
    refine (PolyIn.const 1).mono fun q => ?_
    unfold requests
    split <;> simp
  have total : PolyIn (fun q => ((requests K q).map t).sum) scale := by
    have power : PolyIn (fun z : ℕ => (z+1)^e) id := ⟨1,e,fun _ => by simp⟩
    refine (budget.mul (PolyIn.comp (f := fun q : Input => csize q) power raw)).mono fun q => ?_
    unfold requests
    split
    · exact Nat.zero_le _
    · rename_i no
      rw [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero]
      exact lim ⟨q,no⟩
  have answers : PolyIn (fun q => ((requests K q).map d).length) scale :=
    count.mono fun _ => by simp
  have gather := (PolyIn.comp (f := id) hm raw).add
    ((PolyIn.const c).mul ((total.add count).add (PolyIn.const 1)))
  have result := gather.add ((PolyIn.const a).mul (answers.add (PolyIn.const 1)))
  exact ⟨b,_,M.branch test low (M.comp (M.comp make mapped) read),
    ((PolyIn.comp (f := id) ht raw).add (PolyIn.comp (f := id) hl small)).add result⟩

theorem of_tail (h : FPT M (tail K)) : FPT M problem := by
  obtain ⟨d,ok,t,run,f,e,lim⟩ := h
  obtain ⟨b,u,machine,cost⟩ := extend_time K (f := f) (e := e) run lim
  exact problem_of_time (b := b) (extend_correct K ok) machine cost

theorem to_tail (h : FPT M problem) : FPT M (tail K) := by
  obtain ⟨d,ok,t,run,f,e,lim⟩ := h
  have get : PTS M fun q : Hard K => q.val := PTS.ident.recode fun _ => rfl
  obtain ⟨_,pre,C,j,bound⟩ := get.1
  refine ⟨fun q => d q.val,fun q => ok q.val,_,M.comp pre run,fun i => C+f i,j+e,fun q => ?_⟩
  rw [add_mul]
  exact Nat.add_le_add
    ((bound q).trans (Nat.mul_le_mul_left _ (succ_pow_le (Nat.le_add_right j e))))
    ((lim q.val).trans (Nat.mul_le_mul_left _ (succ_pow_le (Nat.le_add_left e j))))

end HasseJump.Frontier.Exact.Incidence.Coded.Growth
