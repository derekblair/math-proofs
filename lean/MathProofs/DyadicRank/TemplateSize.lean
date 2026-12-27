import MathProofs.DyadicRank.TemplateCode

/-! Count the exact number of instructions accepted by a consumer.
Every loop contributes a fixed zero and one addition per image. -/
namespace DyadicRank.Sieve.Pinned.Discovery.Template
open Tape (Formula)
open Tape.Formula
variable {I : Type} {n p : ℕ}

def weight : Block p → ℕ
  | .fixed _ => 0
  | .loop _ body => body.length+1

def header : Block p → ℕ
  | .fixed _ => 0
  | .loop _ _ => 1

def slope (code : List (Block p)) := (code.map weight).sum
def loops (code : List (Block p)) := (code.map header).sum
def records (code : List (Block p)) := code.length + slope code + loops code

theorem loops_le (code : List (Block p)) :
    loops code ≤ code.length ∧ loops code ≤ slope code := by
  induction code with
  | nil => exact ⟨le_rfl,le_rfl⟩
  | cons b code ih =>
    unfold loops slope at *
    cases b <;> simp only [List.map_cons,List.sum_cons,List.length_cons,header,weight] <;> omega

def count (w : ℕ) (_ : Op I) := w+1

theorem visit_count (f : Formula I) (s w : ℕ) : visit count f s w = w+f.size := by
  induction f generalizing s w with
  | lit | leaf => rfl
  | node m a b ha hb =>
    simp only [visit,ha,hb,count,size,add_assoc]

theorem iteration_count (s : ℕ) (body : List (Op (Fin p))) (w : ℕ) (a : Fin n) :
    iteration count s body w a = w+(body.length+1) := by
  have h (xs : List (Op (Fin p))) (v : ℕ) :
      xs.foldl (fun z op => count z (resolve (middle a) op)) v = v+xs.length := by
    induction xs generalizing v with
    | nil => rfl
    | cons i xs ih =>
      rw [List.foldl_cons,ih,List.length_cons]
      unfold count
      omega
  rw [iteration,h]
  exact Nat.add_assoc _ _ _

theorem block_count (b : Block p) (j : Parcel n) (w : ℕ) :
    execute count j w b = w+1+weight b*j.2.size := by
  cases b with
  | fixed op => simp only [execute,count,weight,zero_mul,add_zero]
  | loop s body =>
    have h (xs : List (Fin n)) (v : ℕ) :
        xs.foldl (iteration count s body) v = v+(body.length+1)*xs.length := by
      induction xs generalizing v with
      | nil => simp
      | cons a xs ih =>
        rw [List.foldl_cons,iteration_count,ih,List.length_cons,Nat.mul_succ]
        omega
    simp [execute,readImages_spec,h,count,weight]

theorem stream_count (code : List (Block p)) (j : Parcel n) (w : ℕ) :
    stream count code j w = w+code.length+slope code*j.2.size := by
  unfold stream slope
  induction code generalizing w with
  | nil => simp
  | cons b code ih =>
    rw [List.foldl_cons,block_count,ih,List.length_cons,List.map_cons,List.sum_cons,Nat.add_mul]
    omega

/-- This identity also holds for repeated images and ineligible pairs. -/
theorem build_size (p : ℕ) (j : Job n) :
    (build p j).size = (program p).length + slope (program p)*j.2.length := by
  have h := program_eq count j (p := p) 0
  simp only [stream_count,visit_count,turn,reversePush_size,zero_add] at h
  exact h.symm

theorem build_le (p : ℕ) (j : Job n) (hd : j.2.Nodup) :
    (build p j).size+1 ≤ (j.2.length+1)*coefficient p := by
  have he := (injectList_spec j.2 j.2.toFinset hd rfl p (middleInputs n p)).length
  have hs := size_inject j.2.toFinset p 2 (middleInputs n p) (fun _ _ => le_rfl)
  rw [List.toFinset_card_of_nodup hd] at hs
  simp only [build,size,he,coefficient,Nat.mul_add]
  omega

/-- Test the uniform bound at zero and at a length exceeding the
coefficient. The two terms separately satisfy the coefficient bound. -/
theorem coefficients_le (p : ℕ) :
    (program p).length + 1 ≤ coefficient p ∧ slope (program p) ≤ coefficient p := by
  have hz := build_le p (((0,0),[]) : Job 1) (by simp)
  rw [build_size] at hz
  simp at hz
  refine ⟨hz,?_⟩
  let c := coefficient p
  let j : Job (c+1) := ((0,0),List.finRange (c+1))
  have ht := build_le p j (List.nodup_finRange _)
  rw [build_size] at ht
  have hl : j.2.length = c+1 := by simp only [j,List.length_finRange]
  rw [hl,Nat.succ_mul (c+1) (coefficient p)] at ht
  by_contra h
  have he := Nat.mul_le_mul_right (c+1) (show c+1 ≤ slope (program p) by
    dsimp only [c]
    omega)
  rw [Nat.succ_mul c (c+1),Nat.mul_comm c (c+1)] at he
  dsimp only [c] at ht he
  omega

theorem records_le (p : ℕ) : records (program p) + 2 ≤ 3*coefficient p := by
  have h := coefficients_le p
  have hl := loops_le (program p)
  unfold records
  omega

end DyadicRank.Sieve.Pinned.Discovery.Template
