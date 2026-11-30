import FiniteCountingProducts

namespace BinaryEightStates
open FiniteCountingProducts

abbrev State := Fin 8
abbrev start : State := 0
abbrev done : State := 7

/-- The actual single-start, single-sink eight-state binary NFA. Rows are
unselected 0,1; lowest-tier waiting; middle waiting 0,1; upper waiting 0,1; sink. -/
def next : State → Bool → Finset State :=
  fun i bit =>
    if i=0 then if bit then {1} else {0,2}
    else if i=1 then if bit then {0,5} else {0,3}
    else if i=2 then if bit then ∅ else {2,7}
    else if i=3 then if bit then {4} else {3}
    else if i=4 then if bit then ∅ else {3,7}
    else if i=5 then if bit then {6} else {5}
    else if i=6 then if bit then {5,7} else {5}
    else {7}

def matrix (b : Bool) : Matrix State State ℕ :=
  fun p q => if q∈next p b then 1 else 0

theorem ordinary (b : Bool) (p q : State) : matrix b p q ≤ 1 := by
  unfold matrix
  split <;> decide

def step (s : Finset State) (b : Bool) : Finset State :=
  s.biUnion fun i => next i b

def run (w : List Bool) : Finset State := w.foldl step {start}

theorem run_snoc (w : List Bool) (b : Bool) : run (w++[b]) = step (run w) b := by
  simp [run,List.foldl_append]

theorem sink_loop (b : Bool) : done∈next done b := by cases b <;> decide

theorem sink_step (s : Finset State) (b : Bool) (h : done∈s) : done∈step s b :=
  Finset.mem_biUnion.mpr ⟨done,h,sink_loop b⟩

theorem sink_suffix (u v : List Bool) (h : done∈run u) : done∈run (u++v) := by
  induction v using List.reverseRecOn with
  | nil => simpa using h
  | append_singleton v b ih =>
    rw [← List.append_assoc,run_snoc]
    exact sink_step _ _ ih

/-- Only rejection profiles need be expanded. A previously accepting
profile is discarded safely because the sink cannot be left. -/
def rejecting : ℕ → List (Finset State)
  | 0 => [{start}]
  | n+1 => (rejecting n).flatMap fun s =>
      ([step s false,step s true]).filter fun q => decide (done∉q)

theorem rejection_in_search (w : List Bool) (h : done∉run w) :
    run w ∈ rejecting w.length := by
  induction w using List.reverseRecOn with
  | nil => simp [run,rejecting]
  | append_singleton w b ih =>
    have h' : done∉run w := fun hr => h (sink_suffix w [b] hr)
    have hp : done∉step (run w) b := by rwa [← run_snoc]
    have hw := ih h'
    rw [run_snoc,List.length_append]
    simp only [List.length_singleton,rejecting,List.mem_flatMap]
    refine ⟨run w,hw,?_⟩
    apply List.mem_filter.mpr
    refine ⟨?_,by simpa using hp⟩
    cases b <;> simp

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem no_rejecting_twelve : rejecting 12=[] := by decide +kernel

theorem accepts_twelve (w : List Bool) (h : w.length=12) : done∈run w := by
  by_contra hn
  have ht := rejection_in_search w hn
  rw [h,no_rejecting_twelve] at ht
  exact List.not_mem_nil ht

theorem accepts_long (w : List Bool) (h : 12≤w.length) : done∈run w := by
  rw [← List.take_append_drop 12 w]
  exact sink_suffix _ _ (accepts_twelve _ (by simp [Nat.min_eq_left h]))

def reject11 : List Bool := [false,true,false,false,true,true,false,true,false,false,true]

theorem exact_rejected_witness : reject11.length=11 ∧ done∉run reject11 := by decide +kernel

private theorem support_multiplication (A B : Matrix State State ℕ) (i k : State) :
    0 < (A*B) i k ↔ ∃ j, 0 < A i j ∧ 0 < B j k := by
  rw [Matrix.mul_apply,Finset.sum_pos_iff]
  simp only [Finset.mem_univ,true_and,Nat.pos_iff_ne_zero,mul_ne_zero_iff]

theorem positive_iff_mem (w : List Bool) (q : State) :
    0 < word matrix w start q ↔ q∈run w := by
  induction w using List.reverseRecOn generalizing q with
  | nil =>
    by_cases h : q=start <;> simp [word,run,eq_comm,h]
  | append_singleton w b ih =>
    rw [word_append,run_snoc,support_multiplication]
    simp only [word,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one] at ⊢
    simp only [step,Finset.mem_biUnion,← ih]
    constructor
    · rintro ⟨i,h₁,h₂⟩
      refine ⟨i,h₁,?_⟩
      by_contra hn
      simp [matrix,hn] at h₂
    · rintro ⟨i,h₁,h₂⟩
      exact ⟨i,h₁,by simp [matrix,h₂]⟩

theorem positive_long (w : List Bool) (h : 12≤w.length) :
    0 < word matrix w start done := (positive_iff_mem w done).mpr (accepts_long w h)

theorem rejected11_score : word matrix reject11 start done=0 := by
  by_contra hn
  exact exact_rejected_witness.2 ((positive_iff_mem _ _).mp (Nat.pos_of_ne_zero hn))

#print axioms no_rejecting_twelve
#print axioms exact_rejected_witness
#print axioms positive_long
#print axioms rejected11_score
#print axioms ordinary
end BinaryEightStates
