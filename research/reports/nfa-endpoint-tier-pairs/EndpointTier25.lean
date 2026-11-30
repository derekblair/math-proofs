import FiniteCountingProducts

namespace EndpointTier25
open FiniteCountingProducts
open scoped BigOperators

abbrev State := Fin 25
abbrev start : State := 0
abbrev done : State := 3

def next : State → Bool → Finset State :=
  fun i bit =>
    if i=0 then if bit then {2} else {0,1}
    else if i=1 then if bit then {4} else {1,3}
    else if i=2 then if bit then {6} else {0,5}
    else if i=3 then if bit then {3} else {3}
    else if i=4 then if bit then {8} else {7,3}
    else if i=5 then if bit then {9} else {5,3}
    else if i=6 then if bit then {0,11} else {0,10}
    else if i=7 then if bit then {12} else {7}
    else if i=8 then if bit then {14,3} else {13,3}
    else if i=9 then if bit then {15} else {5,3}
    else if i=10 then if bit then {16} else {10,3}
    else if i=11 then if bit then {17} else {11,3}
    else if i=12 then if bit then {18} else {7,3}
    else if i=13 then if bit then {19} else {13}
    else if i=14 then if bit then {20} else {14}
    else if i=15 then if bit then {14,3} else {13,3}
    else if i=16 then if bit then {21} else {10,3}
    else if i=17 then if bit then {22} else {11,3}
    else if i=18 then if bit then {14,3} else {13,3}
    else if i=19 then if bit then {23} else {13}
    else if i=20 then if bit then {24} else {14}
    else if i=21 then if bit then {14,3} else {10,3}
    else if i=22 then if bit then {11,3} else {11,3}
    else if i=23 then if bit then {14,3} else {13,3}
    else if bit then {14,3} else {14}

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
theorem no_rejecting_six : rejecting 6=[] := by decide +kernel

theorem accepts_six (w : List Bool) (h : w.length=6) : done∈run w := by
  by_contra hn
  have ht := rejection_in_search w hn
  rw [h,no_rejecting_six] at ht
  exact List.not_mem_nil ht

theorem accepts_long (w : List Bool) (h : 6≤w.length) : done∈run w := by
  rw [← List.take_append_drop 6 w]
  exact sink_suffix _ _ (accepts_six _ (by simp [Nat.min_eq_left h]))

def reject5 : List Bool := List.replicate 5 true

theorem exact_rejected_witness : reject5.length=5 ∧ done∉run reject5 := by decide +kernel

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

theorem positive_long (w : List Bool) (h : 6≤w.length) :
    0 < word matrix w start done := (positive_iff_mem w done).mpr (accepts_long w h)

theorem rejected5_score : word matrix reject5 start done=0 := by
  by_contra hn
  exact exact_rejected_witness.2 ((positive_iff_mem _ _).mp (Nat.pos_of_ne_zero hn))

def reachUpTo : ℕ → Finset State
  | 0 => {start}
  | n+1 => let S := reachUpTo n; S ∪ step S false ∪ step S true

theorem reachable_all : reachUpTo 10 = Finset.univ := by decide +kernel

theorem feasible_lift (n : ℕ) (s : State) (h : s ∈ reachUpTo n) :
    ∃ w : List Bool, s ∈ run w := by
  induction n generalizing s with
  | zero =>
    exact ⟨[],h⟩
  | succ n ih =>
    simp only [reachUpTo,Finset.mem_union] at h
    rcases h with (hin|hl)|hr
    · exact ih s hin
    · obtain ⟨j,hj,hs⟩ := Finset.mem_biUnion.mp hl
      obtain ⟨w,hw⟩ := ih j hj
      exact ⟨w++[false],by rw [run_snoc]; exact Finset.mem_biUnion.mpr ⟨j,hw,hs⟩⟩
    · obtain ⟨j,hj,hs⟩ := Finset.mem_biUnion.mp hr
      obtain ⟨w,hw⟩ := ih j hj
      exact ⟨w++[true],by rw [run_snoc]; exact Finset.mem_biUnion.mpr ⟨j,hw,hs⟩⟩

theorem all25_reachable (s : State) : ∃ w : List Bool, 0 < word matrix w start s :=
  let ⟨w,hw⟩ := feasible_lift 10 s (by simp [reachable_all])
  ⟨w,(positive_iff_mem w s).mpr hw⟩

def zeroRows (n : ℕ) (q : State) : ℕ :=
  if q=0 then 1 else if q=1 then n else if q=3 then n.choose 2 else 0

theorem zeros_exact_row (n : ℕ) (q : State) :
    word matrix (List.replicate n false) start q = zeroRows n q := by
  induction n generalizing q with
  | zero =>
    by_cases h : q=0 <;> simp [word,zeroRows,eq_comm,h,start]
  | succ n ih =>
    have hr : List.replicate (n+1) false = List.replicate n false ++ [false] := by
      exact (List.replicate_add n 1 false)
    rw [hr,word_append,Matrix.mul_apply]
    have hb : word matrix [false] = matrix false := by simp [word]
    rw [hb]
    simp_rw [ih]
    let T : Finset State := {0,1,3}
    have hsum : (∑ i : State, zeroRows n i*matrix false i q) =
        ∑ i ∈ T, zeroRows n i*matrix false i q := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro i _ hi
      simp only [T,Finset.mem_insert,Finset.mem_singleton,not_or] at hi
      simp [zeroRows,hi.1,hi.2.1,hi.2.2]
    rw [hsum]
    have hT : (∑ i ∈ T, zeroRows n i*matrix false i q) =
      matrix false 0 q+n*matrix false 1 q+n.choose 2*matrix false 3 q := by
      simp [T,zeroRows,add_assoc]
    rw [hT]
    by_cases h0 : q=0
    · subst q; simp [zeroRows,matrix,next]
    · by_cases h1 : q=1
      · subst q; simp [zeroRows,matrix,next,Nat.add_comm]
      · by_cases h3 : q=3
        · subst q
          simp [zeroRows,matrix,next]
          have hn := Nat.choose_succ_succ n 1
          simpa [Nat.add_comm] using hn.symm
        · simp [zeroRows,matrix,next,h0,h1,h3]

theorem zeros_attain_binom (n : ℕ) :
    word matrix (List.replicate n false) start done = n.choose 2 := by
  rw [zeros_exact_row]
  simp [zeroRows,done]

#print axioms zeros_attain_binom
#print axioms all25_reachable
#print axioms no_rejecting_six
#print axioms exact_rejected_witness
#print axioms positive_long
#print axioms rejected5_score
#print axioms ordinary
end EndpointTier25

