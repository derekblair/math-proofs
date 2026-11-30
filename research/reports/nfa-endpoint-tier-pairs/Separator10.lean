import Mathlib

namespace Separator10

abbrev Q := Fin 10
abbrev Row := Q → ℕ

-- Token boundary states S,A,B,C,X,F. The last four track a pending 1
-- in S,B,C,X respectively. A has no transition on an initial 1.
def adj (i : Q) (b : Bool) : Finset Q :=
 if i=0 then if b then {6} else {0,1,4}
 else if i=1 then if b then {} else {1,5}
 else if i=2 then if b then {7} else {2}
 else if i=3 then if b then {8} else {3,5}
 else if i=4 then if b then {9} else {4}
 else if i=5 then {5}
 else if i=6 then if b then {0,3} else {0,2,4}
 else if i=7 then if b then {} else {2,5}
 else if i=8 then {3,5}
 else if b then {4,5} else {4}

def step (r : Row) (b : Bool) : Row :=
 fun j => ∑ i, if j ∈ adj i b then r i else 0

inductive Tok where | a | b | c

def Tok.bits : Tok → List Bool
 | .a => [false]
 | .b => [true,false]
 | .c => [true,true]

structure Counts where
 a : ℕ := 0
 b : ℕ := 0
 c : ℕ := 0
 x : ℕ := 0
 score : ℕ := 0

def Counts.read (r : Counts) : Tok → Counts
 | .a => ⟨r.a+1,r.b,r.c,r.x+1,r.score+r.a+r.c⟩
 | .b => ⟨0,r.b+1,r.c,r.x+1,r.score+r.b+r.c⟩
 | .c => ⟨0,0,r.c+1,r.x,r.score+r.x+r.c⟩

def initial : Counts := ⟨0,0,0,0,0⟩

def boundary (r : Counts) : Row := ![1,r.a,r.b,r.c,r.x,r.score,0,0,0,0]

theorem step_token (r : Counts) (t : Tok) :
    t.bits.foldl step (boundary r) = boundary (r.read t) := by
  funext j
  cases t <;> fin_cases j <;>
    simp [Tok.bits, Counts.read,boundary, step, adj, Fin.sum_univ_succ] <;> omega

def run (w : List Bool) : Row := w.foldl step (boundary initial)

theorem run_code (t : List Tok) (r : Counts) :
    (t.flatMap Tok.bits).foldl step (boundary r) = boundary (t.foldl Counts.read r) := by
  induction t generalizing r with
  | nil => rfl
  | cons t ts ih =>
    simp only [List.flatMap_cons,List.foldl_append,List.foldl_cons]
    rw [step_token,ih]

theorem sink_ones (r : Counts) : step (boundary r) true 5 = r.score := by
  simp [step,adj,boundary,Fin.sum_univ_succ]

theorem score_encoded (t : List Tok) :
    run (t.flatMap Tok.bits) 5 = (t.foldl Counts.read initial).score := by
  rw [run,run_code]
  rfl

theorem score_trailing_1 (t : List Tok) :
    run (t.flatMap Tok.bits ++ [true]) 5 = (t.foldl Counts.read initial).score := by
  rw [run,List.foldl_append,run_code]
  exact sink_ones _

theorem degreeBound (t : List Tok) :
    let r := t.foldl Counts.read initial
    r.a ≤ r.x ∧ r.b ≤ r.x ∧ r.x+r.c = t.length ∧ r.score ≤ t.length.choose 2 := by
  induction t using List.reverseRecOn with
  | nil => decide
  | append_singleton t u ih =>
    have hc : (t.length+1).choose 2 = t.length.choose 2 + t.length := by
      simpa [Nat.add_comm] using (Nat.choose_succ_succ t.length 1)
    simp only [List.foldl_append,List.foldl_cons,List.foldl_nil,List.length_append,List.length_singleton,hc]
    dsimp only at ih
    cases u <;> simp only [Counts.read] <;> omega

theorem zerosAttain (n : ℕ) :
    run (List.replicate n false) 5 = n.choose 2 := by
  have H (k : ℕ) : (List.replicate k Tok.a).foldl Counts.read initial = ⟨k,0,0,k,k.choose 2⟩ := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [show List.replicate (k+1) Tok.a = List.replicate k Tok.a ++ [Tok.a] from
        List.replicate_add k 1 Tok.a, List.foldl_append, ih]
      simp [Counts.read,Nat.choose_succ_succ,Nat.add_comm]
  have hc (k : ℕ) : (List.replicate k Tok.a).flatMap Tok.bits = List.replicate k false := by
    induction k with
    | zero => rfl
    | succ k ih => simp [List.replicate_succ,Tok.bits,ih]
  rw [← hc,score_encoded,H]

theorem decode (w : List Bool) :
    ∃ (t : List Tok) (tail : List Bool),
      (tail=[] ∨ tail=[true]) ∧ w = t.flatMap Tok.bits ++ tail ∧ t.length ≤ w.length := by
  match w with
  | [] => exact ⟨[],[],Or.inl rfl,rfl,by simp⟩
  | false::w =>
    obtain ⟨t,tail,ht,hw,h⟩ := decode w
    exact ⟨Tok.a::t,tail,ht,by simp [Tok.bits,hw],by simpa using h⟩
  | [true] => exact ⟨[],[true],Or.inr rfl,rfl,by simp⟩
  | true::false::w =>
    obtain ⟨t,tail,ht,hw,h⟩ := decode w
    exact ⟨Tok.b::t,tail,ht,by simp [Tok.bits,hw],by simp; omega⟩
  | true::true::w =>
    obtain ⟨t,tail,ht,hw,h⟩ := decode w
    exact ⟨Tok.c::t,tail,ht,by simp [Tok.bits,hw],by simp; omega⟩

theorem globalBudget (w : List Bool) : run w 5 ≤ w.length.choose 2 := by
  obtain ⟨t,tail,ht,hw,h⟩ := decode w
  have hb := (degreeBound t).2.2.2
  rcases ht with rfl|rfl
  · have hR : run w 5 = (t.foldl Counts.read initial).score := by simpa [hw] using score_encoded t
    exact hR.le.trans (hb.trans (Nat.choose_le_choose 2 h))
  · rw [show run w 5 = (t.foldl Counts.read initial).score by rw [hw,score_trailing_1]]
    exact hb.trans (Nat.choose_le_choose 2 h)

def exactWords : ℕ → List (List Bool)
  | 0 => [[]]
  | n+1 => (exactWords n).flatMap fun w => [false::w,true::w]

theorem mem_exactWords (w : List Bool) : w ∈ exactWords w.length := by
  induction w with
  | nil => simp [exactWords]
  | cons b bs ih =>
    simp only [List.length_cons,exactWords,List.mem_flatMap]
    refine ⟨bs,ih,?_⟩
    cases b <;> simp

-- The finite checker uses support, not unbounded natural-valued counts.
def supportStep (S : Finset Q) (b : Bool) := S.biUnion fun i => adj i b
def support (w : List Bool) := w.foldl supportStep ({0} : Finset Q)

theorem step_pos (r : Row) (j : Q) (b : Bool) :
    0 < step r b j ↔ ∃ i, 0 < r i ∧ j ∈ adj i b := by
  simp only [step,Finset.sum_pos_iff,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨i,h⟩
    by_cases hi : j ∈ adj i b
    · exact ⟨i,by simpa [hi] using h,hi⟩
    · simp [hi] at h
  · rintro ⟨i,h,hi⟩
    exact ⟨i,by simpa [hi] using h⟩

theorem run_pos (w : List Bool) (j : Q) :
    0 < run w j ↔ j ∈ support w := by
  induction w using List.reverseRecOn generalizing j with
  | nil => fin_cases j <;> decide
  | append_singleton w b ih =>
    rw [show run (w++[b]) = step (run w) b by simp [run,List.foldl_append]]
    rw [show support (w++[b]) = supportStep (support w) b by simp [support,List.foldl_append]]
    simp [step_pos, ih,supportStep,Finset.mem_biUnion]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem supportSix : ((exactWords 6).all fun w => decide ((5 : Q) ∈ support w)) = true := by
  decide +kernel

theorem supportStep_sink (S : Finset Q) (b : Bool) (h : (5 : Q) ∈ S) :
    (5 : Q) ∈ supportStep S b :=
  Finset.mem_biUnion.mpr ⟨5,h,by cases b <;> decide⟩

theorem support_suffix (u v : List Bool) (h : (5 : Q) ∈ support u) :
    (5 : Q) ∈ support (u++v) := by
  induction v using List.reverseRecOn with
  | nil => simpa using h
  | append_singleton v b ih =>
    rw [← List.append_assoc,show support ((u++v)++[b]) =
      supportStep (support (u++v)) b by simp [support,List.foldl_append]]
    exact supportStep_sink _ _ ih

theorem positiveLong (w : List Bool) (h : 6 ≤ w.length) : 0 < run w 5 := by
  have hw : w.take 6 ∈ exactWords 6 := by
    simpa [List.length_take,Nat.min_eq_left h] using mem_exactWords (w.take 6)
  have ht := (List.all_eq_true.mp supportSix) _ hw
  have hs : (5 : Q) ∈ support (w.take 6) := of_decide_eq_true ht
  exact (run_pos w 5).mpr (by simpa using support_suffix (w.take 6) (w.drop 6) hs)

def reachableSet : ℕ → Finset Q
  | 0 => {0}
  | n+1 => let S := reachableSet n; S ∪ supportStep S false ∪ supportStep S true

theorem reachableSet_four : reachableSet 4 = Finset.univ := by decide +kernel

theorem reachable_word (k : ℕ) (q : Q) (hq : q ∈ reachableSet k) :
    ∃ w, q ∈ support w := by
  induction k generalizing q with
  | zero => exact ⟨[],hq⟩
  | succ k ih =>
    simp only [reachableSet,Finset.mem_union] at hq
    rcases hq with (hq|hq)|hq
    · exact ih _ hq
    · obtain ⟨v,hv,hq⟩ := Finset.mem_biUnion.mp hq
      obtain ⟨w,hw⟩ := ih _ hv
      refine ⟨w++[false],?_⟩
      rw [show support (w++[false]) = supportStep (support w) false by simp [support,List.foldl_append]]
      exact Finset.mem_biUnion.mpr ⟨v,hw,hq⟩
    · obtain ⟨v,hv,hq⟩ := Finset.mem_biUnion.mp hq
      obtain ⟨w,hw⟩ := ih _ hv
      refine ⟨w++[true],?_⟩
      rw [show support (w++[true]) = supportStep (support w) true by simp [support,List.foldl_append]]
      exact Finset.mem_biUnion.mpr ⟨v,hw,hq⟩

theorem allTenReachable (q : Q) : ∃ w, 0 < run w q := by
  obtain ⟨w,hw⟩ := reachable_word 4 q (by rw [reachableSet_four]; simp)
  exact ⟨w,(run_pos w q).mpr hw⟩

theorem rejectedFive : run [false,true,false,false,true] 5 = 0 := by decide +kernel

#print axioms step_token
#print axioms globalBudget
#print axioms zerosAttain
#print axioms allTenReachable
#print axioms positiveLong
#print axioms rejectedFive
end Separator10
