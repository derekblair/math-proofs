import HasseSeededSolver

/-! Enumerate the inactive offsets on the point solver's bank. -/
namespace HasseCounting.Stack.SampleSweep
open CoMoMRecursiveEvaluator CoMoMContraction Reg Odometer Routines
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
local notation:max v "[" k " ↦ " t "]" => Function.update v k t

def roundOffset (M r j : ℕ) : Alphabet r → ℕ :=
  fun i => vector r (tuple M r j) (Exec.number r i)

theorem roundDigits (M r j : ℕ) :
    digitsOf (roundOffset M r j) = tuple M r j := by
  simp only [digitsOf,roundOffset,Equiv.apply_symm_apply]
  exact ofFn_vector (length_unrank _ _ _)

theorem roundDegree (M r j : ℕ) :
    deg (roundOffset M r j) = (tuple M r j).sum := by
  rw [← roundDigits,digitsOf,List.sum_ofFn]
  exact (Equiv.sum_comp (Exec.number r).symm _).symm

def bankSweep (p : Flow Reg) : Flow Reg :=
  .seq (Odometer.start (work 3) (work 12) (work 10) (work 13) (work 11)) <|
  .seq (offsetSweep (work 3) (work 12) (work 10) (work 13) (work 14)
    (work 15) (work 16) (work 17) (work 18) p) (dropAll (work 3))

structure SweepReady (M r : ℕ) (s : Store Reg) : Prop where
  empty : s (work 3) = []
  bound : s (work 10) = unary M
  count : s (work 11) = unary r
  scratch : ∀ i : Fin 512, 12 ≤ i.val → i.val ≤ 17 → s (work i) = []

def sweepTime (M r c : ℕ) :=
  (2*r+2+(r*(2*M+4)+1)) +
    ((M+1)^r*(c+6*(r*M)+2*r+7+r*(2*(M+1)+6)+5)+1 + (r*M+r+1))

def visiting (s : Store Reg) (xs : List ℕ) := s[work 3 ↦ ulist xs]

/-- The body clock may vary by tuple. The filter pays nothing for
the body on rejected tuples, but still decrements and tests the flag. -/
def bankTicks (M r : ℕ) (cp : ℕ → ℕ) :=
  (2*r+2+(r*(2*M+4)+1)) + (offsetTicks M r cp + ((tuple M r 0).sum+r+1))

theorem bankTicks_le {M r c : ℕ} {cp : ℕ → ℕ}
    (le : ∀ j < (M+1)^r, deg (roundOffset M r j) ≤ M → cp j ≤ c) :
    bankTicks M r cp ≤ sweepTime M r c := by
  unfold bankTicks offsetTicks sweepTime
  refine Nat.add_le_add le_rfl (Nat.add_le_add (Nat.add_le_add_right ?_ 1)
    (Nat.add_le_add_right (Nat.add_le_add_right (sum_tuple_le M r 0) r) 1))
  let cap := c+6*(r*M)+2*r+7+r*(2*(M+1)+6)+5
  have eq : (∑ _j ∈ Finset.range ((M+1)^r), cap) = (M+1)^r * cap := by
    simp only [Finset.sum_const,Finset.card_range,smul_eq_mul]
  refine le_trans ?_ eq.le
  apply Finset.sum_le_sum
  intro j hj
  have a := degreeTicks_le (tuple M r j) M
  have b := decrementTicks_le (M+1) (tuple M r j)
  rw [length_unrank] at a b
  have upper := sum_tuple_le M r j
  unfold boundedTicks cap
  split
  · rename_i yes
    have := le j (Finset.mem_range.mp hj) (by rwa [roundDegree])
    omega
  · omega

theorem bankSweep_exact {M r : ℕ} {c : ℕ → ℕ} {p : Flow Reg} (v : ℕ → Store Reg)
    (ready : ∀ j ≤ (M+1)^r, SweepReady M r (v j))
    (body : ∀ j < (M+1)^r, deg (roundOffset M r j) ≤ M →
      Runs p (visiting (v j) (tuple M r j)) (visiting (v (j+1)) (tuple M r j)) (c j))
    (skip : ∀ j < (M+1)^r, ¬ deg (roundOffset M r j) ≤ M → v (j+1) = v j) :
    Runs (bankSweep p) (v 0) (v ((M+1)^r)) (bankTicks M r c) := by
  let N := (M+1)^r
  let G := fun j => visiting (v j) (tuple M r (if j = N then 0 else j))
  have h := ready 0 (Nat.zero_le _)
  have a := start_runs (D := work 3) (E := work 12) (B := work 10)
    (T := work 13) (F := work 14) (M := work 11)
    ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,
      by decide,by decide⟩ (by decide) (by decide) (Nat.succ_pos M) r (s := v 0)
    h.count (h.scratch 12 (by decide) (by decide)) h.bound (h.scratch 13 (by decide) (by decide))
  rw [h.empty,List.append_nil] at a
  have first : G 0 = visiting (v 0) (tuple M r 0) := by simp [G]
  have last : G N = visiting (v N) (tuple M r 0) := by simp [G]
  have cur (j) (hj : j < N) : G j = visiting (v j) (tuple M r j) := by
    simp [G,hj.ne]
  have next (j) (hj : j < N) :
      (G (j+1))[work 3 ↦ G j (work 3)] = visiting (v (j+1)) (tuple M r j) := by
    rw [cur j hj]; simp [G,visiting]
  have b := offsetSweep_exact (D := work 3) (E := work 12) (B := work 10)
    (T := work 13) (F := work 14) (S := work 15) (S' := work 16) (M' := work 17)
    (R := work 18) (M := M) (r := r) (p := p) (cp := c) (by decide) G
    (by intro j hj; rw [cur j hj]; rfl) (by rw [last]; rfl)
    (fun j hj => (ready j hj).scratch 12 (by decide) (by decide))
    (fun j hj => (ready j hj).bound)
    (fun j hj => (ready j hj).scratch 13 (by decide) (by decide))
    (fun j hj => (ready j hj).scratch 14 (by decide) (by decide))
    (fun j hj => (ready j hj).scratch 15 (by decide) (by decide))
    (fun j hj => (ready j hj).scratch 16 (by decide) (by decide))
    (fun j hj => (ready j hj).scratch 17 (by decide) (by decide))
    (by intro j hj hd; rw [next j hj,cur j hj]; exact body j hj (by rwa [roundDegree]))
    (by intro j hj hd; rw [next j hj,cur j hj,skip j hj (by rwa [roundDegree])])
  rw [first,last] at b
  have d := dropAll_eq (A := work 3) (ulist (tuple M r 0))
    (s := visiting (v N) (tuple M r 0)) rfl
  have eq : (visiting (v N) (tuple M r 0))[work 3 ↦ []] = v N := by
    simp [visiting,← (ready N le_rfl).empty]
  rw [eq,length_ulist,length_unrank] at d
  exact a.seq (b.seq d)

theorem bankSweep_runs {M r c : ℕ} {p : Flow Reg} (v : ℕ → Store Reg)
    (ready : ∀ j ≤ (M+1)^r, SweepReady M r (v j))
    (body : ∀ j < (M+1)^r, deg (roundOffset M r j) ≤ M →
      RunsLE p (visiting (v j) (tuple M r j)) (visiting (v (j+1)) (tuple M r j)) c)
    (skip : ∀ j < (M+1)^r, ¬ deg (roundOffset M r j) ≤ M → v (j+1) = v j) :
    RunsLE (bankSweep p) (v 0) (v ((M+1)^r)) (sweepTime M r c) := by
  classical
  unfold RunsLE at body
  choose ticks le run using body
  let cp (j : ℕ) := if hj : j < (M+1)^r then
    if ok : deg (roundOffset M r j) ≤ M then ticks j hj ok else 0 else 0
  refine (bankSweep_exact (p := p) (c := cp) v ready ?_ skip).le (bankTicks_le ?_)
  · intro j hj ok
    simpa only [cp,dite_eq_left hj,dite_eq_left ok] using run j hj ok
  · intro j hj ok
    simpa only [cp,dite_eq_left hj,dite_eq_left ok] using le j hj ok

end HasseCounting.Stack.SampleSweep
