import HasseMarkColumn
import HasseRecordBuild

/-! Two scalar routines suffice. On a miss, copy the ordinary word before
moving it. On a hit, move it first and evaluate the right side in the
freed register. Neither scalar routine receives the replacement flag. -/
namespace HasseCounting.Stack.SampleSweep.SystemTables
open Reg Arith Odometer CoMoMContraction
set_option maxRecDepth 4096
set_option maxHeartbeats 2500000
local notation:max v "[" k " ↦ " t "]" => Function.update v k t

def scalar (f : Flow Reg) (cost W : ℕ) (s : Store Reg) (v : ℤ) : Prop :=
  RunsLE f s (s[a ↦ enc W v]) cost

def appendFirst : Flow Reg := moveWord a (work 41) tmp
def appendSecond : Flow Reg := moveWord a (work 42) tmp

def dispatchWord (rhs : Flow Reg) : Flow Reg :=
  .test (popCode (work 52))
    (.seq appendFirst (.seq rhs appendSecond))
    (.seq (copyWord a (work 42) tmp aux) appendFirst)

def emitPair (entry rhs : Flow Reg) : Flow Reg :=
  .seq entry (.seq markColumn (dispatchWord rhs))

variable {s : Store Reg} {W c₁ c₂ M r : ℕ} {entry rhs : Flow Reg}

private theorem append_runs {X : Reg} (hx : X = work 41 ∨ X = work 42)
    (ha : s a = []) (ht : s tmp = []) (W : ℕ) (u : ℤ) :
    Runs (moveWord a X tmp) (s[a ↦ enc W u]) (s[X ↦ enc W u ++ s X]) (2*W+2) := by
  have run := moveWord_runs (A := a) (B := X) (T := tmp)
    (by rcases hx with rfl|rfl <;> decide) (enc W u) (s := s[a ↦ enc W u]) rfl ht
  refine run.congr ?_ (by rw [enc_length])
  rcases hx with rfl|rfl <;> rw [Function.update_idem,← ha,Function.update_eq_self] <;> rfl

def dispatchWordTicks (W c : ℕ) (flag : Bool) :=
  if flag then (2*W+2 + (c + (2*W+2))) + 1 else (3*W+3 + (2*W+2)) + 1

theorem dispatchWord_exact (ha : s a = []) (ht : s tmp = []) (hu : s aux = [])
    (x y : ℤ) (flag : Bool)
    (right : flag = true → Runs rhs (s[work 41 ↦ enc W x ++ s (work 41)])
      (s[work 41 ↦ enc W x ++ s (work 41)][a ↦ enc W y]) c₂) :
    let v := s[a ↦ enc W x]
    Runs (dispatchWord rhs) (v[work 52 ↦ flag :: v (work 52)])
      (s[work 41 ↦ enc W x ++ s (work 41)][work 42 ↦ enc W (if flag then y else x) ++ s (work 42)])
      (dispatchWordTicks W c₂ flag) := by
  intro v
  have test : execute (popCode (work 52)) (v[work 52 ↦ flag :: v (work 52)]) = (some flag,v) := by
    simp [popCode,execute]
  cases flag with
  | true =>
    let u := s[work 41 ↦ enc W x ++ s (work 41)]
    have putX := append_runs (X := work 41) (.inl rfl) ha ht W x
    have putY := append_runs (X := work 42) (.inr rfl) (s := u) ha ht W y
    have load : Runs rhs u (u[a ↦ enc W y]) c₂ := right rfl
    exact (Runs.yes (q := .seq (copyWord a (work 42) tmp aux) appendFirst) test
      (putX.seq (load.seq putY)))
  | false =>
    let u := s[work 42 ↦ enc W x ++ s (work 42)]
    have copy := copyWord_runs (A := a) (B := work 42) (T := tmp) (T' := aux)
      (by decide) (s := v) ht hu
    have first : Runs (copyWord a (work 42) tmp aux) v (u[a ↦ enc W x]) (3*W+3) := by
      refine copy.congr ?_ ?_
      · funext q
        by_cases hq : q = a
        · subst q; rfl
        by_cases hb : q = work 42
        · subst q; rfl
        simp [u,v,Function.update_apply,hq,hb]
      · change 3*(enc W x).length+3 = _
        rw [enc_length]
    have putX := append_runs (X := work 41) (.inl rfl) (s := u) ha ht W x
    refine (Runs.no (p := .seq appendFirst (.seq rhs appendSecond)) test
      (first.seq putX)).congr ?_ rfl
    funext q
    by_cases hq : q = work 41
    · subst q; rfl
    by_cases hb : q = work 42
    · subst q; rfl
    simp [u,Function.update_apply,hq,hb]

theorem dispatchWord_runs (ha : s a = []) (ht : s tmp = []) (hu : s aux = [])
    (x y : ℤ) (flag : Bool)
    (right : flag = true → scalar rhs c₂ W (s[work 41 ↦ enc W x ++ s (work 41)]) y) :
    let v := s[a ↦ enc W x]
    RunsLE (dispatchWord rhs) (v[work 52 ↦ flag :: v (work 52)])
      (s[work 41 ↦ enc W x ++ s (work 41)][work 42 ↦ enc W (if flag then y else x) ++ s (work 42)])
      (c₂+5*W+6) := by
  cases flag with
  | false =>
    exact (dispatchWord_exact (rhs := rhs) (c₂ := 0) (W := W) ha ht hu x y false
      (by simp)).le (by simp [dispatchWordTicks] <;> omega)
  | true =>
    obtain ⟨c,le,run⟩ := right rfl
    exact (dispatchWord_exact (W := W) ha ht hu x y true (fun _ => run)).le
      (by simp [dispatchWordTicks] <;> omega)

def pairCost (M r W c₁ c₂ : ℕ) := c₁ + (markCost M r + (c₂+5*W+6))

/-- The marker can run while the ordinary word is live. -/
def pairTicks (M r j k p W ordinary right : ℕ) :=
  let target := (blocks M r).idxOf (roundOffset M r j)*M+k
  ordinary + (markTicks M r j k p + dispatchWordTicks W right (decide (p = target)))

theorem emitPair_exact (ha : s a = []) (ht : s tmp = []) (hu : s aux = [])
    (h : SweepReady M r (s[work 3 ↦ []])) (free : s (work 31) = [])
    (a0 : s (work 49) = []) (b0 : s (work 50) = []) (c0 : s (work 51) = [])
    (j : ℕ) (hj : j < (M+1)^r) (ok : deg (roundOffset M r j) ≤ M)
    (top : s (work 3) = ulist (tuple M r j)) (k : Fin M) (hk : s (work 34) = unary k.val)
    (p : ℕ) (hp : s (work 40) = unary p) (x y : ℤ) (ordinary : Runs entry s (s[a ↦ enc W x]) c₁)
    (right : Runs rhs (s[work 41 ↦ enc W x ++ s (work 41)])
      (s[work 41 ↦ enc W x ++ s (work 41)][a ↦ enc W y]) c₂) :
    let i := (blocks M r).idxOf (roundOffset M r j)
    let z := if p = i*M+k.val then y else x
    Runs (emitPair entry rhs) s
      (s[work 41 ↦ enc W x ++ s (work 41)][work 42 ↦ enc W z ++ s (work 42)])
      (pairTicks M r j k.val p W c₁ c₂) := by
  intro i z
  let v := s[a ↦ enc W x]
  have ready : SweepReady M r (v[work 3 ↦ []]) := by
    refine ⟨rfl,h.bound,h.count,?_⟩
    intro b lo hi
    have cases' : b = 12 ∨ b = 13 ∨ b = 14 ∨ b = 15 ∨ b = 16 ∨ b = 17 := by omega
    rcases cases' with rfl|rfl|rfl|rfl|rfl|rfl <;> exact h.scratch _ lo hi
  have mark := markColumn_exact ready free a0 b0 c0 j hj ok top k hk p hp
  have step := dispatchWord_exact ha ht hu x y (decide (p = i*M+k.val)) (fun _ => right)
  simp only [decide_eq_true_eq] at step
  exact Runs.seq ordinary (mark.seq step)

theorem emitPair_runs (ha : s a = []) (ht : s tmp = []) (hu : s aux = [])
    (h : SweepReady M r (s[work 3 ↦ []])) (free : s (work 31) = [])
    (a0 : s (work 49) = []) (b0 : s (work 50) = []) (c0 : s (work 51) = [])
    (j : ℕ) (hj : j < (M+1)^r) (ok : deg (roundOffset M r j) ≤ M)
    (top : s (work 3) = ulist (tuple M r j)) (k : Fin M) (hk : s (work 34) = unary k.val)
    (p : ℕ) (hp : s (work 40) = unary p) (x y : ℤ) (ordinary : scalar entry c₁ W s x)
    (right : scalar rhs c₂ W (s[work 41 ↦ enc W x ++ s (work 41)]) y) :
    let i := (blocks M r).idxOf (roundOffset M r j)
    let z := if p = i*M+k.val then y else x
    RunsLE (emitPair entry rhs) s
      (s[work 41 ↦ enc W x ++ s (work 41)][work 42 ↦ enc W z ++ s (work 42)])
      (pairCost M r W c₁ c₂) := by
  obtain ⟨c,le,first⟩ := ordinary
  obtain ⟨d,ld,second⟩ := right
  refine (emitPair_exact ha ht hu h free a0 b0 c0 j hj ok top k hk p hp x y first second).le ?_
  have bound : (blocks M r).idxOf (roundOffset M r j) ≤ (M+1)^r :=
    (List.idxOf_lt_length_iff.mpr (blocks_mem.mpr ok)).le.trans (bankOrder_length _ _ _)
  refine Nat.add_le_add le (Nat.add_le_add
    (Nat.add_le_add (keepTicks_le M r j) (compareTicks_le bound k p)) ?_)
  change dispatchWordTicks _ _ _ ≤ _
  unfold dispatchWordTicks
  split <;> omega

end HasseCounting.Stack.SampleSweep.SystemTables
