
namespace AgrawalIV1
open Real
open scoped BigOperators
set_option maxRecDepth 18000

/-- Each group is evaluated once, then updates all three numerators.
This is independent of the particular sound mass function used. -/
def finiteTripleSum (N l u : ℕ) (m : ℕ → ℕ) (M : ℕ) :
    ℕ → ℕ → ℕ × ℕ × ℕ
  | 0, _ => (0,0,0)
  | fuel+1, i =>
    if i<M then
      let v := min M (i+max 1 (finiteIntervalWidth l u i))
      let ts := finiteTripleSum N l u m M fuel v
      let W := (v-i)*max (m i) (m (v-1))
      let d := finiteIntervalDev N l u i v
      let term := fun r => W*expFast40 (quickExpIndex (devExpIndex (rateScaled r) d))
      (term 10+ts.1,term 32+ts.2.1,term 56+ts.2.2)
    else (0,0,0)

theorem finiteTripleSum_eq (N l u : ℕ) (m : ℕ → ℕ) (M fuel i : ℕ) :
    let ts := finiteTripleSum N l u m M fuel i
    let sum r := clippedBlockFold M (finiteIntervalWidth l u)
      (fun j v => finiteIntervalTermFn N l u r j v m) fuel i
    ts.1 = sum 10 ∧ ts.2.1 = sum 32 ∧ ts.2.2 = sum 56 := by
  induction fuel generalizing i with
  | zero => simp [finiteTripleSum,clippedBlockFold]
  | succ f ih =>
    rw [finiteTripleSum.eq_2]
    by_cases h : i<M
    · simp only [if_pos h,clippedBlockFold.eq_2]
      have hf := ih (min M (i+max 1 (finiteIntervalWidth l u i)))
      dsimp only at hf
      simp only [finiteIntervalTermFn,hf.1,hf.2.1,hf.2.2, and_self]
    · simp [h,clippedBlockFold]

private def finiteIntervalBool (c0 c1 c2 : ℕ) : Bool :=
  decide (((c0+65536:ℕ):ℤ) ≤ tangentNumerator (39/64) (rateScaled 10)) &&
  decide (((c1+65536:ℕ):ℤ) ≤ min (tangentNumerator (39/64) (rateScaled 32))
    (tangentNumerator (29/32) (rateScaled 32))) &&
  decide (((c2+65536:ℕ):ℤ) ≤ tangentNumerator (29/32) (rateScaled 56))

def finiteIntervalCheck3 (N l u : ℕ) (m : ℕ → ℕ) : Bool :=
  let M := min N 1599+1
  match finiteTripleSum N l u m M M 0 with
  | (a,b,c) => finiteIntervalBool a b c

private theorem finiteIntervalBool_match (X : ℕ × ℕ × ℕ) :
    (match X with | (a,b,c) => finiteIntervalBool a b c) =
      finiteIntervalBool X.1 X.2.1 X.2.2 := by
  rcases X with ⟨a,b,c⟩
  rfl

theorem finiteIntervalCheck3_eq (L N l u : ℕ) (m : ℕ → ℕ) :
    finiteIntervalCheck3 N l u m = finiteIntervalCheckFn L N l u m := by
  let M := min N 1599+1
  let ts := finiteTripleSum N l u m M M 0
  let F r := clippedBlockFold M (finiteIntervalWidth l u) (fun j v => finiteIntervalTermFn N l u r j v m) M 0
  obtain ⟨h0,h1,h2⟩ : ts.1 = F 10 ∧ ts.2.1 = F 32 ∧ ts.2.2 = F 56 :=
    finiteTripleSum_eq N l u m M M 0
  calc
    finiteIntervalCheck3 N l u m = finiteIntervalBool ts.1 ts.2.1 ts.2.2 :=
      finiteIntervalBool_match ts
    _ = finiteIntervalBool (F 10) (F 32) (F 56) := by
      exact congrArg₂ (fun a (p : ℕ×ℕ) => finiteIntervalBool a p.1 p.2)
        h0 (congrArg₂ Prod.mk h1 h2)
    _ = finiteIntervalCheckFn L N l u m := rfl

def finiteRouteCheck3 (L N : ℕ) (m : ℕ → ℕ) (l e : ℕ) : List ℕ → Bool
  | [] => decide (l=e)
  | u::xs => decide (l<u ∧ u≤finiteIntensityCap L N) &&
      finiteIntervalCheck3 N l u m && finiteRouteCheck3 L N m u e xs

theorem finiteRouteCheck3_eq (L N : ℕ) (m : ℕ → ℕ) (l e : ℕ) (p : List ℕ) :
    finiteRouteCheck3 L N m l e p = finiteRouteCheckFn L N m l e p := by
  induction p generalizing l with
  | nil => rfl
  | cons u p ih => simp only [finiteRouteCheck3,finiteRouteCheckFn,ih,finiteIntervalCheck3_eq L]

#print axioms finiteRouteCheck3_eq
end AgrawalIV1
