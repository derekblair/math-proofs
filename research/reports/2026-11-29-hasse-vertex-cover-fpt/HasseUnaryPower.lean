import HasseGridSize

/-! Unary power with a variable positive base, for the entry factor. -/
namespace HasseCounting.Stack.Layout
open Odometer Arith Routines Records
variable {K : Type} [DecidableEq K]
local notation:max s "[" k " ↦ " v "]" => Function.update s k v

def advancePower (P B D U T : K) : Flow K :=
  .seq (mulU P U B D T) <| .seq (dropAll P) <| .seq (copyAll D P T) (dropAll D)

def advanceCost (p b : ℕ) :=
  mulUCost p b + ((p+1) + ((2*(p*b)+2) + (p*b+1)))

theorem advance_runs {P B D U T : K} (h : [P,B,D,U,T].Nodup) {p b : ℕ} {s : Store K}
    (hp : s P = unary p) (hb : s B = unary b) (hd : s D = []) (hu : s U = []) (ht : s T = []) :
    RunsLE (advancePower P B D U T) s (s[P ↦ unary (p*b)]) (advanceCost p b) := by
  nodup_ne h
  have r := mulU_runs' (X := P) (X' := U) (Y := B) (Z := D) (T := T)
    (by nodup_intro) hp hu hb (z := 0) hd ht (v := p*b) rfl
  refine (r.seq ((dropU_runs (A := P) (a := p) (by simp [*])).seq
    ((copyU_runs (X := D) (Y := P) (T := T) (by nodup_intro) (x := p*b) (y := 0)
      (by simp [*]) (by simp [unary]) (by simp [*]) (v := p*b) rfl).seq
      (dropU_runs (A := D) (a := p*b) (by simp [*]))))).congr rfl ?_ le_rfl
  funext k
  chain_at k [P,D]

def powerU (E E' P B D U T : K) : Flow K :=
  .seq (put P true) (times E E' (advancePower P B D U T))

def powerCost (b e : ℕ) := 1 + (e*(advanceCost (b^e) b + 1)+e+2)

theorem powerU_runs {E E' P B D U T : K} (h : [E,E',P,B,D,U,T].Nodup) {b e : ℕ}
    {s : Store K} (pos : 0 < b) (hE : s E = unary e) (hE' : s E' = []) (hP : s P = [])
    (hB : s B = unary b) (hD : s D = []) (hU : s U = []) (hT : s T = []) :
    RunsLE (powerU E E' P B D U T) s (s[P ↦ unary (b^e)]) (powerCost b e) := by
  nodup_ne h
  let S : ℕ → Store K := fun j => s[E ↦ unary (e-j)][E' ↦ unary j][P ↦ unary (b^j)]
  have r1 : RunsLE (put P true) s (S 0) 1 := by
    refine ((put_runs P true s).le le_rfl).congr rfl ?_ le_rfl
    have u0 : unary 0 = [] := rfl
    have u1 : unary 1 = [true] := rfl
    funext k
    simp only [S,Nat.sub_zero,pow_zero,u0,u1]
    chain_at k [P,E',E]
  have t := Grid.times_loop (I := E) (I' := E') (p := advancePower P B D U T)
    (by assumption) e S (advanceCost (b^e) b) (fun j _ => by simp [S, *])
    (fun j _ => by simp [S, *]) ?_
  · refine (r1.seq t).congr rfl ?_ le_rfl
    funext k
    simp only [S]
    chain_at k [P,E',E]
  · intro j hj
    have hm : advanceCost (b^j) b ≤ advanceCost (b^e) b := by
      have he := Nat.pow_le_pow_right pos hj.le
      unfold advanceCost mulUCost
      gcongr
    refine ((advance_runs (P := P) (B := B) (D := D) (U := U) (T := T) (by nodup_intro)
      (p := b^j) (b := b) (by simp [S, *]) (by simp [S, *]) (by simp [S, *])
      (by simp [S, *]) (by simp [S, *])).mono hm).congr rfl ?_ le_rfl
    have e2 : e - j - 1 = e - (j+1) := by omega
    funext k
    simp only [S,pow_succ,e2]
    chain_at k [P,E',E]

end HasseCounting.Stack.Layout
