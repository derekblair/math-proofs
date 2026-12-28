import HasseAffineRows

/-! Guess a row family by differencing two consecutive states.
The guess has no authority. Only check can authorize a jump.
On failure retain the first checked instruction or horizontal band. -/
namespace HasseCounting.Stack.Replay.Batch

variable {K L : Type} [DecidableEq K]

def predict (s t : File K) : File K :=
  List.zipWith (fun (a b : K × Tape) => (a.1,List.zipWith (fun (x y : Bool × Span) =>
    (x.1, (⟨x.2.base,y.2.base-x.2.base⟩ : Span))) a.2 b.2)) s t

def limit (s : File K) (cap : ℕ) :=
  s.foldl (fun r p => p.2.foldl (fun w x =>
    if x.2.slope < 0 then min w ((x.2.base.toNat-1)/x.2.slope.natAbs) else w) r) cap

def allowance (c : Code K L) (s : File K) :=
  match c with
  | .take k _ => match read k s with
    | (_,a) :: _ => a.base.toNat
    | [] => 0
  | _ => 0

abbrev Jump (K L : Type) := Option L × File K × Tile

def trial (P : Program K L) (eq : MatchPC L) (fuel : ℕ) (l : L)
    (v : File K) (cap : ℕ) : Option (File K × Tile) :=
  match loop P eq 0 l fuel l v with
  | none => none
  | some (w,_) =>
    let line := predict v w
    let n := limit line cap
    if n < 3 then none else
      match check P eq fuel (n-1) l v line with
      | some r => some r
      | none => check P eq fuel (n/2-1) l v line

theorem trial_ok {P : Program K L} {eq : MatchPC L} {fuel cap : ℕ} {l : L}
    {v : File K} {r : File K × Tile} (h : trial P eq fuel l v cap = some r) :
    Follows P (some l) (memory v 0) (some l) (memory r.1 0) r.2.expand := by
  unfold trial at h
  split at h
  · contradiction
  · dsimp only at h
    split at h
    · contradiction
    · split at h
      · rename_i result hit
        cases h
        exact check_ok hit
      · exact check_ok h

-- Word 39 moves a counter mark. A short trial finds the unary loops
-- without speculatively traversing a whole reconstruction term.
-- Factor-bit dispatches (6 and 7) still need the full column budget.
private def rowDepth (fuel z : ℕ) := if z = 39 then min fuel 256 else fuel

/-- A counter test or a factor-bit dispatch can begin a long loop.
In particular a negative factor can change the lengths of *inner*
runs on every pass. No arithmetic operation is replaced by its value. -/
def jump (P : Program K L) (eq : MatchPC L) (fuel : ℕ)
    (l : L) (s : File K) : Option (Jump K L) :=
  match band P eq 0 l s with
  | none => none
  | some (j,t,b) =>
    let first : Jump K L := (j,t,⟨[b],1⟩)
    if b.1.base = 1 ∧ (b.2 = 6 ∨ b.2 = 7 ∨ b.2 = 39) ∧
        32 < allowance (P l) s ∧ eq.same l l = true then
      match trial P eq (rowDepth fuel b.2) l s (allowance (P l) s) with
      | some (u,x) => some (some l,u,x)
      | none => some first
    else some first

theorem jump_ok {P : Program K L} {eq : MatchPC L} {fuel : ℕ} {l : L}
    {v : File K} {r : Jump K L} (h : jump P eq fuel l v = some r) :
    Follows P (some l) (memory v 0) r.1 (memory r.2.1 0) r.2.2.expand := by
  unfold jump at h
  cases e : band P eq 0 l v with
  | none => rw [e] at h; contradiction
  | some z =>
    obtain ⟨j,t,b⟩ := z
    have first : Follows P (some l) (memory v 0) j (memory t 0) (Tile.mk [b] 1).expand := by
      have a := band_ok e 0 le_rfl
      change Follows P _ _ _ _ (([0] : List ℕ).flatMap fun i => expand i [b])
      simpa only [expand, List.flatMap_cons,List.flatMap_nil,List.append_nil] using a
    rw [e] at h
    dsimp only at h
    split at h
    · cases pass : trial P eq (rowDepth fuel b.2) l v (allowance (P l) v) with
      | none => rw [pass] at h; cases h; exact first
      | some x =>
        obtain ⟨u,d⟩ := x
        rw [pass] at h
        cases h
        exact trial_ok pass
    · cases h; exact first

end HasseCounting.Stack.Replay.Batch
