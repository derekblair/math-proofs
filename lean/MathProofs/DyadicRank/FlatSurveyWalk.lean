import MathProofs.DyadicRank.FlatSurveyTick

/-! Charge one frontier step for each data cell and a second
only on digit growth. Both heads return home. The suffix s is
the space ahead of the frontier, not the whole blank region. -/
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool.Gauge.Survey

def walk : List Unit → List Bool → List Bool × ℕ
  | [], xs => (xs,1)
  | _ :: s, xs =>
    let t := tick s xs
    match t.1 with
    | none => (xs,t.2+3)
    | some (ys,b) =>
      let r := match b with
        | false => walk s ys
        | true =>
          match s with
          | [] => (xs,0)
          | _ :: rest => walk rest ys
      (r.1,r.2+t.2+3)

/-- Termination at the marker or a failed carry at the last cell. -/
def Finish (B : ℕ) (xs : List Bool) (c : ℕ) : Prop :=
  (B = amount xs + xs.length ∧ c = 1) ∨
  (B = amount xs + xs.length + 1 ∧ (ripple xs).1.length = xs.length + 1 ∧
    zeros xs = xs.length ∧ c = 3*xs.length + 5)

def Reached (B : ℕ) (xs : List Bool) (r : List Bool × ℕ) : Prop :=
  Short r.1 ∧ ∃ c, Finish B r.1 c ∧
    r.2 + 9*amount xs + 3*xs.length + 4*zeros r.1 =
      9*amount r.1 + 3*r.1.length + 4*zeros xs + c

theorem advance {B f : ℕ} {xs : List Bool} {r : List Bool × ℕ}
    (hf : f + 3*xs.length = (ripple xs).2 + 3*(ripple xs).1.length)
    (hr : Reached B (ripple xs).1 r) :
    Reached B xs (r.1,r.2+f+3) := by
  obtain ⟨hs,c,hc,he⟩ := hr
  obtain ⟨ha,hz⟩ := ripple_eq xs
  refine ⟨hs,c,hc,?_⟩
  dsimp only
  omega

theorem at_end (xs : List Bool) (hx : Short xs) :
    Reached (0+amount xs+xs.length) xs (walk [] xs) := by
  rw [Nat.zero_add]
  refine ⟨hx,1,Or.inl ⟨rfl,rfl⟩,?_⟩
  dsimp only [walk]
  omega

end DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool.Gauge.Survey
