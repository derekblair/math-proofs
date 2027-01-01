import MathProofs.DyadicRank.MomentFastSieve

/-! Keep the actual arity and multiplicity of each leaf when removing
the host factor. Only the auxiliary search runs outside the recurrence. -/
noncomputable section
namespace DyadicRank.MomentGrid

def pathsRow (n d b M α m p : ℕ) :=
  let B := bits n b
  searchRow n B + ((2+m)*WordSieve.rowColumns 1 b M + leafRow n d B α m m p)

def injectRow (n d b M α p : ℕ) :=
  let B := bits n b
  let calls := WordSieve.leafSum p (fun j => leafRow n d B α 1 j j)
  searchRow n B + (WordSieve.columns b 1 M p + calls) +
    3*Sieve.overheadCost 1 p*(b+α+1)

theorem paths_rows (n d b M α m p : ℕ) (hd : d = Nat.clog 2 n) :
    pathsBound n d b M α 1 m p ≤ (n+1)*pathsRow n d b M α m p := by
  let B := bits n b
  refine (Nat.add_le_add (setup_rows n B) (Nat.add_le_add (input_rows n b M m)
    (leaf_rows n d B α m m p hd))).trans_eq ?_
  dsimp only [pathsRow,B]
  ring

theorem inject_rows (n d b M α p : ℕ) (hd : d = Nat.clog 2 n) :
    injectBound n d b M α 1 p ≤ (n+1)*injectRow n d b M α p := by
  let B := bits n b
  have hc : branches n d B α 1 p ≤
      (n+1)*WordSieve.leafSum p (fun j => leafRow n d B α 1 j j) :=
    leafSum_scale p (n+1) (fun j => leafBound n d B α 1 1 j j)
      (fun j => leafRow n d B α 1 j j) (fun j _ => leaf_rows n d B α 1 j j hd)
  have hs := Nat.mul_le_mul_right (b+α+1) (Nat.mul_le_mul_left 3 (overhead_rows n p))
  refine (Nat.add_le_add (Nat.add_le_add (setup_rows n B)
    (Nat.add_le_add (columns_rows b n M p) hc)) hs).trans_eq ?_
  dsimp only [injectRow,B]
  ring

theorem pathsBound_fast (n d b M α r m p : ℕ) (hd : d = Nat.clog 2 n)
    (hr : 1 ≤ r) (hp : 3 ≤ p) :
    pathsBound n d b M α r m p ≤ rankScale r p * ((n+1)*pathsRow n d b M α m p) :=
  (pathsBound_scale n d b M α m hr hp).trans (Nat.mul_le_mul_left _ (paths_rows _ _ _ _ _ _ _ hd))

theorem injectBound_fast (n d b M α r p : ℕ) (hd : d = Nat.clog 2 n)
    (hr : 1 ≤ r) (hp : 3 ≤ p) :
    injectBound n d b M α r p ≤ rankScale r p * ((n+1)*injectRow n d b M α p) :=
  (injectBound_scale n d b M α hr hp).trans (Nat.mul_le_mul_left _ (inject_rows _ _ _ _ _ _ hd))

end DyadicRank.MomentGrid
