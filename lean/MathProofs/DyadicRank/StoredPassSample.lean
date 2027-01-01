import MathProofs.DyadicRank.StoredPassPaint

/-! Reset the sample in place. An accepted hit adds one matrix
column, using the remainder obtained by rereading the key. -/
namespace DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine
open Site Action Code

variable {a w q : ℕ} {h g b : Store} {m : Array ℕ}

def Square (a : ℕ) (h : Store) (m : Array ℕ) :=
  ∀ k < a*a, h (mat k) = cell m k

def Vector (a : ℕ) (h : Store) (f : ℕ → ℕ) :=
  ∀ x < a, h (sampleCell x) = f x

def Local (a : ℕ) (h g : Store) := ∀ s, (∀ i < a, s ≠ sampleCell i) → g s = h s

theorem Local.chain (hh : Local a h g) (hg : Local a g b) : Local a h b :=
  fun s hs => (hg s hs).trans (hh s hs)

theorem Local.square (hg : Local a h g) (hm : Square a h m) : Square a g m :=
  fun k hk => (hg _ (by simp)).trans (hm k hk)

def reset (a : ℕ) := loop (fun x => write (sampleCell x) 0 (done ())) (List.range a)
def addHit (q a k : ℕ) := loop (fun x =>
  read (sampleCell x) fun z => read (mat (x*a+k%a)) fun v =>
    write (sampleCell x) ((z+v)%q) (done ())) (List.range a)

def addLog (a k : ℕ) := (List.range a).flatMap fun x =>
  [rd (sampleCell x),rd (mat (x*a+k%a)),wr (sampleCell x)]

theorem reset_spec (w a : ℕ) (h : Store) :
    ∃ g, Steps w (reset a) h () g ((List.range a).map fun x => wr (sampleCell x)) ∧
      Vector a g (fun _ => 0) ∧ Local a h g := by
  rw [List.map_eq_flatMap]
  unfold reset Vector Local
  exact sweep sampleCell (fun _ => 0) _ _ (fun _ _ e => Site.sampleCell.inj e)
    (fun _ _ _ _ => .put (Nat.two_pow_pos _) .stop)

def inc (q a k : ℕ) (m : Array ℕ) (f : ℕ → ℕ) :=
  fun x => (f x + cell m (x*a+k%a)) % q

theorem hit_spec (hq : 0 < q) (hw : q ≤ 2^w) (hm : Square a h m)
    {f : ℕ → ℕ} (hv : Vector a h f) (k : ℕ) :
    ∃ g, Steps w (addHit q a k) h () g (addLog a k) ∧
      Vector a g (inc q a k m f) ∧ Local a h g := by
  unfold addHit addLog Vector Local
  refine sweep sampleCell _ _ _ (fun _ _ e => Site.sampleCell.inj e) ?_
  intro x hx u hu
  refine .get (.get (.put ((Nat.mod_lt _ hq).trans_le hw) ?_))
  rw [hu _ (.inr rfl),hv x hx,hu (mat _) (.inl (by simp)),
    hm _ (hit_key_lt (le_refl _) hx (Nat.mod_lt k (Nat.zero_lt_of_lt hx)))]
  exact .stop

def accum (q a : ℕ) (m : Array ℕ) (ks : List ℕ) (f : ℕ → ℕ) (x : ℕ) :=
  ks.foldl (fun z k => (z + cell m (x*a+k%a)) % q) (f x)

theorem value_spec {ks : List ℕ} (hv : Vector a h (accum q a m ks (fun _ => 0))) :
    Vector a h (cell (sample q a m ks)) := by
  intro x hx
  rw [sample,read_cell _ _ hx]
  exact hv x hx

end DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine
