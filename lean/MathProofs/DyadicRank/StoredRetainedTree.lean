import MathProofs.DyadicRank.StoredRetainedPass

/-! Fill omitted subtrees by the zero hierarchy. This is valid for
loopless hosts on a singleton or an empty list at any remaining depth. -/
noncomputable section
namespace DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Archive.Retained
variable {n q r i a d : ℕ} {vs : List (Fin n)} {G : Route.Input n}

def zeros (n q : ℕ) : (d : ℕ) → Hier.Store (Fin n) (ZMod q) d
  | 0 => fun _ _ => 0
  | d+1 => let z := zeros n q d; ⟨z,z,[],[]⟩

def interpret (q : ℕ) (f : Fin n → ℕ) :
    (d : ℕ) → ℕ → ℕ → Tree → Hier.Store (Fin n) (ZMod q) d
  | 0, _, _, _ => zeros n q 0
  | d+1, _, _, .tip => zeros n q (d+1)
  | d+1, i, a, .fork u v l t =>
    let k := a/2
    ⟨interpret q f d i k l,interpret q f d (i+k) (a-k) t,
      u.strip q f i (i+k),v.strip q f (i+k) i⟩

theorem zeros_spec (q r d : ℕ) (hG : ∀ x, x ∉ G x) (ha : vs.length ≤ 1) :
    Hier.Holds (Sparse.edge (ZMod q) G) d vs (zeros n q d) ∧ Hier.Fits r d (zeros n q d) := by
  induction d generalizing vs with
  | zero =>
    refine ⟨?_,trivial⟩
    intro x hx y hy
    have he := Finset.card_le_one.mp (vs.toFinset_card_le.trans ha) x hx y hy
    subst y
    simp [zeros,Sparse.edge,hG]
  | succ d ih =>
    have hl : DyadicRank.left vs = [] := by
      rw [DyadicRank.left,show vs.length/2 = 0 by omega,List.take_zero]
    have hr : DyadicRank.right vs = vs := by
      rw [DyadicRank.right,show vs.length/2 = 0 by omega,List.drop_zero]
    obtain ⟨hl',hf⟩ := ih (vs := []) (by simp)
    obtain ⟨hr',hg⟩ := ih ha
    simp [Hier.Holds,Hier.Fits,zeros,hl,hr,hl',hr',hf,hg]

structure Sound (q r : ℕ) (G : Route.Input n) (f : Fin n → ℕ) (d i a : ℕ)
    (vs : List (Fin n)) (t : Tree) : Prop where
  holds : Hier.Holds (Sparse.edge (ZMod q) G) d vs (interpret q f d i a t)
  fits : Hier.Fits r d (interpret q f d i a t)
  words : t.words ≤ 2*d*a*r

theorem tip (q r d i a : ℕ) (f : Fin n → ℕ) (hG : ∀ x, x ∉ G x) (ha : vs.length ≤ 1) :
    Sound q r G f d i a vs .tip := by
  obtain ⟨hu,hv⟩ := zeros_spec q r d hG ha
  cases d <;> exact ⟨hu,hv,Nat.zero_le _⟩

end DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Archive.Retained
