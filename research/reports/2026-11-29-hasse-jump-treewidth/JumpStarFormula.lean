import JumpStarCounting

/-! # Exact query parameters and polynomial overhead from a formula

Specialize before taking the parameter majorants used for arbitrary
reductions. Even a zero weight gives at least two clique levels.
-/

namespace JumpStar.Formula
open HasseTreedepth Param
open HasseJump.WeightedCNF (Input weighted toClique toClique_count pts_toClique clique_size)
open HasseJump.AnchorOrder (Batch fours)

variable {w : ℕ}

def source (x : Input w) : Matrix.Input := ((toClique x).2,(toClique x).1)

noncomputable def ask (x : Input w) := Matrix.jobs (source x)

def read (z : Input w × Batch.Transcript) := Matrix.readCount (source z.1,z.2)

theorem levels (x : Input w) : 2 ≤ (source x).1 := by
  have pos : 0 < (2*x.val.1+1)^w := Nat.pow_pos (Nat.succ_pos _)
  change 2 ≤ x.val.1 + 1*(1+(2*x.val.1+1)^w)
  omega

theorem parameters (x : Input w) :
    let r := x.val.1 + 1 + (2*x.val.1+1)^w
    (ask x).length = r ∧ ∀ q ∈ ask x, fours.param q.2 = 2*(r^2+1) := by
  have e : (source x).1 = x.val.1 + 1 + (2*x.val.1+1)^w := by
    change x.val.1 + 1*(1+(2*x.val.1+1)^w) = _
    rw [one_mul,add_assoc]
  constructor
  · rw [ask,Matrix.jobs_length,ite_eq_right (Nat.not_lt.mpr (levels x)),e]
  · intro q h
    rw [Matrix.jobs_param (source x) q h,e]

theorem correct (hw : 1 ≤ w) (x : Input w) :
    read (x,(ask x).map Batch.answered) = (weighted w).value x :=
  (Matrix.readCount_eq (source x)).trans (toClique_count hw x).symm

theorem polynomial (M : CostModel) (w : ℕ) :
    ∃ t u, M.Runs (ask (w := w)) t ∧ M.Runs (read (w := w)) u ∧
      PolyIn (fun x : Input w =>
        t x + u (x,(ask x).map Batch.answered) + csize (ask x)) csize := by
  have mk := pts_toClique (M := M) w
  have src : PTS M (source (w := w)) := mk.snd'.pair mk.fst'
  obtain ⟨s,make,ps⟩ := src.1
  obtain ⟨a,first⟩ := M.fst (α := Input w) (β := Batch.Transcript)
  obtain ⟨b,last⟩ := M.snd (α := Input w) (β := Batch.Transcript)
  obtain ⟨t,u,emit,recover,p,_⟩ := Matrix.countReduction M
  have small : PolyIn (fun x : Input w => (source x).2.m + (source x).1) csize :=
    PolyIn.mono mk.2 fun x => clique_size (toClique x)
  have total := ((ps.add ps).add (PolyIn.const (a+b))).add (PolyIn.comp (f := source) p small)
  have gen := M.comp make emit
  have dec := M.comp (M.pair (M.comp first make) last) recover
  refine ⟨_,_,gen,dec,?_⟩
  apply total.mono
  intro x
  apply le_of_eq
  change s x + t (source x) + (a+s x+b+u (source x,Matrix.transcript (source x))) +
    csize (Matrix.jobs (source x)) = _
  ac_rfl

#check parameters
#check polynomial
#check correct
#print axioms source
#print axioms ask
#print axioms read
#print axioms levels
#print axioms parameters
#print axioms correct
#print axioms polynomial

end JumpStar.Formula
