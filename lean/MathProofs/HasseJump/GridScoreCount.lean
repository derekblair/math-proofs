import MathProofs.HasseJump.GridScore
import MathProofs.HasseJump.SignedTransferLegal
import Mathlib.SetTheory.Cardinal.Finite

/-! # Counting assignments with a guaranteed full score

Strict penalties exclude all extra pairs at an optimum. If each
endpoint name is unique and the quota can be attained, recording the
two values in each block is a bijection on winning matrices.
-/

namespace HasseJump.Clique.Grid
open HasseTreedepth SignedDecisions

variable {V B X : Type} [Fintype V] [DecidableEq V]

section Unique
variable {b : V → B} {v : V → X} {up : V → Bool} {F : B → B → Prop}
  {R : V → V → Prop} [DecidableRel R] [IsStrictOrder V R]
  {w : V × V → ℤ} {good : B → X → X → Prop}
  (h : Wiring b v up F R) (hw : Rewards b v up w good)
  {S T : Selection V} {l r : B → X}

include h hw

theorem records_unique (ok : Feasible (coversB R) S)
    {l' r' : B → X} (x : Records b v w S l r) (y : Records b v w S l' r') :
    l = l' ∧ r = r' := by
  have point (i) : l i = l' i ∧ r i = r' i := by
    obtain ⟨a,c,m,e,j,k⟩ := x i
    obtain ⟨d,t,n,f,u,z⟩ := y i
    have same : (a,c) = (d,t) := paid_inj h hw ok m n (e.trans f.symm)
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj same
    exact ⟨j.symm.trans u,k.symm.trans z⟩
  exact ⟨funext fun i => (point i).1,funext fun i => (point i).2⟩

theorem recorded_winner_unique
    (inj : ∀ a c, b a = b c → v a = v c → up a = up c → a = c)
    (neg : ∀ a c, ¬ Prize b v up good a c → w (a,c) < 0)
    (win : S ∈ winners w R) (other : T ∈ winners w R)
    (x : Records b v w S l r) (y : Records b v w T l r) : S = T := by
  have same {A D : Selection V} (wa : A ∈ winners w R)
      (p : Records b v w A l r) (q : Records b v w D l r)
      (a c : V) (hit : A a c = true) : D a c = true := by
    have ok := Active.winner_legal wa
    have goodAC : Prize b v up good a c :=
      Classical.byContradiction fun no => (neg a c no).not_ge (ok.2 a c hit)
    have positive : (a,c) ∈ paid w A := (paid_iff hw).mpr ⟨hit,goodAC⟩
    obtain ⟨d,t,m,e,j,k⟩ := p (b a)
    have eq : (d,t) = (a,c) := paid_inj h hw ok.1 m positive e
    have start : v d = v a := congrArg v (congrArg Prod.fst eq)
    have finish : v t = v c := congrArg v (congrArg Prod.snd eq)
    obtain ⟨g,u,n,f,z,s⟩ := q (b a)
    obtain ⟨used,low,high,both,_⟩ := (paid_iff hw).mp n
    have left := inj g a f (z.trans (j.symm.trans start)) (low.trans goodAC.1.symm)
    have right := inj u c (both.symm.trans (f.trans goodAC.2.2.1))
      (s.trans (k.symm.trans finish)) (high.trans goodAC.2.1.symm)
    rw [← left,← right]
    exact used
  funext a c
  exact Bool.eq_iff_iff.mpr ⟨same win x y a c,same other y x a c⟩

end Unique

variable [Fintype B] [DecidableEq B]

theorem winner_count (b : V → B) (v : V → X) (up : V → Bool) (F : B → B → Prop)
    (R : V → V → Prop) [DecidableRel R] [IsStrictOrder V R]
    (w : V × V → ℤ) (good : B → X → X → Prop)
    (h : Wiring b v up F R) (hw : Rewards b v up w good)
    (onto : ∀ i x d, ∃ a, b a = i ∧ v a = x ∧ up a = d)
    (rank : ∃ f : B → ℕ, ∀ i j, F i j → f i < f j)
    (inj : ∀ a c, b a = b c → v a = v c → up a = up c → a = c)
    (neg : ∀ a c, ¬ Prize b v up good a c → w (a,c) < 0)
    (exists_pair : ∃ l r, Compatible F good l r) :
    (winners w R).card = Nat.card {p : (B → X) × (B → X) // Compatible F good p.1 p.2} := by
  let A := {p : (B → X) × (B → X) // Compatible F good p.1 p.2}
  have read (S : ↥(winners w R)) : ∃ p : A, Records b v w S.val p.val.1 p.val.2 := by
    have full := (winner_quota b v up F R w good h hw onto rank S.val S.property).mpr exists_pair
    obtain ⟨l,r,valid,save⟩ := decode_quota h hw rank (Active.winner_legal S.property).1 full.ge
    exact ⟨⟨(l,r),valid⟩,save⟩
  choose f save using read
  have bij : Function.Bijective f := by
    constructor
    · intro S T eq
      have same := save S
      rw [eq] at same
      exact Subtype.ext (recorded_winner_unique h hw inj neg S.property T.property same (save T))
    · intro p
      obtain ⟨S,ok,eq,out⟩ := encode_quota h hw onto rank p.property
      have win : S ∈ winners w R := (mem_winners w R S).mpr
        ⟨ok,fun _ ht => (score_bound h hw ht).trans_eq eq.symm⟩
      obtain ⟨a,c⟩ := records_unique h hw ok (save ⟨S,win⟩) out
      exact ⟨⟨S,win⟩,Subtype.ext (Prod.ext a c)⟩
  have count := Nat.card_congr (Equiv.ofBijective f bij)
  rw [Nat.card_eq_fintype_card,Fintype.card_coe] at count
  exact count

end HasseJump.Clique.Grid
