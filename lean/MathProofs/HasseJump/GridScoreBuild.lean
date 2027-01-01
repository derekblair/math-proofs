import MathProofs.HasseJump.GridScoreRead

/-! # Realizing a compatible pair of assignments

Choose one lower and one upper endpoint in each block, and tie them
at the block rank plus one. Place the unused lower vertices first and
the unused upper vertices last.
-/

namespace HasseJump.Clique.Grid
open HasseTreedepth Finset SignedDecisions

variable {V B X : Type} [Fintype V] [DecidableEq V] [Fintype B] [DecidableEq B]
  {b : V → B} {v : V → X} {up : V → Bool} {F : B → B → Prop}
  {R : V → V → Prop} [DecidableRel R] {w : V × V → ℤ}
  {good : B → X → X → Prop} {l r : B → X}

private def pick (b : V → B) (L U : B → V) (a c : V) :=
  decide (a = L (b a) ∧ c = U (b c) ∧ b a = b c)

private theorem pick_ok (h : Wiring b v up F R)
    (rank : ∃ f : B → ℕ, ∀ i j, F i j → f i < f j)
    {L U : B → V} (lo : ∀ i, up (L i) = false) (hi : ∀ i, up (U i) = true)
    (glue : ∀ i j, F i j → v (L j) = v (U i)) :
    Feasible (coversB R) (pick b L U) := by
  obtain ⟨f,hf⟩ := rank
  let g (a : V) := bif up a then
      (if a = U (b a) then f (b a)+1 else univ.sup f+2)
    else (if a = L (b a) then f (b a)+1 else 0)
  have hit (a c) : pick b L U a c = true ↔ a = L (b a) ∧ c = U (b c) ∧ b a = b c :=
    decide_eq_true_iff
  refine ⟨?_,?_,?_,g,?_⟩
  · intro a c s
    obtain ⟨x,y,e⟩ := (hit a c).mp s
    exact (coversB_eq_true R).mpr ((h a c).mpr
      ⟨(congrArg up x).trans (lo _),(congrArg up y).trans (hi _),Or.inl e⟩)
  · intro a c d s t
    obtain ⟨_,y,e⟩ := (hit a c).mp s
    obtain ⟨_,z,m⟩ := (hit a d).mp t
    exact y.trans ((congrArg U (e.symm.trans m)).trans z.symm)
  · intro c a d s t
    obtain ⟨x,_,e⟩ := (hit a c).mp s
    obtain ⟨z,_,m⟩ := (hit d c).mp t
    exact x.trans ((congrArg L (e.trans m.symm)).trans z.symm)
  · intro a c arc
    obtain ⟨ua,uc,path⟩ := (h a c).mp ((coversB_eq_true R).mp arc)
    simp only [g,ua,uc,Bool.cond_true,Bool.cond_false]
    constructor
    · intro s
      obtain ⟨x,y,e⟩ := (hit a c).mp s
      rw [ite_eq_left x,ite_eq_left y,e]
    intro miss
    have bound : f (b a) ≤ univ.sup f := Finset.le_sup (f := f) (mem_univ _)
    by_cases x : a = L (b a)
    · rw [ite_eq_left x]
      by_cases y : c = U (b c)
      · rw [ite_eq_left y]
        rcases path with e | forward | ⟨back,ne⟩
        · exact (Bool.eq_false_iff.mp miss ((hit a c).mpr ⟨x,y,e⟩)).elim
        · exact Nat.succ_lt_succ (hf _ _ forward)
        · exact (ne ((congrArg v x).trans ((glue _ _ back).trans (congrArg v y).symm))).elim
      · rw [ite_eq_right y]
        omega
    · rw [ite_eq_right x]
      split <;> omega

theorem encode_quota (h : Wiring b v up F R) (hw : Rewards b v up w good)
    (onto : ∀ i x d, ∃ a, b a = i ∧ v a = x ∧ up a = d)
    (rank : ∃ f : B → ℕ, ∀ i j, F i j → f i < f j) (valid : Compatible F good l r) :
    ∃ S, Feasible (coversB R) S ∧ score w S = (Fintype.card B : ℤ) ∧ Records b v w S l r := by
  choose L bl vl lo using fun i => onto i (l i) false
  choose U bu vu hi using fun i => onto i (r i) true
  have glue (i j) (ij : F i j) : v (L j) = v (U i) := by rw [vl,vu,valid.2 i j ij]
  let S := pick b L U
  have chosen (i) : S (L i) (U i) = true := by simp [S,pick,bl,bu]
  have prize (i) : Prize b v up good (L i) (U i) := by
    refine ⟨lo i,hi i,(bl i).trans (bu i).symm,?_⟩
    rw [bl,vl,vu]
    exact valid.1 i
  refine ⟨S,pick_ok h rank lo hi glue,?_,fun i => ⟨L i,U i,
    (paid_iff hw).mpr ⟨chosen i,prize i⟩,bl i,vl i,vu i⟩⟩
  have total : ∑ i : B, w (L i,U i) = (Fintype.card B : ℤ) := by
    have one (i) := (hw _ _).1 (prize i)
    simp only [one,sum_const,card_univ,nsmul_eq_mul,mul_one]
  rw [← total,score]
  symm
  refine sum_bij (fun i _ => (L i,U i)) (fun i _ => mem_arcsOf.mpr (chosen i)) ?_ ?_
    (fun _ _ => rfl)
  · intro i _ j _ eq
    exact (bl i).symm.trans ((congrArg b (congrArg Prod.fst eq)).trans (bl j))
  · rintro ⟨a,c⟩ m
    have hit := mem_arcsOf.mp m
    simp only [S,pick,decide_eq_true_eq] at hit
    obtain ⟨x,y,e⟩ := hit
    exact ⟨b a,mem_univ _,Prod.ext x.symm ((congrArg U e).trans y.symm)⟩

end HasseJump.Clique.Grid
