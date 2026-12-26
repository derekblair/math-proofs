import MathProofs.ATSPCore.CellWordSim

/-! Runs of the cell evaluator at the subset level: a binary counter visits every subset of
the mask, the balanced ones run their midpoints, and the evaluator of every depth computes
the midpoint recursion. Its cell time is linear in the call count of the recursion. -/
noncomputable section
namespace ATSPCore.Cells
open Finset Circuit
open scoped Classical

variable {V Q : Type} {b : ℕ}

section Sim
variable [DecidableEq V] [DecidableEq Q] [Fintype V] [Fintype Q]
variable (ov : Emit.Order V) (oq : Emit.Order Q) (c : Arithmetic b) (n : ℕ)
variable {w : Word.Step V Q} {M : ℤ}


/-! ### Depth `j+1`: the subsets -/

/-- Cells that one subset pass of depth `j+1` may change. -/
def PassW (j : ℕ) : WordCell V Q b → Prop
  | .zero | .table .. => False
  | .reg _ | .op _ | .tmp _ | .row .. | .any | .same | .carry | .t | .u | .ok | .seen => True
  | .mask i _ | .src i _ | .dst i _ | .size i _ => i ≤ j
  | .sub i _ | .below i _ | .more i | .res i _ | .first i _ | .wait i _ | .cur i _ | .go i =>
    i ≤ j+1

omit [Fintype V] [Fintype Q] [DecidableEq V] [DecidableEq Q] in
lemma passW_of_mid {j : ℕ} {z : WordCell V Q b} (h : MidW j z) : PassW j z := by
  cases z <;> simp_all [MidW,PassW] <;> omega

omit [Fintype V] [Fintype Q] [DecidableEq V] [DecidableEq Q] in
lemma low_of_pass {j : ℕ} {z : WordCell V Q b} (h : PassW j z) : Low (j+1) z := by
  cases z <;> simp_all [PassW,Low]
  omega

/-- The subset of pass `i`: the bits of `i` spread over the letters of the mask. -/
def pick (S : Finset V) (i : ℕ) : Finset V :=
  univ.filter fun v => visitSet (fun v => decide (v ∈ S)) ov.items i v = true

omit [DecidableEq Q] [Fintype Q] in
lemma mem_pick {S : Finset V} {i : ℕ} {v : V} :
    v ∈ pick ov S i ↔ visitSet (fun v => decide (v ∈ S)) ov.items i v = true := by
  simp [pick]

omit [DecidableEq Q] [Fintype Q] in
lemma pick_sub (S : Finset V) (i : ℕ) : pick ov S i ⊆ S := fun v hv => by
  simpa using visit_sub _ _ i ((mem_pick ov).mp hv)

omit [DecidableEq Q] [Fintype Q] in
lemma toFinset_items : ov.items.toFinset = univ := by
  ext v
  simp [ov.full v]

omit [DecidableEq Q] [Fintype Q] in
lemma places_mask (S : Finset V) : places (fun v => decide (v ∈ S)) ov.items = S.card := by
  rw [places_eq_card _ ov.nodup,toFinset_items]
  congr 1
  ext v
  simp

/-- The running minimum after the first `i` subset passes. -/
def acc (w : Word.Step V Q) (j : ℕ) (S : Finset V) (x y : Q) : ℕ → Option ℤ
  | 0 => none
  | i+1 => if (pick ov S i).card = S.card/2 then
      oq.items.foldl (fun r z => Word.better r (Word.combine (Word.solve w j (pick ov S i) x z)
        (Word.solve w j (S \ pick ov S i) z y))) (acc w j S x y i)
    else acc w j S x y i

omit [DecidableEq Q] in
lemma acc_safe (h : StepBound w M) (pos : 0 ≤ M) (width : (n:ℤ)*M < 2^b) {j : ℕ}
    {S : Finset V} (hS : S.card ≤ n) (lev : S.card ≤ 2^(j+1)) {x y : Q} :
    ∀ i, Safe b (acc ov oq w j S x y i)
  | 0 => safe_zero b
  | i+1 => by
    rw [acc]
    split
    next half =>
      have hsub := pick_sub ov S i
      have cS := card_le_card hsub
      have cD : (S \ pick ov S i).card = S.card - S.card/2 := by
        rw [card_sdiff_of_subset hsub,half]
      have lA : (pick ov S i).card ≤ 2^j := by rw [pow_succ] at lev; omega
      have lD : (S \ pick ov S i).card ≤ 2^j := by rw [pow_succ] at lev; omega
      exact fold_safe (fun z => child_sum_safe h pos width (n := n) (by omega) lA lD x z y) _
        (acc_safe h pos width hS lev i)
    next => exact acc_safe h pos width hS lev i

omit [DecidableEq Q] in
lemma le_acc {j : ℕ} {S : Finset V} {x y : Q} (d : ℤ) : ∀ N, Word.Le (acc ov oq w j S x y N) d ↔
    ∃ i < N, (pick ov S i).card = S.card/2 ∧ ∃ z, Word.Le (Word.combine
      (Word.solve w j (pick ov S i) x z) (Word.solve w j (S \ pick ov S i) z y)) d
  | 0 => by simp [acc,Word.Le]
  | N+1 => by
    rw [acc]
    split
    next half =>
      rw [le_fold,le_acc d N]
      constructor
      · rintro (⟨i,hi,hc,z,hz⟩|⟨z,-,hz⟩)
        · exact ⟨i,by omega,hc,z,hz⟩
        exact ⟨N,by omega,half,z,hz⟩
      rintro ⟨i,hi,hc,z,hz⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi|rfl
      · exact .inl ⟨i,hi,hc,z,hz⟩
      exact .inr ⟨z,oq.full z,hz⟩
    next half =>
      rw [le_acc d N]
      constructor
      · rintro ⟨i,hi,hc,z,hz⟩
        exact ⟨i,by omega,hc,z,hz⟩
      rintro ⟨i,hi,hc,z,hz⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi|rfl
      · exact ⟨i,hi,hc,z,hz⟩
      exact absurd hc half

omit [DecidableEq Q] in
/-- After all passes the running minimum is the midpoint recursion of depth `j+1`. -/
theorem acc_solve {j : ℕ} {S : Finset V} {x y : Q} :
    acc ov oq w j S x y (2^S.card) = Word.solve w (j+1) S x y := by
  apply Stream.ext_cost
  intro d
  rw [le_acc,Word.solve,Word.le_best]
  constructor
  · rintro ⟨i,-,hc,z,hz⟩
    refine ⟨pick ov S i,mem_powersetCard.mpr ⟨pick_sub ov S i,hc⟩,?_⟩
    rw [Word.le_best]
    exact ⟨z,mem_univ z,by convert hz⟩
  rintro ⟨A,hA,hz⟩
  obtain ⟨sub,card⟩ := mem_powersetCard.mp hA
  rw [Word.le_best] at hz
  obtain ⟨z,-,hz⟩ := hz
  obtain ⟨i,hi,hv⟩ := visit_cover (fun v => decide (v ∈ S)) ov.nodup
    (a := fun v => decide (v ∈ A)) fun v _ hv => by simpa using sub (by simpa using hv)
  have e : pick ov S i = A := by
    ext v
    rw [mem_pick,hv v (ov.full v)]
    simp
  rw [places_mask] at hi
  subst e
  exact ⟨i,hi,card,z,by convert hz⟩

/-- The steps of one subset pass besides its midpoints. -/
def passFee (Nv n : ℕ) := n + Nv*(2*n) + (2*n+1) + 1 + (4*Nv+1) + 1

/-- One subset pass: the size test, the midpoints of a balanced subset, the next subset. -/
theorem subset_pass (h : StepBound w M) (pos : 0 ≤ M) (width : (n:ℤ)*M < 2^b) {j : ℕ}
    {T : ℕ → ℕ} {child : Cmd (WordCell V Q b)} (hc : Evaluates n w j T child)
    {S : Finset V} (hS : S.card ≤ n) (lev : S.card ≤ 2^(j+1)) {x y : Q} {i : ℕ}
    (hi : i < 2^S.card) (s : Store (WordCell V Q b)) (ht : Tabled w s) (ha : Args s (j+1) S x y)
    (hsz : ∀ k < 2*n, s (.size (j+1) k) = decide (k < S.card))
    (hv : ∀ v, s (.sub (j+1) v) = visitSet (fun v => decide (v ∈ S)) ov.items i v)
    (hr : ∀ l, s (.res (j+1) l) = packed b (acc ov oq w j S x y i) l) :
    ∃ s' u, Runs (subsetStep ov oq c n j child) s s' u ∧
      u ≤ passFee ov.items.length n +
        (if (pick ov S i).card = S.card/2 then midFee ov.items.length oq.items.length b T S.card
          else 0) ∧
      (∀ v, s' (.sub (j+1) v) = visitSet (fun v => decide (v ∈ S)) ov.items (i+1) v) ∧
      s' (.more (j+1)) = decide (i+1 < 2^S.card) ∧
      (∀ l, s' (.res (j+1) l) = packed b (acc ov oq w j S x y (i+1)) l) ∧
      ∀ z, ¬ PassW j z → s' z = s z := by
  -- the size of the subset
  obtain ⟨s₁,u₁,r₁,b₁,v₁,k₁⟩ := count_run (row := fun k => WordCell.below (j+1) k) (t := .t)
    (bit := fun v => .sub (j+1) v) (fun _ _ e => by simpa using e) n ov.items
    (fun _ _ => ⟨fun _ _ e => by simpa using e,by simp,by simp,by simp⟩) s
  have pc : places (fun v => s (.sub (j+1) v)) ov.items = (pick ov S i).card := by
    rw [places_eq_card _ ov.nodup,toFinset_items]
    congr 1
    ext v
    simp [hv,mem_pick]
  have f₁ (z : WordCell V Q b) (hz : ¬ PassW j z) : s₁ z = s z :=
    k₁ z (fun k _ => by rintro rfl; simp [PassW] at hz) (by rintro rfl; simp [PassW] at hz)
  have hsub := pick_sub ov S i
  have cP : (pick ov S i).card ≤ n := (card_le_card hsub).trans hS
  -- compare with half of the mask
  obtain ⟨s₂,r₂,v₂,k₂⟩ := half_run (ok := (WordCell.ok : WordCell V Q b)) (t := .t)
    (low := fun k => .below (j+1) k) (high := fun k => .size (j+1) k) (by simp)
    (fun _ => ⟨by simp,by simp⟩) (fun _ => ⟨by simp,by simp⟩) cP hS s₁
    (fun k hk => by rw [v₁ k hk,pc]) (fun k hk => by rw [k₁ _ (by simp) (by simp),hsz k hk])
  have f₂ (z : WordCell V Q b) (hz : ¬ PassW j z) : s₂ z = s z := by
    rw [k₂ z (by rintro rfl; simp [PassW] at hz) (by rintro rfl; simp [PassW] at hz),f₁ z hz]
  -- the midpoints of a balanced subset
  have main : ∃ s₃ u₃, Runs (.test .ok (midLoop ov oq c j child) .nop) s₂ s₃ u₃ ∧
      u₃ ≤ 1 + (if (pick ov S i).card = S.card/2 then
        midFee ov.items.length oq.items.length b T S.card else 0) ∧
      (∀ l, s₃ (.res (j+1) l) = packed b (acc ov oq w j S x y (i+1)) l) ∧
      ∀ z, ¬ MidW j z → s₃ z = s₂ z := by
    by_cases half : (pick ov S i).card = S.card/2
    · have ok : s₂ .ok = true := by rw [v₂]; simpa using half
      obtain ⟨s₃,u₃,r₃,b₃,v₃,k₃⟩ := mid_loop ov oq c n h pos width hc hsub half hS lev
        (acc_safe ov oq n h pos width hS lev i) s₂
        (ht.keep' (P := PassW j) (by simp [PassW]) (by simp [PassW]) f₂)
        (ha.keep (P := PassW j) (by simp [PassW]) (by simp [PassW]) (by simp [PassW]) f₂)
        (fun v => by rw [k₂ _ (by simp) (by simp),k₁ _ (by simp) (by simp),hv]; simp [mem_pick])
        (fun l => by rw [k₂ _ (by simp) (by simp),k₁ _ (by simp) (by simp),hr])
      refine ⟨s₃,u₃+1,.yes ok r₃,by rw [ite_eq_left half]; omega,fun l => ?_,k₃⟩
      rw [v₃,acc,ite_eq_left half]
    · have ok : s₂ .ok = false := by rw [v₂]; simpa using half
      refine ⟨s₂,0+1,.no ok (.nop s₂),by omega,fun l => ?_,fun _ _ => rfl⟩
      rw [k₂ _ (by simp) (by simp),k₁ _ (by simp) (by simp),hr,acc,ite_eq_right half]
  obtain ⟨s₃,u₃,r₃,b₃,v₃,k₃⟩ := main
  have f₃ (z : WordCell V Q b) (hz : ¬ PassW j z) : s₃ z = s z := by
    rw [k₃ z fun h' => hz (passW_of_mid h'),f₂ z hz]
  -- the next subset
  have cnt : Counter (fun v => WordCell.mask (j+1) v) (fun v => .sub (j+1) v)
      (.carry : WordCell V Q b) .t .u :=
    ⟨fun _ _ e => by simpa using e,by simp,by simp,by simp,by simp,by simp,by simp,by simp,
      by simp,by simp,by simp⟩
  obtain ⟨s₄,r₄,v₄,c₄,k₄⟩ := tick_run cnt ov.nodup s₃
  have m₃ : (fun v => s₃ (.mask (j+1) v)) = fun v => decide (v ∈ S) := funext fun v => by
    rw [f₃ _ (by simp [PassW]),ha.mask]
  have b₃' : (fun v => s₃ (.sub (j+1) v)) = visitSet (fun v => decide (v ∈ S)) ov.items i :=
    funext fun v => by rw [k₃ _ (by simp [MidW]),k₂ _ (by simp) (by simp),
      k₁ _ (by simp) (by simp),hv]
  have key : tick (fun v => s₃ (.mask (j+1) v)) ov.items true (fun v => s₃ (.sub (j+1) v)) =
      tick (fun v => decide (v ∈ S)) ov.items true (visitSet (fun v => decide (v ∈ S)) ov.items i) := by
    rw [m₃,b₃']
  rw [key,visit_carry _ ov.nodup (by rwa [places_mask]),places_mask] at c₄
  let s₅ := Function.update s₄ (.more (j+1)) (!s₄ .carry)
  have run : Runs (subsetStep ov oq c n j child) s s₅
      (u₁ + ((2*n+1) + (u₃ + ((4*ov.items.length+1) + 1)))) :=
    r₁.seq (r₂.seq (r₃.seq (r₄.seq (Runs.gate _ _ _ _ s₄))))
  refine ⟨s₅,_,run,?_,fun v => ?_,?_,fun l => ?_,fun z hz => ?_⟩
  · unfold passFee
    omega
  · simp only [s₅]
    rw [Function.update_of_ne (by simp),v₄,key]
    rfl
  · simp only [s₅]
    rw [Function.update_self,c₄]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.not_eq_true',decide_eq_false_iff_not,decide_eq_true_eq]
    omega
  · simp only [s₅]
    rw [Function.update_of_ne (by simp),k₄ _ (by simp) (by simp) (by simp) (by simp),v₃]
  simp only [s₅]
  rw [Function.update_of_ne (by rintro rfl; simp [PassW] at hz),
    k₄ z (by rintro rfl; simp [PassW] at hz) (by rintro rfl; simp [PassW] at hz)
      (by rintro rfl; simp [PassW] at hz) (by rintro v rfl; simp [PassW] at hz),f₃ z hz]

/-- The steps of the setup of depth `j+1`. -/
def nodeFee (Nv b n : ℕ) := (b+2) + (2*n + Nv*(2*(2*n))) + Nv + 1

/-- Depth `j+1` runs through all subsets of the mask and keeps the best balanced split. -/
theorem node_word (h : StepBound w M) (pos : 0 ≤ M) (width : (n:ℤ)*M < 2^b) {j : ℕ}
    {T : ℕ → ℕ} {child : Cmd (WordCell V Q b)} (hc : Evaluates n w j T child) :
    Evaluates n w (j+1) (fun q => nodeFee ov.items.length b n +
      2^q*(passFee ov.items.length n + 1) +
      q.choose (q/2) * midFee ov.items.length oq.items.length b T q + 1)
      (nodeCmd ov oq c n j child) := by
  intro S x y s ht ha hS lev
  obtain ⟨s₁,r₁,v₁,k₁⟩ := clearScalar_run (out := fun l => WordCell.res (j+1) l)
    (fun l l' e => by simpa using e) s
  obtain ⟨s₂,u₂,r₂,b₂,v₂,k₂⟩ := count_run (row := fun k => WordCell.size (j+1) k) (t := .t)
    (bit := fun v => .mask (j+1) v) (fun _ _ e => by simpa using e) (2*n) ov.items
    (fun _ _ => ⟨fun _ _ e => by simpa using e,by simp,by simp,by simp⟩) s₁
  have pm : places (fun v => s₁ (.mask (j+1) v)) ov.items = S.card := by
    rw [← places_mask ov S]
    exact places_congr _ fun v _ => by rw [k₁ _ (by simp),ha.mask]
  obtain ⟨s₃,r₃,v₃,k₃⟩ := put_row ov.nodup false (fun v => WordCell.sub (j+1) v)
    (fun _ _ e => by simpa using e) s₂
  let s₄ := Function.update s₃ (.more (j+1)) true
  have f₄ (z : WordCell V Q b) (hz : ¬ Low (j+1) z) : s₄ z = s z := by
    simp only [s₄]
    rw [Function.update_of_ne (by rintro rfl; simp [Low] at hz),
      k₃ z (by rintro v rfl; simp [Low] at hz),
      k₂ z (fun k _ => by rintro rfl; simp [Low] at hz) (by rintro rfl; simp [Low] at hz),
      k₁ z (by rintro l rfl; simp [Low] at hz)]
  have t₄ : Tabled w s₄ := ht.keep' (P := Low (j+1)) (by simp [Low]) (by simp [Low]) f₄
  have a₄ : Args s₄ (j+1) S x y :=
    ha.keep (P := Low (j+1)) (by simp [Low]) (by simp [Low]) (by simp [Low]) f₄
  have z₄ : ∀ k < 2*n, s₄ (.size (j+1) k) = decide (k < S.card) := fun k hk => by
    simp only [s₄]
    rw [Function.update_of_ne (by simp),k₃ _ (by simp),v₂ k hk,pm]
  let P : ℕ → Store (WordCell V Q b) → Prop := fun i s' =>
    (∀ z, ¬ PassW j z → s' z = s₄ z) ∧
    (∀ v, s' (.sub (j+1) v) = visitSet (fun v => decide (v ∈ S)) ov.items i v) ∧
    s' (.more (j+1)) = decide (i < 2^S.card) ∧
    ∀ l, s' (.res (j+1) l) = packed b (acc ov oq w j S x y i) l
  have P₀ : P 0 s₄ := by
    refine ⟨fun _ _ => rfl,fun v => ?_,?_,fun l => ?_⟩
    · simp only [s₄]
      rw [Function.update_of_ne (by simp),v₃ v (ov.full v)]
      rfl
    · simp only [s₄]
      rw [Function.update_self]
      simp
    · simp only [s₄]
      rw [Function.update_of_ne (by simp),k₃ _ (by simp),k₂ _ (by simp) (by simp),v₁]
      rfl
  have pass : ∀ i < 2^S.card, ∀ s', P i s' → ∃ s'' t,
      Runs (subsetStep ov oq c n j child) s' s'' t ∧ P (i+1) s'' ∧
        t ≤ passFee ov.items.length n + (if (pick ov S i).card = S.card/2 then
          midFee ov.items.length oq.items.length b T S.card else 0) := by
    rintro i hi s' ⟨f,sv,-,rs⟩
    obtain ⟨s'',u,run,bu,sv',mo,rs',fr⟩ := subset_pass ov oq c n h pos width hc hS lev hi s'
      (t₄.keep' (P := PassW j) (by simp [PassW]) (by simp [PassW]) f)
      (a₄.keep (P := PassW j) (by simp [PassW]) (by simp [PassW]) (by simp [PassW]) f)
      (fun k hk => by rw [f _ (by simp [PassW]),z₄ k hk]) sv rs
    exact ⟨s'',u,run,⟨fun z hz => by rw [fr z hz,f z hz],sv',mo,rs'⟩,bu⟩
  obtain ⟨s₅,u₅,r₅,⟨f₅,-,-,v₅⟩,b₅⟩ := loop_passes (2^S.card) P _
    (fun i hi s' hp => by rw [hp.2.2.1]; simpa using hi) (fun s' hp => by rw [hp.2.2.1]; simp)
    pass (2^n) (Nat.pow_le_pow_right (by norm_num) hS) s₄ P₀
  have run : Runs (nodeCmd ov oq c n j child) s s₅ ((b+2) + (u₂ + (ov.items.length + (1 + u₅)))) :=
    r₁.seq (r₂.seq (r₃.seq ((run_put true _ s₃).seq r₅)))
  refine ⟨s₅,_,run,?_,fun l => by rw [v₅ l,acc_solve],
    fun z hz => by rw [f₅ z fun h' => hz (low_of_pass h'),f₄ z hz]⟩
  -- the balanced subsets are at most the central binomial coefficient
  have cnt : ((range (2^S.card)).filter fun i => (pick ov S i).card = S.card/2).card ≤
      S.card.choose (S.card/2) := by
    rw [← card_powersetCard (S.card/2) S]
    apply card_le_card_of_injOn (fun i => pick ov S i)
    · intro i hi
      rw [mem_coe,mem_filter] at hi
      rw [mem_coe,mem_powersetCard]
      exact ⟨pick_sub ov S i,hi.2⟩
    · intro i hi i' hi' e
      rw [mem_coe,mem_filter,mem_range] at hi hi'
      have e : pick ov S i = pick ov S i' := e
      apply visit_inj (fun v => decide (v ∈ S)) ov.nodup (by rw [places_mask]; exact hi.1)
        (by rw [places_mask]; exact hi'.1)
      intro v _
      have h₁ := mem_pick ov (S := S) (i := i) (v := v)
      have h₂ := mem_pick ov (S := S) (i := i') (v := v)
      rw [e] at h₁
      exact Bool.eq_iff_iff.mpr (h₁.symm.trans h₂)
  have sum : ∑ i ∈ range (2^S.card), (passFee ov.items.length n +
      (if (pick ov S i).card = S.card/2 then
        midFee ov.items.length oq.items.length b T S.card else 0) + 1) ≤
      2^S.card*(passFee ov.items.length n + 1) +
        S.card.choose (S.card/2) * midFee ov.items.length oq.items.length b T S.card := by
    have e : ∀ i ∈ range (2^S.card), passFee ov.items.length n +
        (if (pick ov S i).card = S.card/2 then
          midFee ov.items.length oq.items.length b T S.card else 0) + 1 =
        (passFee ov.items.length n + 1) + (if (pick ov S i).card = S.card/2 then
          midFee ov.items.length oq.items.length b T S.card else 0) := fun _ _ => by omega
    rw [sum_congr rfl e,sum_add_distrib,sum_const,card_range,smul_eq_mul,← sum_filter,sum_const,
      smul_eq_mul]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ cnt) _
  show _ ≤ nodeFee ov.items.length b n + 2^S.card*(passFee ov.items.length n + 1) +
    S.card.choose (S.card/2) * midFee ov.items.length oq.items.length b T S.card + 1
  unfold nodeFee
  omega

/-- The cell time of the evaluator of depth `j` on a mask of `q` letters. -/
def cellTime (Nv Nq b n : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => leafFee Nv Nq b
  | j+1, q => nodeFee Nv b n + 2^q*(passFee Nv n + 1) +
      q.choose (q/2) * midFee Nv Nq b (cellTime Nv Nq b n j) q + 1

/-- The evaluator of every depth computes the midpoint recursion on cells. -/
theorem eval_sim (h : StepBound w M) (pos : 0 ≤ M) (width : (n:ℤ)*M < 2^b) :
    ∀ j, Evaluates n w j (cellTime ov.items.length oq.items.length b n j) (evalCmd ov oq c n j)
  | 0 => fun _ _ _ s ht ha hS _ => leaf_run ov oq c n h pos width hS s ht ha
  | j+1 => node_word ov oq c n h pos width (eval_sim h pos width j)

end Sim

/-! ### Time against the call count -/

/-- The slack carried per call in the comparison with the call count. -/
def callSlack (Nv Nq b n : ℕ) := (n+1)*(passFee Nv n + 1) + stepFee Nv Nq b + 5

/-- Cell steps per call of the midpoint recursion. -/
def callFee (Nv Nq b n : ℕ) := leafFee Nv Nq b + nodeFee Nv b n + 1 + callSlack Nv Nq b n

/-- The cell time is linear in the number of calls of the midpoint recursion, with a
polynomial factor. -/
theorem cell_time {Nv Nq b n : ℕ} (hq : 1 ≤ Nq) (j : ℕ) : ∀ q ≤ n,
    cellTime Nv Nq b n j q + callSlack Nv Nq b n ≤ callFee Nv Nq b n * Word.calls Nq j q := by
  induction j with
  | zero =>
    intro q _
    simp only [cellTime,Word.calls,callFee]
    omega
  | succ j ih =>
    intro q hq'
    have i₁ := ih (q/2) (by omega)
    have i₂ := ih (q - q/2) (by omega)
    have cen : 2^q ≤ (n+1) * q.choose (q/2) :=
      (pow_le_central q).trans (Nat.mul_le_mul_right _ (by omega))
    rw [cellTime,Word.calls]
    unfold midFee
    unfold callFee callSlack at *
    generalize q.choose (q/2) = C at cen ⊢
    generalize cellTime Nv Nq b n j (q/2) = T₁ at i₁ ⊢
    generalize cellTime Nv Nq b n j (q - q/2) = T₂ at i₂ ⊢
    generalize Word.calls Nq j (q/2) = c₁ at i₁ ⊢
    generalize Word.calls Nq j (q - q/2) = c₂ at i₂ ⊢
    generalize 2^q = W at cen ⊢
    generalize passFee Nv n = P at *
    generalize stepFee Nv Nq b = s at *
    generalize leafFee Nv Nq b = L at *
    generalize nodeFee Nv b n = F at *
    have p₁ := Nat.mul_le_mul_left (C*Nq) i₁
    have p₂ := Nat.mul_le_mul_left (C*Nq) i₂
    have p₃ := Nat.mul_le_mul_right (P+1) cen
    have p₅ : C ≤ C*Nq := Nat.le_mul_of_pos_right C hq
    have p₄ : (n+1)*C*(P+1) ≤ (n+1)*(C*Nq)*(P+1) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ p₅)
    have p₆ := Nat.zero_le (L + (n+1)*(P+1)*(C*Nq) + s*(C*Nq) + 5*(C*Nq))
    linarith

/-- With the bound on the call count: at most `callFee · 4^q · (1+4|Q|)^j` cell steps. -/
theorem cell_time_pow {Nv Nq b n : ℕ} (hq : 1 ≤ Nq) (j q : ℕ) (h : q ≤ n) :
    cellTime Nv Nq b n j q ≤ callFee Nv Nq b n * (4^q * (1+4*Nq)^j) :=
  (Nat.le_add_right _ _).trans
    ((cell_time hq j q h).trans (Nat.mul_le_mul_left _ (Word.calls_bound Nq j q)))

end ATSPCore.Cells
