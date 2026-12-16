import HasseMinorSweep
import HasseMinorChecks
import HasseExecutableGrid

/-! The minor sweep on stacks decides the executable minor test. Number the
rows of a rational matrix by `Fin M` and its columns by `Fin c`, and let an
integer table hold its entries. When every entry is at most `E` in absolute
value and `(c+1)! E^(c+1) < 2^W`, every tested minor fits in a word one bit
wider than `W`. Then the failure count `minorsBad` of the sweep is zero exactly
when `Exec.test` accepts the matrix. Each digit word of the sweep names a set
of columns and a set of rows, and every pair of such sets is named by a word. -/
namespace HasseCounting.Stack.Minor
open Odometer

/-! ### Single minors -/

theorem value_eq_zero_iff (x : List Bool) : value x = 0 ↔ true ∉ x := by
  induction x with
  | nil => simp [value]
  | cons b x ih => cases b <;> simp [value,bit,ih]

/-- In the symmetric range of `W` bits, the word of `x` one bit wider has a set bit
exactly when `x` is nonzero. -/
theorem bad_eq_zero_iff {W : ℕ} {x : ℤ} (lo : -2^W ≤ x) (hi : x < 2^W) :
    bad W x = 0 ↔ x ≠ 0 := by
  have h2 := value_enc (W+1) x
  have hc : (enc (W+1) x).count true = 0 ↔ value (enc (W+1) x) = 0 := by
    rw [List.count_eq_zero,value_eq_zero_iff]
  unfold bad
  split_ifs with h
  · have hv : value (enc (W+1) x) = 0 := hc.mp h
    rw [hv,Nat.cast_zero] at h2
    have hd : (2:ℤ)^(W+1) ∣ x := Int.dvd_of_emod_eq_zero h2.symm
    have hx : x = 0 := Int.eq_zero_of_abs_lt_dvd hd (by
      rw [abs_lt,pow_succ]
      have hp : (0:ℤ) < 2^W := by positivity
      generalize (2:ℤ)^W = y at *
      constructor <;> omega)
    simp [hx]
  · refine ⟨fun _ hx => h ?_,fun _ => rfl⟩
    subst hx
    rw [hc]
    have := value_enc (W+1) 0
    rw [Int.zero_emod] at this
    exact_mod_cast this

/-- Integer matrices of size at most `c+1` with entries at most `E` in absolute value
have determinants in the symmetric range of `W` bits. -/
theorem det_range {n c W E : ℕ} (hn : n ≤ c+1) (hE : 1 ≤ E)
    (hW : (c+1).factorial * E^(c+1) < 2^W) {A : Matrix (Fin n) (Fin n) ℤ}
    (hA : ∀ i j, |A i j| ≤ E) : -2^W ≤ A.det ∧ A.det < 2^W := by
  have h1 := Matrix.det_le (abv := AbsoluteValue.abs) (x := (E:ℤ)) hA
  simp only [Fintype.card_fin,nsmul_eq_mul,AbsoluteValue.abs_apply] at h1
  have h2 : (n.factorial : ℤ) * (E:ℤ)^n ≤ ((c+1).factorial : ℤ) * (E:ℤ)^(c+1) := by
    have a : n.factorial ≤ (c+1).factorial := Nat.factorial_le hn
    have b : E^n ≤ E^(c+1) := Nat.pow_le_pow_right hE hn
    exact_mod_cast Nat.mul_le_mul a b
  have h3 : (((c+1).factorial * E^(c+1) : ℕ) : ℤ) < 2^W := by exact_mod_cast hW
  push_cast at h3
  have h4 := abs_le.mp (h1.trans h2)
  constructor <;> linarith [h4.1,h4.2]

theorem getD_lt {l : List ℕ} {N i : ℕ} (h : ∀ a ∈ l, a < N) (hi : i < l.length) :
    l.getD i 0 < N := by
  rw [List.getD_eq_getElem _ _ hi]
  exact h _ (List.getElem_mem _)

theorem mem_picks {w : List ℕ} {o n i : ℕ} : i ∈ picks w o n ↔ i < n ∧ w.getD (o+i) 0 ≠ 0 := by
  simp only [picks,List.mem_filter,List.mem_range,decide_eq_true_eq]

theorem mem_skips {w : List ℕ} {o n i : ℕ} : i ∈ skips w o n ↔ i < n ∧ w.getD (o+i) 0 = 0 := by
  simp only [skips,List.mem_filter,List.mem_range,decide_eq_true_eq]

theorem nodup_picks (w : List ℕ) (o n : ℕ) : (picks w o n).Nodup :=
  List.Nodup.filter _ List.nodup_range

/-- With the entry bound, a round fails exactly when it tests a singular minor. -/
theorem roundBad_eq_zero_iff {W E c M : ℕ} {P : ℕ → ℕ → ℤ}
    (hP : ∀ q < M, ∀ p < c, |P q p| ≤ E) (hE : 1 ≤ E)
    (hW : (c+1).factorial * E^(c+1) < 2^W) (w : List ℕ) :
    roundBad W P c M w = 0 ↔ ((picks w 0 c).length = (picks w c M).length →
      (Matrix.of fun i j : Fin (picks w 0 c).length =>
        sub P (picks w c M) (picks w 0 c) i j).det ≠ 0 ∧
      ∀ k ∈ skips w c M, (Matrix.of fun i j : Fin ((picks w 0 c).length+1) =>
        augSub P (picks w c M) (picks w 0 c) k i j).det ≠ 0) := by
  have hp : ∀ p ∈ picks w 0 c, p < c := fun _ h => lt_of_mem_picks h
  have hq : ∀ q ∈ picks w c M, q < M := fun _ h => lt_of_mem_picks h
  have hc := length_picks_le w 0 c
  unfold roundBad
  split_ifs with hn
  · simp only [hn,forall_const,Nat.add_eq_zero_iff,List.sum_eq_zero_iff,List.mem_map,
      forall_exists_index,and_imp,forall_apply_eq_imp_iff₂]
    refine and_congr ?_ (forall₂_congr fun k hk => ?_)
    · unfold rawBad
      split_ifs with h0
      · have : IsEmpty (Fin (picks w 0 c).length) := by rw [h0,List.length_nil]; infer_instance
        simp [Matrix.det_isEmpty]
      · have hb : ∀ i j : Fin (picks w 0 c).length,
            |(Matrix.of fun i j : Fin (picks w 0 c).length =>
              sub P (picks w c M) (picks w 0 c) i j) i j| ≤ E := fun i j =>
          hP _ (getD_lt hq (by rw [← hn]; exact i.isLt)) _ (getD_lt hp j.isLt)
        exact bad_eq_zero_iff (det_range (by omega) hE hW hb).1 (det_range (by omega) hE hW hb).2
    · have hk' : k < M := lt_of_mem_skips hk
      have hb : ∀ i j : Fin ((picks w 0 c).length+1),
          |(Matrix.of fun i j : Fin ((picks w 0 c).length+1) =>
            augSub P (picks w c M) (picks w 0 c) k i j) i j| ≤ E := by
        intro i j
        simp only [Matrix.of_apply,augSub]
        split_ifs with hj
        · simp only [abs_one]
          exact_mod_cast hE
        · have hj' : (j : ℕ) < (picks w 0 c).length := by omega
          refine hP _ (getD_lt (l := picks w c M ++ [k]) ?_ ?_) _ (getD_lt hp hj')
          · intro a ha
            rcases List.mem_append.mp ha with ha | ha
            · exact hq a ha
            · rw [List.mem_singleton.mp ha]
              exact hk'
          · rw [List.length_append,List.length_singleton,← hn]
            exact i.isLt
      unfold augBad
      exact bad_eq_zero_iff (det_range (by omega) hE hW hb).1 (det_range (by omega) hE hW hb).2
  · simp [hn]

theorem minorsBad_eq_zero_iff {W c M : ℕ} {P : ℕ → ℕ → ℤ} :
    minorsBad W P c M = 0 ↔
      ∀ w : List ℕ, w.length = c+M → (∀ d ∈ w, d < 2) → roundBad W P c M w = 0 := by
  unfold minorsBad
  rw [Finset.sum_eq_zero_iff]
  constructor
  · intro h w hl hd
    obtain ⟨j,hj,e⟩ := (visits (pow_pos (by norm_num) _) w).mp ⟨hl,hd⟩
    rw [← e]
    exact h j (Finset.mem_range.mpr hj)
  · intro h j _
    exact h _ (length_unrank _ _ _) (unrank_lt (by norm_num) _ _)

/-! ### Sets named by lists of numbers -/

section Select
variable {α : Type} [Fintype α] {N : ℕ}

/-- The elements whose numbers lie in `l`. -/
def chosen (num : α ≃ Fin N) (l : List ℕ) : Finset α :=
  Finset.univ.filter fun x => (num x : ℕ) ∈ l

/-- A duplicate-free list of numbers below `N` lists the chosen elements. -/
noncomputable def listEquiv (num : α ≃ Fin N) {l : List ℕ} (hl : l.Nodup)
    (hlt : ∀ a ∈ l, a < N) : Fin l.length ≃ ↥(chosen num l) :=
  Equiv.ofBijective (fun i => ⟨num.symm ⟨l[i],hlt _ (List.getElem_mem _)⟩,by simp [chosen]⟩)
    ⟨fun i j h => by
      have := congrArg (fun x : ↥(chosen num l) => (num x.val : ℕ)) h
      simp only [Equiv.apply_symm_apply] at this
      exact Fin.ext ((hl.getElem_inj_iff).mp this),
     fun ⟨x,hx⟩ => by
      simp only [chosen,Finset.mem_filter,Finset.mem_univ,true_and] at hx
      obtain ⟨i,hi,e⟩ := List.getElem_of_mem hx
      refine ⟨⟨i,hi⟩,Subtype.ext ?_⟩
      rw [Equiv.symm_apply_eq]
      exact Fin.ext e⟩

theorem listEquiv_num (num : α ≃ Fin N) {l : List ℕ} (hl : l.Nodup) (hlt : ∀ a ∈ l, a < N)
    (i : Fin l.length) : (num (listEquiv num hl hlt i).val : ℕ) = l[i] := by
  simp [listEquiv]

theorem card_chosen (num : α ≃ Fin N) {l : List ℕ} (hl : l.Nodup) (hlt : ∀ a ∈ l, a < N) :
    (chosen num l).card = l.length := by
  rw [← Fintype.card_coe,← Fintype.card_congr (listEquiv num hl hlt),Fintype.card_fin]

end Select

/-! ### The word of a pair of sets -/

section Words
variable {K J : Type} [DecidableEq K] [DecidableEq J] {M c : ℕ} (nk : K ≃ Fin M) (nj : J ≃ Fin c)

/-- The word that names a set of columns and a set of rows. -/
def wordOf (T : Finset J) (I : Finset K) : List ℕ :=
  List.ofFn (fun p : Fin c => if nj.symm p ∈ T then 1 else 0) ++
    List.ofFn (fun q : Fin M => if nk.symm q ∈ I then 1 else 0)

theorem length_wordOf (T : Finset J) (I : Finset K) : (wordOf nk nj T I).length = c+M := by
  simp [wordOf]

theorem wordOf_lt (T : Finset J) (I : Finset K) : ∀ d ∈ wordOf nk nj T I, d < 2 := by
  intro d hd
  simp only [wordOf,List.mem_append,List.mem_ofFn] at hd
  rcases hd with ⟨p,rfl⟩ | ⟨q,rfl⟩ <;> split_ifs <;> norm_num

theorem wordOf_col (T : Finset J) (I : Finset K) (p : Fin c) :
    (wordOf nk nj T I).getD (0+p) 0 = if nj.symm p ∈ T then 1 else 0 := by
  rw [Nat.zero_add,wordOf,List.getD_append _ _ _ _ (by simp),
    List.getD_eq_getElem _ _ (by simp),List.getElem_ofFn]

theorem wordOf_row (T : Finset J) (I : Finset K) (q : Fin M) :
    (wordOf nk nj T I).getD (c+q) 0 = if nk.symm q ∈ I then 1 else 0 := by
  rw [wordOf,List.getD_append_right _ _ _ _ (by simp),List.length_ofFn,Nat.add_sub_cancel_left,
    List.getD_eq_getElem _ _ (by simp),List.getElem_ofFn]

theorem mem_skips_wordOf (T : Finset J) (I : Finset K) (k : K) :
    (nk k : ℕ) ∈ skips (wordOf nk nj T I) c M ↔ k ∉ I := by
  simp only [mem_skips,wordOf_row,Equiv.symm_apply_apply,Fin.is_lt,true_and]
  split_ifs with h <;> simp [h]

end Words

/-! ### Minors of a numbered matrix -/

section Numbered
open CoMoMGenericMinors
variable {K J : Type} [Fintype K] [DecidableEq K] [Fintype J] [DecidableEq J] {M c : ℕ}
  (nk : K ≃ Fin M) (nj : J ≃ Fin c) (P : ℕ → ℕ → ℤ) (X : K → J → ℚ)

theorem checkRaw_iff_det (hX : ∀ k j, X k j = P (nk k) (nj j)) {ps qs : List ℕ}
    (hps : ps.Nodup) (hqs : qs.Nodup) (hp : ∀ p ∈ ps, p < c) (hq : ∀ q ∈ qs, q < M)
    {T : Finset J} (hT : chosen nj ps = T) (I : MinorI K T.card) (hI : chosen nk qs = I.val) :
    Exec.checkRaw X T I = true ↔ (Matrix.of fun i j : Fin ps.length => sub P qs ps i j).det ≠ 0 := by
  subst hT
  obtain ⟨Iv,hIv⟩ := I
  dsimp only at hI
  subst hI
  have hl : qs.length = ps.length := by
    rw [← card_chosen nk hqs hq,← card_chosen nj hps hp]
    exact (Finset.mem_powersetCard.mp hIv).2
  let e : Fin ps.length ≃ ↥(chosen nk qs) := (finCongr hl.symm).trans (listEquiv nk hqs hq)
  let f : Fin ps.length ≃ ↥(chosen nj ps) := listEquiv nj hps hp
  rw [Exec.checkRaw,decide_eq_true_eq,Exec.absolute_eq _ _ e f,ne_eq,abs_eq_zero]
  have hm : (Exec.raw X (chosen nj ps) ⟨chosen nk qs,hIv⟩).submatrix e f =
      (Matrix.of fun i j : Fin ps.length => sub P qs ps i j).map (fun x => (x : ℚ)) := by
    ext i j
    have h1 : (nk (e i).val : ℕ) = qs.getD i 0 := by
      rw [List.getD_eq_getElem _ _ (by rw [hl]; exact i.isLt)]
      exact listEquiv_num nk hqs hq _
    have h2 : (nj (f j).val : ℕ) = ps.getD j 0 := by
      rw [List.getD_eq_getElem _ _ j.isLt]
      exact listEquiv_num nj hps hp _
    simp only [Matrix.submatrix_apply,Exec.raw,Matrix.map_apply,Matrix.of_apply,hX,sub,h1,h2]
  rw [hm,← Int.cast_det,Int.cast_eq_zero]

theorem checkAug_iff_det (hX : ∀ k j, X k j = P (nk k) (nj j)) {ps qs : List ℕ}
    (hps : ps.Nodup) (hqs : qs.Nodup) (hp : ∀ p ∈ ps, p < c) (hq : ∀ q ∈ qs, q < M)
    {T : Finset J} (hT : chosen nj ps = T) (I : MinorI K T.card) (hI : chosen nk qs = I.val)
    (k : K) :
    Exec.checkAug X T I k = true ↔
      (Matrix.of fun i j : Fin (ps.length+1) => augSub P qs ps (nk k) i j).det ≠ 0 := by
  subst hT
  obtain ⟨Iv,hIv⟩ := I
  dsimp only at hI
  subst hI
  have hl : qs.length = ps.length := by
    rw [← card_chosen nk hqs hq,← card_chosen nj hps hp]
    exact (Finset.mem_powersetCard.mp hIv).2
  let e : Fin ps.length ≃ ↥(chosen nk qs) := (finCongr hl.symm).trans (listEquiv nk hqs hq)
  let f : Fin ps.length ≃ ↥(chosen nj ps) := listEquiv nj hps hp
  let a := finSuccEquivLast.trans (Equiv.optionCongr e)
  let b := finSuccEquivLast.trans (Equiv.optionCongr f)
  rw [Exec.checkAug,decide_eq_true_eq,Exec.absolute_eq _ _ a b,ne_eq,abs_eq_zero]
  have h1 : ∀ i : Fin ps.length, (nk (e i).val : ℕ) = (qs ++ [(nk k : ℕ)]).getD i 0 := by
    intro i
    have hi : (i : ℕ) < qs.length := by rw [hl]; exact i.isLt
    rw [List.getD_append _ _ _ _ hi,List.getD_eq_getElem _ _ hi]
    exact listEquiv_num nk hqs hq _
  have h2 : ∀ j : Fin ps.length, (nj (f j).val : ℕ) = ps.getD j 0 := by
    intro j
    rw [List.getD_eq_getElem _ _ j.isLt]
    exact listEquiv_num nj hps hp _
  have h3 : (qs ++ [(nk k : ℕ)]).getD ps.length 0 = nk k := by
    rw [List.getD_append_right _ _ _ _ (by omega),hl,Nat.sub_self]
    rfl
  have hm : (Exec.aug X (chosen nj ps) ⟨chosen nk qs,hIv⟩ k).submatrix a b =
      (Matrix.of fun i j : Fin (ps.length+1) => augSub P qs ps (nk k) i j).map
        (fun x => (x : ℚ)) := by
    ext i j
    refine Fin.lastCases ?_ (fun j => ?_) j
    · simp only [Matrix.submatrix_apply,b,Equiv.trans_apply,finSuccEquivLast_last]
      simp [Equiv.optionCongr,Exec.aug,augSub]
    · have hj : (j : ℕ) ≠ ps.length := j.isLt.ne
      refine Fin.lastCases ?_ (fun i => ?_) i
      · simp only [Matrix.submatrix_apply,a,b,Equiv.trans_apply,finSuccEquivLast_last,
          finSuccEquivLast_castSucc,Equiv.optionCongr_apply,Option.map_none,Option.map_some,
          Exec.aug,Matrix.map_apply,Matrix.of_apply,augSub,Fin.val_last,Fin.val_castSucc,hj,
          ↓reduceIte,h3,hX,h2]
      · simp only [Matrix.submatrix_apply,a,b,Equiv.trans_apply,finSuccEquivLast_castSucc,
          Equiv.optionCongr_apply,Option.map_some,Exec.aug,Matrix.map_apply,Matrix.of_apply,
          augSub,Fin.val_castSucc,hj,↓reduceIte,hX,h1,h2]
  rw [hm,← Int.cast_det,Int.cast_eq_zero]

omit [Fintype K] in
theorem chosen_cols (T : Finset J) (I : Finset K) :
    chosen nj (picks (wordOf nk nj T I) 0 c) = T := by
  ext j
  simp only [chosen,Finset.mem_filter,Finset.mem_univ,true_and,mem_picks,wordOf_col,
    Equiv.symm_apply_apply,Fin.is_lt,true_and]
  split_ifs with h <;> simp [h]

omit [Fintype J] in
theorem chosen_rows (T : Finset J) (I : Finset K) :
    chosen nk (picks (wordOf nk nj T I) c M) = I := by
  ext k
  simp only [chosen,Finset.mem_filter,Finset.mem_univ,true_and,mem_picks,wordOf_row,
    Equiv.symm_apply_apply,Fin.is_lt,true_and]
  split_ifs with h <;> simp [h]

/-- The minor sweep decides the executable minor test of every matrix its table numbers,
when the entries are small enough for every tested minor to fit the word. -/
theorem test_iff_minorsBad {W E : ℕ} (hX : ∀ k j, X k j = P (nk k) (nj j))
    (hP : ∀ q < M, ∀ p < c, |P q p| ≤ E) (hE : 1 ≤ E)
    (hW : (c+1).factorial * E^(c+1) < 2^W) :
    Exec.test X = true ↔ minorsBad W P c M = 0 := by
  rw [minorsBad_eq_zero_iff,Exec.test,decide_eq_true_eq]
  have lp : ∀ w : List ℕ, ∀ p ∈ picks w 0 c, p < c := fun _ _ h => lt_of_mem_picks h
  have lq : ∀ w : List ℕ, ∀ q ∈ picks w c M, q < M := fun _ _ h => lt_of_mem_picks h
  constructor
  · intro h w _ _
    rw [roundBad_eq_zero_iff hP hE hW]
    intro hn
    have hI : chosen nk (picks w c M) ∈
        (Finset.univ : Finset K).powersetCard (chosen nj (picks w 0 c)).card := by
      rw [Finset.mem_powersetCard,card_chosen nj (nodup_picks w 0 c) (lp w),
        card_chosen nk (nodup_picks w c M) (lq w)]
      exact ⟨Finset.subset_univ _,hn.symm⟩
    obtain ⟨h1,h2⟩ := h (chosen nj (picks w 0 c))
    refine ⟨(checkRaw_iff_det nk nj P X hX (nodup_picks w 0 c) (nodup_picks w c M) (lp w) (lq w)
      rfl ⟨_,hI⟩ rfl).mp (h1 _),fun k' hk' => ?_⟩
    have hk'M : k' < M := lt_of_mem_skips hk'
    have hm : nk.symm ⟨k',hk'M⟩ ∈ Finset.univ \ chosen nk (picks w c M) := by
      simp only [Finset.mem_sdiff,Finset.mem_univ,true_and,chosen,Finset.mem_filter,
        Equiv.apply_symm_apply]
      intro hp
      exact (mem_picks.mp hp).2 (mem_skips.mp hk').2
    have := (checkAug_iff_det nk nj P X hX (nodup_picks w 0 c) (nodup_picks w c M) (lp w)
      (lq w) rfl ⟨_,hI⟩ rfl (nk.symm ⟨k',hk'M⟩)).mp (h2 _ _ hm)
    simpa using this
  · intro h T
    have key : ∀ I : MinorI K T.card,
        (picks (wordOf nk nj T I.val) 0 c).length = (picks (wordOf nk nj T I.val) c M).length := by
      intro I
      rw [← card_chosen nj (nodup_picks _ 0 c) (lp _),
        ← card_chosen nk (nodup_picks _ c M) (lq _),chosen_cols,chosen_rows]
      exact ((Finset.mem_powersetCard.mp I.property).2).symm
    refine ⟨fun I => ?_,fun I k hk => ?_⟩
    · have hw := (roundBad_eq_zero_iff hP hE hW _).mp (h _ (length_wordOf nk nj T I.val)
        (wordOf_lt nk nj T I.val)) (key I)
      exact (checkRaw_iff_det nk nj P X hX (nodup_picks _ 0 c) (nodup_picks _ c M) (lp _) (lq _)
        (chosen_cols nk nj T I.val) I (chosen_rows nk nj T I.val)).mpr hw.1
    · have hw := (roundBad_eq_zero_iff hP hE hW _).mp (h _ (length_wordOf nk nj T I.val)
        (wordOf_lt nk nj T I.val)) (key I)
      have hk' : (nk k : ℕ) ∈ skips (wordOf nk nj T I.val) c M := by
        rw [mem_skips_wordOf]
        exact (Finset.mem_sdiff.mp hk).2
      exact (checkAug_iff_det nk nj P X hX (nodup_picks _ 0 c) (nodup_picks _ c M) (lp _) (lq _)
        (chosen_cols nk nj T I.val) I (chosen_rows nk nj T I.val) k).mpr (hw.2 _ hk')

end Numbered

/-! ### The recursion over alphabet sizes -/

/-- The word with a zero column digit inserted after the first `c` digits. -/
theorem getD_widen {w : List ℕ} {c : ℕ} (hc : c ≤ w.length) (i : ℕ) :
    (w.take c ++ 0 :: w.drop c).getD i 0 =
      if i < c then w.getD i 0 else if i = c then 0 else w.getD (i-1) 0 := by
  simp only [List.getD_eq_getElem?_getD]
  split_ifs with h1 h2
  · rw [List.getElem?_append_left (by simp; omega),List.getElem?_take_of_lt h1]
  · subst h2
    rw [List.getElem?_append_right (by simp),List.length_take,Nat.min_eq_left hc,Nat.sub_self]
    rfl
  · obtain ⟨j,rfl⟩ : ∃ j, i = c+1+j := ⟨i-c-1,by omega⟩
    rw [List.getElem?_append_right (by simp; omega),List.length_take,Nat.min_eq_left hc,
      show c+1+j-c = j+1 by omega,List.getElem?_cons_succ,List.getElem?_drop,
      show c+1+j-1 = c+j by omega]

/-- Failures over `c+1` columns include those over the first `c` columns: a word over
`c` columns, widened by a zero digit, has the same selections. -/
theorem minorsBad_widen {W c M : ℕ} {P : ℕ → ℕ → ℤ} (h : minorsBad W P (c+1) M = 0) :
    minorsBad W P c M = 0 := by
  rw [minorsBad_eq_zero_iff] at h ⊢
  intro w hl hd
  have hc : c ≤ w.length := by omega
  have e := h (w.take c ++ 0 :: w.drop c) (by simp [hl]; omega) (by
    intro d hd'
    simp only [List.mem_append,List.mem_cons] at hd'
    rcases hd' with hd' | rfl | hd'
    · exact hd d (List.mem_of_mem_take hd')
    · norm_num
    · exact hd d (List.mem_of_mem_drop hd'))
  have e1 : picks (w.take c ++ 0 :: w.drop c) 0 (c+1) = picks w 0 c := by
    rw [picks_succ,getD_widen hc]
    simp only [Nat.zero_add,lt_irrefl,↓reduceIte,ne_eq,not_true_eq_false,List.append_nil]
    refine List.filter_congr fun i hi => ?_
    have hi' := List.mem_range.mp hi
    simp only [Nat.zero_add,getD_widen hc,hi',↓reduceIte]
  have e2 : picks (w.take c ++ 0 :: w.drop c) (c+1) M = picks w c M := by
    refine List.filter_congr fun i _ => ?_
    have h1 : ¬ c+1+i < c := by omega
    have h2 : c+1+i ≠ c := by omega
    simp only [getD_widen hc,h1,h2,↓reduceIte,show c+1+i-1 = c+i by omega]
  have e3 : skips (w.take c ++ 0 :: w.drop c) (c+1) M = skips w c M := by
    refine List.filter_congr fun i _ => ?_
    have h1 : ¬ c+1+i < c := by omega
    have h2 : c+1+i ≠ c := by omega
    simp only [getD_widen hc,h1,h2,↓reduceIte,show c+1+i-1 = c+i by omega]
  have : roundBad W P (c+1) M (w.take c ++ 0 :: w.drop c) = roundBad W P c M w := by
    unfold roundBad
    rw [e1,e2,e3]
  rw [← this]
  exact e

theorem number_inl (r : ℕ) (a : CoMoMRecursiveEvaluator.Alphabet r) :
    (Exec.number (r+1) (Sum.inl a) : ℕ) = Exec.number r a := rfl

/-- The grid filter's test at one point, over every alphabet size, is one minor sweep
over the largest restricted alphabet. -/
theorem pass_iff_minorsBad {K : Type} [Fintype K] [DecidableEq K] {M W E : ℕ}
    (nk : K ≃ Fin M) (P : ℕ → ℕ → ℤ) (hE : 1 ≤ E) (r : ℕ)
    (X : K → CoMoMRecursiveEvaluator.Alphabet (r+1) → ℚ)
    (hX : ∀ k a, X k a = P (nk k) (Exec.number (r+1) a))
    (hP : ∀ q < M, ∀ p < r, |P q p| ≤ E) (hW : (r+1).factorial * E^(r+1) < 2^W) :
    Exec.pass (r+1) X = true ↔ minorsBad W P r M = 0 := by
  induction r with
  | zero =>
    rw [Exec.pass,Exec.pass,Bool.and_true]
    exact test_iff_minorsBad nk (Exec.number 0) P _
      (fun k a => (hX k (Sum.inl a)).trans (by rw [number_inl])) hP hE hW
  | succ r ih =>
    rw [Exec.pass,Bool.and_eq_true]
    have h1 := test_iff_minorsBad nk (Exec.number (r+1)) P (CoMoMActualStep.inactiveD X)
      (fun k a => (hX k (Sum.inl a)).trans (by rw [number_inl])) hP hE hW
    have hW' : (r+1).factorial * E^(r+1) < 2^W := lt_of_le_of_lt
      (Nat.mul_le_mul (Nat.factorial_le (by omega)) (Nat.pow_le_pow_right hE (by omega))) hW
    have h2 := ih (CoMoMActualStep.inactiveD X)
      (fun k a => (hX k (Sum.inl a)).trans (by rw [number_inl]))
      (fun q hq p hp => hP q hq p (by omega)) hW'
    rw [h1,h2]
    exact ⟨fun h => h.1,fun h => ⟨h,minorsBad_widen h⟩⟩

end HasseCounting.Stack.Minor
