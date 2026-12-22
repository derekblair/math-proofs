module

public import D6.CNFSemantics_D6
public import D6.Core.Reduction

/-!
# D6.Core.SortedWitness

`SortedWitness` (SB1 on `S` and SB2 on `O`), generic block-permutation
transport (`exists_perm_antitone`, `liftBlockPerm`, `transportWitness`,
`sort_reduced_witness_inv`), and SAT soundness on `cnfGen`
(`baseAssign`, `sorted_witness_sat_cnfGen_base`).
-/

namespace D6

open scoped Classical
open SimpleGraph Finset

@[expose] public section

noncomputable def baseAssign {Δ T : ℕ} (w : ReducedWitness Δ T) (k : ℕ) : Bool :=
  if 1 ≤ k ∧ k ≤ w.n' * w.n' then
    let idx := k - 1
    let u := idx / w.n'
    let v := idx % w.n'
    if h : u < w.n' ∧ v < w.n' then decide (w.G'.Adj ⟨u, h.1⟩ ⟨v, h.2⟩) else false
  else if w.n' * w.n' + 1 ≤ k ∧ k ≤ 2 * w.n' * w.n' then
    let idx := k - w.n' * w.n' - 1
    let u := idx / w.n'
    let v := idx % w.n'
    if h : u < w.n' ∧ v < w.n' then decide (s(⟨u, h.1⟩, ⟨v, h.2⟩) ∈ w.C') else false
  else false

private lemma div_mul_lt_div_mod {n u v : ℕ} (hu : u < n) (hv : v < n) :
    1 ≤ u * n + v + 1 ∧
    u * n + v + 1 ≤ n * n ∧
    (u * n + v) / n = u ∧
    (u * n + v) % n = v := by
  have hn : 0 < n := by omega
  have h1 : u + 1 ≤ n := hu
  have h2 : (u + 1) * n ≤ n * n := Nat.mul_le_mul_right n h1
  rw [Nat.succ_mul] at h2
  refine ⟨by omega, by omega, ?_, ?_⟩
  · rw [Nat.add_comm (u * n) v, Nat.mul_comm u n, Nat.add_mul_div_left v u hn,
        Nat.div_eq_of_lt hv, Nat.zero_add]
  · rw [Nat.add_comm (u * n) v, Nat.mul_comm u n, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt hv]

lemma baseAssign_eVar {Δ T : ℕ} (w : ReducedWitness Δ T)
    {u v : ℕ} (hu : u < w.n') (hv : v < w.n') :
    baseAssign w (eVar w.n' u v) = decide (w.G'.Adj ⟨u, hu⟩ ⟨v, hv⟩) := by
  unfold eVar baseAssign
  by_cases huv : u < v
  · have hm := div_mul_lt_div_mod hu hv
    rw [if_pos huv]
    dsimp only
    rw [if_pos ⟨hm.1, hm.2.1⟩]
    have hidx : (u * w.n' + v + 1 - 1) / w.n' < w.n' ∧
        (u * w.n' + v + 1 - 1) % w.n' < w.n' := by
      rw [Nat.add_sub_cancel, hm.2.2.1, hm.2.2.2]; exact ⟨hu, hv⟩
    rw [dif_pos hidx]
    have hx : (⟨(u * w.n' + v + 1 - 1) / w.n', hidx.1⟩ : Fin w.n') = ⟨u, hu⟩ :=
      Fin.ext (by dsimp only; rw [Nat.add_sub_cancel, hm.2.2.1])
    have hy : (⟨(u * w.n' + v + 1 - 1) % w.n', hidx.2⟩ : Fin w.n') = ⟨v, hv⟩ :=
      Fin.ext (by dsimp only; rw [Nat.add_sub_cancel, hm.2.2.2])
    rw [hx, hy]
  · have hm := div_mul_lt_div_mod hv hu
    rw [if_neg huv]
    dsimp only
    rw [if_pos ⟨hm.1, hm.2.1⟩]
    have hidx : (v * w.n' + u + 1 - 1) / w.n' < w.n' ∧
        (v * w.n' + u + 1 - 1) % w.n' < w.n' := by
      rw [Nat.add_sub_cancel, hm.2.2.1, hm.2.2.2]; exact ⟨hv, hu⟩
    rw [dif_pos hidx]
    have hx : (⟨(v * w.n' + u + 1 - 1) / w.n', hidx.1⟩ : Fin w.n') = ⟨v, hv⟩ :=
      Fin.ext (by dsimp only; rw [Nat.add_sub_cancel, hm.2.2.1])
    have hy : (⟨(v * w.n' + u + 1 - 1) % w.n', hidx.2⟩ : Fin w.n') = ⟨u, hu⟩ :=
      Fin.ext (by dsimp only; rw [Nat.add_sub_cancel, hm.2.2.2])
    rw [hx, hy]
    by_cases hadj : w.G'.Adj ⟨u, hu⟩ ⟨v, hv⟩
    · have hadj' : w.G'.Adj ⟨v, hv⟩ ⟨u, hu⟩ := hadj.symm
      simp only [hadj, decide_true, hadj']
    · have hadj' : ¬ w.G'.Adj ⟨v, hv⟩ ⟨u, hu⟩ := fun h => hadj h.symm
      simp only [hadj, decide_false, hadj']

lemma baseAssign_cVar {Δ T : ℕ} (w : ReducedWitness Δ T)
    {u v : ℕ} (hu : u < w.n') (hv : v < w.n') :
    baseAssign w (cVar w.n' u v) = decide (s(⟨u, hu⟩, ⟨v, hv⟩) ∈ w.C') := by
  unfold cVar eVar baseAssign
  have h2nn : 2 * w.n' * w.n' = w.n' * w.n' + w.n' * w.n' := by
    rw [Nat.two_mul, Nat.add_mul]
  by_cases huv : u < v
  · have hm := div_mul_lt_div_mod hu hv
    have hnot1 : ¬ (1 ≤ w.n' * w.n' + (u * w.n' + v + 1) ∧
        w.n' * w.n' + (u * w.n' + v + 1) ≤ w.n' * w.n') := by omega
    have h12 : w.n' * w.n' + 1 ≤ w.n' * w.n' + (u * w.n' + v + 1) ∧
        w.n' * w.n' + (u * w.n' + v + 1) ≤ 2 * w.n' * w.n' := by omega
    have hsub : w.n' * w.n' + (u * w.n' + v + 1) - w.n' * w.n' - 1 = u * w.n' + v := by omega
    rw [if_pos huv]
    dsimp only
    rw [if_neg hnot1, if_pos h12]
    have hidx : (w.n' * w.n' + (u * w.n' + v + 1) - w.n' * w.n' - 1) / w.n' < w.n' ∧
        (w.n' * w.n' + (u * w.n' + v + 1) - w.n' * w.n' - 1) % w.n' < w.n' := by
      rw [hsub, hm.2.2.1, hm.2.2.2]; exact ⟨hu, hv⟩
    rw [dif_pos hidx]
    have hx : (⟨(w.n' * w.n' + (u * w.n' + v + 1) - w.n' * w.n' - 1) / w.n', hidx.1⟩ : Fin w.n') =
        ⟨u, hu⟩ := Fin.ext (by dsimp only; rw [hsub, hm.2.2.1])
    have hy : (⟨(w.n' * w.n' + (u * w.n' + v + 1) - w.n' * w.n' - 1) % w.n', hidx.2⟩ : Fin w.n') =
        ⟨v, hv⟩ := Fin.ext (by dsimp only; rw [hsub, hm.2.2.2])
    rw [hx, hy]
  · have hm := div_mul_lt_div_mod hv hu
    have hnot1 : ¬ (1 ≤ w.n' * w.n' + (v * w.n' + u + 1) ∧
        w.n' * w.n' + (v * w.n' + u + 1) ≤ w.n' * w.n') := by omega
    have h12 : w.n' * w.n' + 1 ≤ w.n' * w.n' + (v * w.n' + u + 1) ∧
        w.n' * w.n' + (v * w.n' + u + 1) ≤ 2 * w.n' * w.n' := by omega
    have hsub : w.n' * w.n' + (v * w.n' + u + 1) - w.n' * w.n' - 1 = v * w.n' + u := by omega
    rw [if_neg huv]
    dsimp only
    rw [if_neg hnot1, if_pos h12]
    have hidx : (w.n' * w.n' + (v * w.n' + u + 1) - w.n' * w.n' - 1) / w.n' < w.n' ∧
        (w.n' * w.n' + (v * w.n' + u + 1) - w.n' * w.n' - 1) % w.n' < w.n' := by
      rw [hsub, hm.2.2.1, hm.2.2.2]; exact ⟨hv, hu⟩
    rw [dif_pos hidx]
    have hx : (⟨(w.n' * w.n' + (v * w.n' + u + 1) - w.n' * w.n' - 1) / w.n', hidx.1⟩ : Fin w.n') =
        ⟨v, hv⟩ := Fin.ext (by dsimp only; rw [hsub, hm.2.2.1])
    have hy : (⟨(w.n' * w.n' + (v * w.n' + u + 1) - w.n' * w.n' - 1) % w.n', hidx.2⟩ : Fin w.n') =
        ⟨u, hu⟩ := Fin.ext (by dsimp only; rw [hsub, hm.2.2.2])
    rw [hx, hy, Sym2.eq_swap]

lemma evalLit_baseAssign_eLit {Δ T : ℕ} (w : ReducedWitness Δ T)
    {u v : ℕ} (hu : u < w.n') (hv : v < w.n') :
    evalLit (baseAssign w) (eLit w.n' u v) = decide (w.G'.Adj ⟨u, hu⟩ ⟨v, hv⟩) := by
  unfold eLit
  rw [evalLit_pos (eVar_pos w.n' u v), baseAssign_eVar w hu hv]

lemma evalLit_baseAssign_neg_eLit {Δ T : ℕ} (w : ReducedWitness Δ T)
    {u v : ℕ} (hu : u < w.n') (hv : v < w.n') :
    evalLit (baseAssign w) (-eLit w.n' u v) = !decide (w.G'.Adj ⟨u, hu⟩ ⟨v, hv⟩) := by
  unfold eLit
  rw [evalLit_neg (eVar_pos w.n' u v), baseAssign_eVar w hu hv]

lemma evalLit_baseAssign_cLit {Δ T : ℕ} (w : ReducedWitness Δ T)
    {u v : ℕ} (hu : u < w.n') (hv : v < w.n') :
    evalLit (baseAssign w) (cLit w.n' u v) = decide (s(⟨u, hu⟩, ⟨v, hv⟩) ∈ w.C') := by
  unfold cLit
  rw [evalLit_pos (cVar_pos w.n' u v), baseAssign_cVar w hu hv]

lemma evalLit_baseAssign_neg_cLit {Δ T : ℕ} (w : ReducedWitness Δ T)
    {u v : ℕ} (hu : u < w.n') (hv : v < w.n') :
    evalLit (baseAssign w) (-cLit w.n' u v) = !decide (s(⟨u, hu⟩, ⟨v, hv⟩) ∈ w.C') := by
  unfold cLit
  rw [evalLit_neg (cVar_pos w.n' u v), baseAssign_cVar w hu hv]

noncomputable def rowO {Δ T : ℕ} (w : ReducedWitness Δ T) (o : ℕ) : List Bool :=
  (List.range (w.r₀ - 2)).map fun s =>
    if hs : 2 + s < w.n' ∧ w.r₀ + o < w.n' then
      decide (w.G'.Adj ⟨2 + s, hs.1⟩ ⟨w.r₀ + o, hs.2⟩)
    else false

lemma rowO_length {Δ T : ℕ} (w : ReducedWitness Δ T) (o : ℕ) :
    (rowO w o).length = w.r₀ - 2 := by
  simp [rowO]

def lexGeListBool : List Bool → List Bool → Bool
  | [], _ => true
  | _ :: _, [] => true
  | x :: xs, y :: ys => if x == y then lexGeListBool xs ys else x

lemma lexGeListBool_total (xs ys : List Bool) :
    lexGeListBool xs ys = true ∨ lexGeListBool ys xs = true := by
  induction xs generalizing ys with
  | nil => left; rfl
  | cons x xs ih =>
    cases ys with
    | nil => right; rfl
    | cons y ys =>
      simp only [lexGeListBool]
      by_cases hxy : x = y
      · simp [hxy, ih ys]
      · cases x <;> cases y <;> simp_all

lemma lexGeListBool_trans {m : ℕ} :
    ∀ (xs ys zs : List Bool),
      xs.length = m → ys.length = m → zs.length = m →
      lexGeListBool xs ys = true → lexGeListBool ys zs = true →
      lexGeListBool xs zs = true := by
  intro xs
  induction xs generalizing m with
  | nil => intro _ _ _ _ _ _ _; rfl
  | cons x xs ih =>
    intro ys zs hxs hys hzs h1 h2
    cases ys with
    | nil => simp at hxs hys; omega
    | cons y ys =>
      cases zs with
      | nil => simp at hxs hzs; omega
      | cons z zs =>
        cases m with
        | zero => simp at hxs
        | succ m' =>
          have hxs' : xs.length = m' := by simpa using hxs
          have hys' : ys.length = m' := by simpa using hys
          have hzs' : zs.length = m' := by simpa using hzs
          simp only [lexGeListBool] at h1 h2 ⊢
          by_cases hxy : x = y
          · by_cases hyz : y = z
            · have hxz : x = z := hxy.trans hyz
              simp only [hxy, beq_self_eq_true, ↓reduceIte] at h1
              simp only [hyz, beq_self_eq_true, ↓reduceIte] at h2
              simp only [hxz, beq_self_eq_true, ↓reduceIte]
              exact ih ys zs hxs' hys' hzs' h1 h2
            · simp only [hxy, beq_self_eq_true, ↓reduceIte] at h1
              have hbyz : (y == z) = false := beq_false_of_ne hyz
              have hbxz : (x == z) = false := beq_false_of_ne (fun h => hyz (hxy ▸ h))
              rw [hbyz] at h2
              rw [hbxz]
              simpa [hxy] using h2
          · have hbxy : (x == y) = false := beq_false_of_ne hxy
            rw [hbxy] at h1
            have hx_true : x = true := by simpa using h1
            have hy_false : y = false := by cases x <;> cases y <;> simp_all
            by_cases hyz : y = z
            · rw [← hyz, hy_false, hx_true]; rfl
            · have hbyz : (y == z) = false := beq_false_of_ne hyz
              rw [hbyz] at h2
              simp [hy_false] at h2

lemma lexGeBool_baseAssign_eq_rowO {Δ T : ℕ} (w : ReducedWitness Δ T)
    {o₁ o₂ : ℕ} (ho₁ : w.r₀ + o₁ < w.n') (ho₂ : w.r₀ + o₂ < w.n') :
    lexGeBool (baseAssign w)
      ((List.range (w.r₀ - 2)).map fun s => eLit w.n' (2 + s) (w.r₀ + o₁))
      ((List.range (w.r₀ - 2)).map fun s => eLit w.n' (2 + s) (w.r₀ + o₂)) =
    lexGeListBool (rowO w o₁) (rowO w o₂) := by
  have hgen : ∀ l : List ℕ, (∀ s ∈ l, s < w.r₀ - 2) →
      lexGeBool (baseAssign w)
        (l.map fun s => eLit w.n' (2 + s) (w.r₀ + o₁))
        (l.map fun s => eLit w.n' (2 + s) (w.r₀ + o₂)) =
      lexGeListBool
        (l.map fun s => if hs : 2 + s < w.n' ∧ w.r₀ + o₁ < w.n' then
          decide (w.G'.Adj ⟨2 + s, hs.1⟩ ⟨w.r₀ + o₁, hs.2⟩) else false)
        (l.map fun s => if hs : 2 + s < w.n' ∧ w.r₀ + o₂ < w.n' then
          decide (w.G'.Adj ⟨2 + s, hs.1⟩ ⟨w.r₀ + o₂, hs.2⟩) else false) := by
    intro l hl
    induction l with
    | nil => rfl
    | cons s rest ih =>
      have hs : s < w.r₀ - 2 := hl s List.mem_cons_self
      have hs_lt : 2 + s < w.n' := by have := w.hr₀_le_n'; omega
      simp only [List.map_cons, lexGeBool, lexGeListBool]
      rw [evalLit_baseAssign_eLit w hs_lt ho₁, evalLit_baseAssign_eLit w hs_lt ho₂,
        dif_pos ⟨hs_lt, ho₁⟩, dif_pos ⟨hs_lt, ho₂⟩]
      split
      · exact ih (fun t ht => hl t (List.mem_cons_of_mem _ ht))
      · rfl
  exact hgen (List.range (w.r₀ - 2)) (fun s hs => List.mem_range.mp hs)

structure SortedWitness (Δ T : ℕ) extends ReducedWitness Δ T where
  hsorted_S : ∀ s : ℕ, ∀ hs : s + 1 < r₀ - 2,
    (G'.Adj ⟨0, by have := hr₀_ge; have := hr₀_le_n'; omega⟩
            ⟨2 + (s + 1), by have := hr₀_le_n'; omega⟩ →
     G'.Adj ⟨0, by have := hr₀_ge; have := hr₀_le_n'; omega⟩
            ⟨2 + s, by have := hr₀_le_n'; omega⟩) ∧
    (G'.Adj ⟨0, by have := hr₀_ge; have := hr₀_le_n'; omega⟩
            ⟨2 + s, by have := hr₀_le_n'; omega⟩ →
     G'.Adj ⟨0, by have := hr₀_ge; have := hr₀_le_n'; omega⟩
            ⟨2 + (s + 1), by have := hr₀_le_n'; omega⟩ →
     G'.Adj ⟨1, by have := hr₀_ge; have := hr₀_le_n'; omega⟩
            ⟨2 + (s + 1), by have := hr₀_le_n'; omega⟩ →
     G'.Adj ⟨1, by have := hr₀_ge; have := hr₀_le_n'; omega⟩
            ⟨2 + s, by have := hr₀_le_n'; omega⟩)
  hsorted_O : ∀ o : ℕ, o + 1 < n' - r₀ →
    lexGeListBool (rowO toReducedWitness o) (rowO toReducedWitness (o + 1)) = true

theorem exists_perm_antitone {α : Type*} (le : α → α → Prop)
    (htot : ∀ a b, le a b ∨ le b a)
    (htrans : ∀ a b c, le a b → le b c → le a c) :
    ∀ {m : ℕ} (f : Fin m → α),
      ∃ σ : Equiv.Perm (Fin m), ∀ i j : Fin m, i ≤ j → le (f (σ j)) (f (σ i)) := by
  intro m
  induction m with
  | zero =>
    intro f
    exact ⟨Equiv.refl (Fin 0), fun i => Fin.elim0 i⟩
  | succ m' ih =>
    intro f
    have hmax : ∀ (k : ℕ) (g : Fin (k + 1) → α), ∃ i₀ : Fin (k + 1), ∀ j, le (g j) (g i₀) := by
      intro k
      induction k with
      | zero =>
        intro g
        exact ⟨0, fun j => by
          have hj : j = 0 := Fin.ext (by omega)
          subst hj
          rcases htot (g 0) (g 0) with h | h <;> exact h⟩
      | succ k' ihk =>
        intro g
        obtain ⟨i₁, hi₁⟩ := ihk (fun j => g j.succ)
        rcases htot (g 0) (g i₁.succ) with h01 | h10
        · refine ⟨i₁.succ, fun j => ?_⟩
          refine Fin.cases h01 (fun j' => hi₁ j') j
        · refine ⟨0, fun j => ?_⟩
          refine Fin.cases ?_ (fun j' => htrans _ _ _ (hi₁ j') h10) j
          rcases htot (g 0) (g 0) with h | h <;> exact h
    obtain ⟨i₀, hi₀⟩ := hmax m' f
    let sw := Equiv.swap (0 : Fin (m' + 1)) i₀
    obtain ⟨τ, hτ⟩ := ih (fun j : Fin m' => f (sw j.succ))
    let liftτ : Equiv.Perm (Fin (m' + 1)) :=
      { toFun := fun i => if h : i.1 = 0 then ⟨0, Nat.succ_pos m'⟩ else (τ ⟨i.1 - 1, by omega⟩).succ
        invFun := fun i => if h : i.1 = 0 then ⟨0, Nat.succ_pos m'⟩ else (τ.symm ⟨i.1 - 1, by omega⟩).succ
        left_inv := fun i => by
          by_cases h : i.1 = 0
          · dsimp only; rw [dif_pos h]; dsimp only; rw [dif_pos rfl]; exact Fin.ext h.symm
          · dsimp only; rw [dif_neg h]
            have hsuc : ((τ ⟨i.1 - 1, by omega⟩).succ).1 ≠ 0 := by rw [Fin.val_succ]; omega
            rw [dif_neg hsuc]
            apply Fin.ext
            rw [Fin.val_succ]
            have hsub : (⟨((τ ⟨i.1 - 1, by omega⟩).succ).1 - 1, by omega⟩ : Fin m') =
                τ ⟨i.1 - 1, by omega⟩ := Fin.ext (by dsimp only; rw [Fin.val_succ]; omega)
            rw [hsub, Equiv.symm_apply_apply]
            dsimp only
            omega
        right_inv := fun i => by
          by_cases h : i.1 = 0
          · dsimp only; rw [dif_pos h]; dsimp only; rw [dif_pos rfl]; exact Fin.ext h.symm
          · dsimp only; rw [dif_neg h]
            have hsuc : ((τ.symm ⟨i.1 - 1, by omega⟩).succ).1 ≠ 0 := by rw [Fin.val_succ]; omega
            rw [dif_neg hsuc]
            apply Fin.ext
            rw [Fin.val_succ]
            have hsub : (⟨((τ.symm ⟨i.1 - 1, by omega⟩).succ).1 - 1, by omega⟩ : Fin m') =
                τ.symm ⟨i.1 - 1, by omega⟩ := Fin.ext (by dsimp only; rw [Fin.val_succ]; omega)
            rw [hsub, Equiv.apply_symm_apply]
            dsimp only
            omega }
    refine ⟨liftτ.trans sw, fun i j hij => ?_⟩
    simp only [Equiv.coe_trans, Function.comp_apply]
    by_cases hi : i.1 = 0
    · have hσ0 : liftτ i = ⟨0, Nat.succ_pos m'⟩ := by
        dsimp only [liftτ, Equiv.coe_fn_mk]; rw [dif_pos hi]
      rw [hσ0]
      change le (f (sw (liftτ j))) (f (sw 0))
      have hsw0 : sw (0 : Fin (m' + 1)) = i₀ := Equiv.swap_apply_left 0 i₀
      rw [hsw0]
      exact hi₀ (sw (liftτ j))
    · have hj : j.1 ≠ 0 := by have := Fin.le_def.mp hij; omega
      have hσi : liftτ i = (τ ⟨i.1 - 1, by omega⟩).succ := by
        dsimp only [liftτ, Equiv.coe_fn_mk]; rw [dif_neg hi]
      have hσj : liftτ j = (τ ⟨j.1 - 1, by omega⟩).succ := by
        dsimp only [liftτ, Equiv.coe_fn_mk]; rw [dif_neg hj]
      rw [hσi, hσj]
      exact hτ ⟨i.1 - 1, by omega⟩ ⟨j.1 - 1, by omega⟩
        (Fin.le_def.mpr (by dsimp only; have := Fin.le_def.mp hij; omega))

def liftBlockPerm {n' r₀ : ℕ} (hr₀_ge : 2 ≤ r₀) (hr₀_le : r₀ ≤ n')
    (σS : Equiv.Perm (Fin (r₀ - 2))) (σO : Equiv.Perm (Fin (n' - r₀))) :
    Equiv.Perm (Fin n') where
  toFun v :=
    if h2 : v.1 < 2 then v
    else if hr : v.1 < r₀ then ⟨2 + (σS ⟨v.1 - 2, by omega⟩).1, by omega⟩
    else ⟨r₀ + (σO ⟨v.1 - r₀, by omega⟩).1, by omega⟩
  invFun v :=
    if h2 : v.1 < 2 then v
    else if hr : v.1 < r₀ then ⟨2 + (σS.symm ⟨v.1 - 2, by omega⟩).1, by omega⟩
    else ⟨r₀ + (σO.symm ⟨v.1 - r₀, by omega⟩).1, by omega⟩
  left_inv v := by
    by_cases h2 : v.1 < 2
    · dsimp only; rw [dif_pos h2, dif_pos h2]
    · by_cases hr : v.1 < r₀
      · have h1 : ¬ 2 + (σS ⟨v.1 - 2, by omega⟩).1 < 2 := by omega
        have h2' : 2 + (σS ⟨v.1 - 2, by omega⟩).1 < r₀ := by
          have := (σS ⟨v.1 - 2, by omega⟩).isLt; omega
        dsimp only; rw [dif_neg h2, dif_pos hr]; dsimp only; rw [dif_neg h1, dif_pos h2']
        apply Fin.ext
        dsimp only
        have hsub : (⟨2 + (σS ⟨v.1 - 2, by omega⟩).1 - 2, by omega⟩ : Fin (r₀ - 2)) =
            σS ⟨v.1 - 2, by omega⟩ := Fin.ext (by dsimp only; omega)
        rw [hsub, Equiv.symm_apply_apply]
        dsimp only
        omega
      · have h1 : ¬ r₀ + (σO ⟨v.1 - r₀, by omega⟩).1 < 2 := by omega
        have h2' : ¬ r₀ + (σO ⟨v.1 - r₀, by omega⟩).1 < r₀ := by omega
        dsimp only; rw [dif_neg h2, dif_neg hr]; dsimp only; rw [dif_neg h1, dif_neg h2']
        apply Fin.ext
        dsimp only
        have hsub : (⟨r₀ + (σO ⟨v.1 - r₀, by omega⟩).1 - r₀, by omega⟩ : Fin (n' - r₀)) =
            σO ⟨v.1 - r₀, by omega⟩ := Fin.ext (by dsimp only; omega)
        rw [hsub, Equiv.symm_apply_apply]
        dsimp only
        omega
  right_inv v := by
    by_cases h2 : v.1 < 2
    · dsimp only; rw [dif_pos h2, dif_pos h2]
    · by_cases hr : v.1 < r₀
      · have h1 : ¬ 2 + (σS.symm ⟨v.1 - 2, by omega⟩).1 < 2 := by omega
        have h2' : 2 + (σS.symm ⟨v.1 - 2, by omega⟩).1 < r₀ := by
          have := (σS.symm ⟨v.1 - 2, by omega⟩).isLt; omega
        dsimp only; rw [dif_neg h2, dif_pos hr]; dsimp only; rw [dif_neg h1, dif_pos h2']
        apply Fin.ext
        dsimp only
        have hsub : (⟨2 + (σS.symm ⟨v.1 - 2, by omega⟩).1 - 2, by omega⟩ : Fin (r₀ - 2)) =
            σS.symm ⟨v.1 - 2, by omega⟩ := Fin.ext (by dsimp only; omega)
        rw [hsub, Equiv.apply_symm_apply]
        dsimp only
        omega
      · have h1 : ¬ r₀ + (σO.symm ⟨v.1 - r₀, by omega⟩).1 < 2 := by omega
        have h2' : ¬ r₀ + (σO.symm ⟨v.1 - r₀, by omega⟩).1 < r₀ := by omega
        dsimp only; rw [dif_neg h2, dif_neg hr]; dsimp only; rw [dif_neg h1, dif_neg h2']
        apply Fin.ext
        dsimp only
        have hsub : (⟨r₀ + (σO.symm ⟨v.1 - r₀, by omega⟩).1 - r₀, by omega⟩ : Fin (n' - r₀)) =
            σO.symm ⟨v.1 - r₀, by omega⟩ := Fin.ext (by dsimp only; omega)
        rw [hsub, Equiv.apply_symm_apply]
        dsimp only
        omega

lemma liftBlockPerm_lt2 {n' r₀ : ℕ} {hr₀_ge : 2 ≤ r₀} {hr₀_le : r₀ ≤ n'}
    {σS : Equiv.Perm (Fin (r₀ - 2))} {σO : Equiv.Perm (Fin (n' - r₀))}
    {v : Fin n'} (hv : v.1 < 2) :
    liftBlockPerm hr₀_ge hr₀_le σS σO v = v := by
  dsimp only [liftBlockPerm, Equiv.coe_fn_mk]
  rw [dif_pos hv]

lemma liftBlockPerm_S {n' r₀ : ℕ} {hr₀_ge : 2 ≤ r₀} {hr₀_le : r₀ ≤ n'}
    {σS : Equiv.Perm (Fin (r₀ - 2))} {σO : Equiv.Perm (Fin (n' - r₀))}
    {s : ℕ} (hs : s < r₀ - 2) :
    liftBlockPerm hr₀_ge hr₀_le σS σO ⟨2 + s, by omega⟩ =
      ⟨2 + (σS ⟨s, hs⟩).1, by have := (σS ⟨s, hs⟩).isLt; omega⟩ := by
  have h1 : ¬ 2 + s < 2 := by omega
  have h2 : 2 + s < r₀ := by omega
  dsimp only [liftBlockPerm, Equiv.coe_fn_mk]
  rw [dif_neg h1, dif_pos h2]
  apply Fin.ext
  dsimp only
  have hsub : (⟨2 + s - 2, by omega⟩ : Fin (r₀ - 2)) = ⟨s, hs⟩ := Fin.ext (by dsimp only; omega)
  rw [hsub]

lemma liftBlockPerm_O {n' r₀ : ℕ} {hr₀_ge : 2 ≤ r₀} {hr₀_le : r₀ ≤ n'}
    {σS : Equiv.Perm (Fin (r₀ - 2))} {σO : Equiv.Perm (Fin (n' - r₀))}
    {o : ℕ} (ho : o < n' - r₀) :
    liftBlockPerm hr₀_ge hr₀_le σS σO ⟨r₀ + o, by omega⟩ =
      ⟨r₀ + (σO ⟨o, ho⟩).1, by have := (σO ⟨o, ho⟩).isLt; omega⟩ := by
  have h1 : ¬ r₀ + o < 2 := by omega
  have h2 : ¬ r₀ + o < r₀ := by omega
  dsimp only [liftBlockPerm, Equiv.coe_fn_mk]
  rw [dif_neg h1, dif_neg h2]
  apply Fin.ext
  dsimp only
  have hsub : (⟨r₀ + o - r₀, by omega⟩ : Fin (n' - r₀)) = ⟨o, ho⟩ := Fin.ext (by dsimp only; omega)
  rw [hsub]

lemma liftBlockPerm_lt_r0_iff {n' r₀ : ℕ} (hr₀_ge : 2 ≤ r₀) (hr₀_le : r₀ ≤ n')
    (σS : Equiv.Perm (Fin (r₀ - 2))) (σO : Equiv.Perm (Fin (n' - r₀))) (v : Fin n') :
    (liftBlockPerm hr₀_ge hr₀_le σS σO v).1 < r₀ ↔ v.1 < r₀ := by
  dsimp only [liftBlockPerm, Equiv.coe_fn_mk]
  by_cases h2 : v.1 < 2
  · rw [dif_pos h2]
  · by_cases hr : v.1 < r₀
    · rw [dif_neg h2, dif_pos hr]
      dsimp only
      have hlt := (σS ⟨v.1 - 2, by omega⟩).isLt
      constructor <;> intro <;> omega
    · rw [dif_neg h2, dif_neg hr]
      dsimp only
      constructor <;> intro <;> omega

noncomputable def transportWitness {Δ T : ℕ} (w : ReducedWitness Δ T)
    (σ : Equiv.Perm (Fin w.n'))
    (h0 : σ ⟨0, by have := w.hr₀_ge; have := w.hr₀_le_n'; omega⟩ =
             ⟨0, by have := w.hr₀_ge; have := w.hr₀_le_n'; omega⟩)
    (h1 : σ ⟨1, by have := w.hr₀_ge; have := w.hr₀_le_n'; omega⟩ =
             ⟨1, by have := w.hr₀_ge; have := w.hr₀_le_n'; omega⟩)
    (hR₀ : ∀ v : Fin w.n', (σ v).1 < w.r₀ ↔ v.1 < w.r₀) :
    ReducedWitness Δ T where
  n' := w.n'
  r₀ := w.r₀
  G' := w.G'.comap σ
  C' := w.C'.image (Sym2.map σ.symm)
  hr₀_ge := w.hr₀_ge
  hr₀_le_n' := w.hr₀_le_n'
  hr₀_le_two_Δ := w.hr₀_le_two_Δ
  hT_tight := w.hT_tight
  hT_bound := w.hT_bound
  hn'_bound := w.hn'_bound
  hhandshaking := w.hhandshaking
  hmaxDeg v := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    refine Nat.le_trans (le_of_eq ?_)
      (Nat.le_trans (le_of_eq (SimpleGraph.card_neighborFinset_eq_degree w.G' (σ v))) (w.hmaxDeg (σ v)))
    refine Finset.card_bij (fun x _ => σ x) ?_ ?_ ?_
    · intro x hx
      rw [SimpleGraph.mem_neighborFinset] at hx ⊢
      exact hx
    · intro _ _ _ _ h
      exact σ.injective h
    · intro y hy
      refine ⟨σ.symm y, ?_, σ.apply_symm_apply y⟩
      rw [SimpleGraph.mem_neighborFinset] at hy ⊢
      simpa [SimpleGraph.comap_adj] using hy
  hclique := by
    have hcard : (w.C'.image (Sym2.map σ.symm)).card = w.C'.card :=
      Finset.card_image_of_injective w.C' (Sym2.map.injective σ.symm.injective)
    refine ⟨by rw [hcard]; exact w.hclique.card_ge, ?_, ?_⟩
    · intro e he
      rcases Finset.mem_image.mp he with ⟨e₁, he₁, rfl⟩
      have hedge := w.hclique.subset_edges e₁ he₁
      induction e₁ using Sym2.ind with
      | _ x y => simpa [SimpleGraph.mem_edgeSet, SimpleGraph.comap_adj] using hedge
    · intro e₁ he₁ e₂ he₂
      rcases Finset.mem_image.mp he₁ with ⟨f₁, hf₁, rfl⟩
      rcases Finset.mem_image.mp he₂ with ⟨f₂, hf₂, rfl⟩
      rcases w.hclique.pairwise_strong f₁ hf₁ f₂ hf₂ with ⟨a, b, ha, hb, hab⟩
      refine ⟨σ.symm a, σ.symm b, Sym2.mem_map.mpr ⟨a, ha, rfl⟩,
        Sym2.mem_map.mpr ⟨b, hb, rfl⟩, ?_⟩
      rcases hab with rfl | h
      · exact Or.inl rfl
      · right; simpa [SimpleGraph.comap_adj] using h
  hseed_mem := by
    have h0' : σ.symm ⟨0, by have := w.hr₀_ge; have := w.hr₀_le_n'; omega⟩ =
               ⟨0, by have := w.hr₀_ge; have := w.hr₀_le_n'; omega⟩ :=
      σ.symm_apply_eq.mpr h0.symm
    have h1' : σ.symm ⟨1, by have := w.hr₀_ge; have := w.hr₀_le_n'; omega⟩ =
               ⟨1, by have := w.hr₀_ge; have := w.hr₀_le_n'; omega⟩ :=
      σ.symm_apply_eq.mpr h1.symm
    rw [← h0', ← h1']
    exact Finset.mem_image.mpr ⟨_, w.hseed_mem, by simp⟩
  hR₀_in v hv2 hvr0 := by
    have h0_lt : 0 < w.n' := by have := w.hr₀_ge; have := w.hr₀_le_n'; omega
    have h1_lt : 1 < w.n' := by have := w.hr₀_ge; have := w.hr₀_le_n'; omega
    have hσ2 : 2 ≤ (σ v).1 := by
      by_contra hlt
      have h0_eq : σ v = ⟨0, h0_lt⟩ ∨ σ v = ⟨1, h1_lt⟩ := by
        cases h0v : (σ v).1 with
        | zero => exact Or.inl (Fin.ext (by dsimp only; omega))
        | succ m => exact Or.inr (Fin.ext (by dsimp only; omega))
      rcases h0_eq with h | h
      · have hv0 := congrArg Fin.val (σ.injective (h.trans h0.symm)); dsimp only at hv0; omega
      · have hv1 := congrArg Fin.val (σ.injective (h.trans h1.symm)); dsimp only at hv1; omega
    have hσr0 : (σ v).1 < w.r₀ := (hR₀ v).mpr hvr0
    simpa [SimpleGraph.comap_adj, h0, h1] using w.hR₀_in (σ v) hσ2 hσr0
  hR₀_out v hge := by
    have hσ_ge : w.r₀ ≤ (σ v).1 := by
      by_contra hlt; exact absurd ((hR₀ v).mp (by omega)) (by omega)
    simpa [SimpleGraph.comap_adj, h0, h1] using w.hR₀_out (σ v) hσ_ge
  hall_meet_R₀ e he := by
    rcases Finset.mem_image.mp he with ⟨f, hf, rfl⟩
    rcases w.hall_meet_R₀ f hf with ⟨u, huf, hu⟩
    refine ⟨σ.symm u, Sym2.mem_map.mpr ⟨u, huf, rfl⟩, ?_⟩
    exact (hR₀ (σ.symm u)).mp (by simpa using hu)
  hvertex_min v := by
    rcases w.hvertex_min (σ v) with ⟨f, hf, hvf⟩
    exact ⟨Sym2.map σ.symm f, Finset.mem_image.mpr ⟨f, hf, rfl⟩,
      Sym2.mem_map.mpr ⟨σ v, hvf, σ.symm_apply_apply v⟩⟩
  houtside_to_S o ho := by
    have hσ_ge : w.r₀ ≤ (σ o).1 := by
      by_contra hlt; exact absurd ((hR₀ o).mp (by omega)) (by omega)
    rcases w.houtside_to_S (σ o) hσ_ge with ⟨s, hs2, hsr0, hso⟩
    let s' := σ.symm s
    have hs'_lt : s'.1 < w.r₀ := (hR₀ s').mp (by simpa [s'] using hsr0)
    have hs'_2 : 2 ≤ s'.1 := by
      by_contra hlt2
      have hcases : s'.1 = 0 ∨ s'.1 = 1 := by omega
      have h0_lt : 0 < w.n' := by have := w.hr₀_ge; have := w.hr₀_le_n'; omega
      have h1_lt : 1 < w.n' := by have := w.hr₀_ge; have := w.hr₀_le_n'; omega
      rcases hcases with h0s | h1s
      · have hse : s' = ⟨0, h0_lt⟩ := Fin.ext (by dsimp only; omega)
        have hss : s = ⟨0, h0_lt⟩ := by rw [← σ.apply_symm_apply s, ← h0]; congr 1
        have hval := congrArg Fin.val hss; dsimp only at hval; omega
      · have hse : s' = ⟨1, h1_lt⟩ := Fin.ext (by dsimp only; omega)
        have hss : s = ⟨1, h1_lt⟩ := by rw [← σ.apply_symm_apply s, ← h1]; congr 1
        have hval := congrArg Fin.val hss; dsimp only at hval; omega
    refine ⟨s', hs'_2, hs'_lt, ?_⟩
    refine Finset.mem_image.mpr ⟨s(s, σ o), hso, ?_⟩
    simp [s']
  hmin_nbhd u v huv := by
    rcases Finset.mem_image.mp huv with ⟨f, hf, hfeq⟩
    have huv_w : s(σ u, σ v) ∈ w.C' := by
      induction f using Sym2.ind with
      | _ x y =>
        have hpair : s(σ.symm x, σ.symm y) = s(u, v) := by simpa [Sym2.map_mk] using hfeq
        rw [Sym2.eq_iff] at hpair
        rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · simpa using hf
        · simpa [Sym2.eq_swap] using hf
    refine Nat.le_trans (w.hmin_nbhd (σ u) (σ v) huv_w) (le_of_eq ?_)
    refine Finset.card_bij (fun y _ => σ.symm y) ?_ ?_ ?_
    · intro y hy
      simp only [Finset.mem_union, SimpleGraph.mem_neighborFinset, SimpleGraph.comap_adj,
        Equiv.apply_symm_apply] at hy ⊢
      exact hy
    · intro _ _ _ _ h
      exact σ.symm.injective h
    · intro x hx
      refine ⟨σ x, ?_, σ.symm_apply_apply x⟩
      simp only [Finset.mem_union, SimpleGraph.mem_neighborFinset, SimpleGraph.comap_adj] at hx ⊢
      exact hx

private def geS (a b : Bool × Bool) : Prop :=
  (if a.1 == b.1 then (!b.2 || a.2) else a.1) = true

private lemma geS_total (a b : Bool × Bool) : geS a b ∨ geS b a := by
  unfold geS
  cases a.1 <;> cases a.2 <;> cases b.1 <;> cases b.2 <;> simp

private lemma geS_trans (a b c : Bool × Bool) : geS a b → geS b c → geS a c := by
  unfold geS
  cases a.1 <;> cases a.2 <;> cases b.1 <;> cases b.2 <;> cases c.1 <;> cases c.2 <;> simp

theorem sort_reduced_witness_inv
    (P : ∀ {W : Type}, SimpleGraph W → Prop)
    (hP_comap : ∀ {W₁ W₂ : Type} {H : SimpleGraph W₁} (e : W₁ ≃ W₂), P H → P (H.comap e.symm))
    {Δ T : ℕ} (w : ReducedWitness Δ T) (hPw : P w.G') :
    ∃ sw : SortedWitness Δ T, sw.n' = w.n' ∧ sw.r₀ = w.r₀ ∧ P sw.G' := by
  have h0_lt : 0 < w.n' := by have := w.hr₀_ge; have := w.hr₀_le_n'; omega
  have h1_lt : 1 < w.n' := by have := w.hr₀_ge; have := w.hr₀_le_n'; omega
  let keyS : Fin (w.r₀ - 2) → Bool × Bool := fun i =>
    (decide (w.G'.Adj ⟨0, h0_lt⟩ ⟨2 + i.1, by have := w.hr₀_le_n'; omega⟩),
     decide (w.G'.Adj ⟨1, h1_lt⟩ ⟨2 + i.1, by have := w.hr₀_le_n'; omega⟩))
  obtain ⟨σS, hσS⟩ := exists_perm_antitone (fun a b => geS b a)
    (fun a b => geS_total b a) (fun a b c hab hbc => geS_trans c b a hbc hab) keyS
  let φ₁ : Equiv.Perm (Fin w.n') := liftBlockPerm w.hr₀_ge w.hr₀_le_n' σS (Equiv.refl _)
  have hφ1_0 : φ₁ ⟨0, h0_lt⟩ = ⟨0, h0_lt⟩ := liftBlockPerm_lt2 (by dsimp only; omega)
  have hφ1_1 : φ₁ ⟨1, h1_lt⟩ = ⟨1, h1_lt⟩ := liftBlockPerm_lt2 (by dsimp only; omega)
  let w₁ := transportWitness w φ₁ hφ1_0 hφ1_1 (liftBlockPerm_lt_r0_iff w.hr₀_ge w.hr₀_le_n' _ _)
  let keyO : Fin (w₁.n' - w₁.r₀) → { l : List Bool // l.length = w₁.r₀ - 2 } := fun o =>
    ⟨rowO w₁ o.1, rowO_length w₁ o.1⟩
  let geO : { l : List Bool // l.length = w₁.r₀ - 2 } →
      { l : List Bool // l.length = w₁.r₀ - 2 } → Prop := fun a b => lexGeListBool a.1 b.1 = true
  have hgeO_tot : ∀ a b, geO b a ∨ geO a b := fun a b => lexGeListBool_total b.1 a.1
  have hgeO_trans : ∀ a b c, geO b a → geO c b → geO c a := fun a b c hab hbc =>
    lexGeListBool_trans c.1 b.1 a.1 c.2 b.2 a.2 hbc hab
  obtain ⟨σO, hσO⟩ := exists_perm_antitone (fun a b => geO b a) hgeO_tot hgeO_trans keyO
  let φ₂ : Equiv.Perm (Fin w.n') := liftBlockPerm w.hr₀_ge w.hr₀_le_n' (Equiv.refl _) σO
  have hφ2_0 : φ₂ ⟨0, h0_lt⟩ = ⟨0, h0_lt⟩ := liftBlockPerm_lt2 (by dsimp only; omega)
  have hφ2_1 : φ₂ ⟨1, h1_lt⟩ = ⟨1, h1_lt⟩ := liftBlockPerm_lt2 (by dsimp only; omega)
  let w₂ := transportWitness w₁ φ₂ hφ2_0 hφ2_1 (liftBlockPerm_lt_r0_iff w₁.hr₀_ge w₁.hr₀_le_n' _ _)
  have hr₁ : w₁.r₀ = w.r₀ := rfl
  have hn₁ : w₁.n' = w.n' := rfl
  have hr₂ : w₂.r₀ = w.r₀ := rfl
  have hn₂ : w₂.n' = w.n' := rfl
  have hS_ok : ∀ s : ℕ, ∀ hs : s + 1 < w₂.r₀ - 2,
      (w₂.G'.Adj ⟨0, h0_lt⟩ ⟨2 + (s + 1), by have := w₂.hr₀_le_n'; omega⟩ →
       w₂.G'.Adj ⟨0, h0_lt⟩ ⟨2 + s, by have := w₂.hr₀_le_n'; omega⟩) ∧
      (w₂.G'.Adj ⟨0, h0_lt⟩ ⟨2 + s, by have := w₂.hr₀_le_n'; omega⟩ →
       w₂.G'.Adj ⟨0, h0_lt⟩ ⟨2 + (s + 1), by have := w₂.hr₀_le_n'; omega⟩ →
       w₂.G'.Adj ⟨1, h1_lt⟩ ⟨2 + (s + 1), by have := w₂.hr₀_le_n'; omega⟩ →
       w₂.G'.Adj ⟨1, h1_lt⟩ ⟨2 + s, by have := w₂.hr₀_le_n'; omega⟩) := by
    intro s hs
    have hs_r0 : s + 1 < w.r₀ - 2 := by rw [← hr₂]; exact hs
    have hs_lt_r0 : s < w.r₀ - 2 := by omega
    have hle : (⟨s, hs_lt_r0⟩ : Fin (w.r₀ - 2)) ≤ ⟨s + 1, hs_r0⟩ :=
      Fin.le_def.mpr (by dsimp only; omega)
    have hge : geS (keyS (σS ⟨s, hs_lt_r0⟩)) (keyS (σS ⟨s + 1, hs_r0⟩)) :=
      hσS ⟨s, hs_lt_r0⟩ ⟨s + 1, hs_r0⟩ hle
    have hφ2s : φ₂ ⟨2 + s, by have := w.hr₀_le_n'; omega⟩ =
        ⟨2 + s, by have := w.hr₀_le_n'; omega⟩ :=
      Fin.ext (by
        have h := liftBlockPerm_S (hr₀_ge := w.hr₀_ge) (hr₀_le := w.hr₀_le_n')
          (σS := Equiv.refl _) (σO := σO) hs_lt_r0
        simpa using congrArg Fin.val h)
    have hφ2s1 : φ₂ ⟨2 + (s + 1), by have := w.hr₀_le_n'; omega⟩ =
        ⟨2 + (s + 1), by have := w.hr₀_le_n'; omega⟩ :=
      Fin.ext (by
        have h := liftBlockPerm_S (hr₀_ge := w.hr₀_ge) (hr₀_le := w.hr₀_le_n')
          (σS := Equiv.refl _) (σO := σO) hs_r0
        simpa using congrArg Fin.val h)
    have hφ1s : φ₁ ⟨2 + s, by have := w.hr₀_le_n'; omega⟩ =
        ⟨2 + (σS ⟨s, hs_lt_r0⟩).1,
          by have := (σS ⟨s, hs_lt_r0⟩).isLt; have := w.hr₀_le_n'; omega⟩ :=
      liftBlockPerm_S (hr₀_ge := w.hr₀_ge) (hr₀_le := w.hr₀_le_n')
        (σS := σS) (σO := Equiv.refl _) hs_lt_r0
    have hφ1s1 : φ₁ ⟨2 + (s + 1), by have := w.hr₀_le_n'; omega⟩ =
        ⟨2 + (σS ⟨s + 1, hs_r0⟩).1,
          by have := (σS ⟨s + 1, hs_r0⟩).isLt; have := w.hr₀_le_n'; omega⟩ :=
      liftBlockPerm_S (hr₀_ge := w.hr₀_ge) (hr₀_le := w.hr₀_le_n')
        (σS := σS) (σO := Equiv.refl _) hs_r0
    have ha0s : w₂.G'.Adj ⟨0, h0_lt⟩ ⟨2 + s, by have := w₂.hr₀_le_n'; omega⟩ ↔
        w.G'.Adj ⟨0, h0_lt⟩ ⟨2 + (σS ⟨s, hs_lt_r0⟩).1,
          by have := (σS ⟨s, hs_lt_r0⟩).isLt; have := w.hr₀_le_n'; omega⟩ := by
      dsimp only [w₂, w₁, transportWitness]
      rw [SimpleGraph.comap_adj, SimpleGraph.comap_adj]
      exact iff_of_eq (congrArg₂ w.G'.Adj
        (by rw [hφ2_0, hφ1_0]) ((congrArg φ₁ hφ2s).trans hφ1s))
    have ha0s1 : w₂.G'.Adj ⟨0, h0_lt⟩ ⟨2 + (s + 1), by have := w₂.hr₀_le_n'; omega⟩ ↔
        w.G'.Adj ⟨0, h0_lt⟩ ⟨2 + (σS ⟨s + 1, hs_r0⟩).1,
          by have := (σS ⟨s + 1, hs_r0⟩).isLt; have := w.hr₀_le_n'; omega⟩ := by
      dsimp only [w₂, w₁, transportWitness]
      rw [SimpleGraph.comap_adj, SimpleGraph.comap_adj]
      exact iff_of_eq (congrArg₂ w.G'.Adj
        (by rw [hφ2_0, hφ1_0]) ((congrArg φ₁ hφ2s1).trans hφ1s1))
    have ha1s : w₂.G'.Adj ⟨1, h1_lt⟩ ⟨2 + s, by have := w₂.hr₀_le_n'; omega⟩ ↔
        w.G'.Adj ⟨1, h1_lt⟩ ⟨2 + (σS ⟨s, hs_lt_r0⟩).1,
          by have := (σS ⟨s, hs_lt_r0⟩).isLt; have := w.hr₀_le_n'; omega⟩ := by
      dsimp only [w₂, w₁, transportWitness]
      rw [SimpleGraph.comap_adj, SimpleGraph.comap_adj]
      exact iff_of_eq (congrArg₂ w.G'.Adj
        (by rw [hφ2_1, hφ1_1]) ((congrArg φ₁ hφ2s).trans hφ1s))
    have ha1s1 : w₂.G'.Adj ⟨1, h1_lt⟩ ⟨2 + (s + 1), by have := w₂.hr₀_le_n'; omega⟩ ↔
        w.G'.Adj ⟨1, h1_lt⟩ ⟨2 + (σS ⟨s + 1, hs_r0⟩).1,
          by have := (σS ⟨s + 1, hs_r0⟩).isLt; have := w.hr₀_le_n'; omega⟩ := by
      dsimp only [w₂, w₁, transportWitness]
      rw [SimpleGraph.comap_adj, SimpleGraph.comap_adj]
      exact iff_of_eq (congrArg₂ w.G'.Adj
        (by rw [hφ2_1, hφ1_1]) ((congrArg φ₁ hφ2s1).trans hφ1s1))
    rw [ha0s, ha0s1, ha1s, ha1s1]
    unfold geS keyS at hge
    dsimp only at hge
    constructor
    · intro h1
      by_cases h0 : w.G'.Adj ⟨0, h0_lt⟩ ⟨2 + (σS ⟨s, hs_lt_r0⟩).1,
          by have := (σS ⟨s, hs_lt_r0⟩).isLt; have := w.hr₀_le_n'; omega⟩
      · exact h0
      · simp [h0, h1] at hge
    · intro h0a h0b h1b
      simp [h0a, h0b, h1b] at hge
      exact hge
  have hO_ok : ∀ o : ℕ, o + 1 < w₂.n' - w₂.r₀ →
      lexGeListBool (rowO w₂ o) (rowO w₂ (o + 1)) = true := by
    intro o ho
    have ho_1 : o + 1 < w₁.n' - w₁.r₀ := ho
    have ho_0 : o < w₁.n' - w₁.r₀ := by omega
    have hle : (⟨o, ho_0⟩ : Fin (w₁.n' - w₁.r₀)) ≤ ⟨o + 1, ho_1⟩ :=
      Fin.le_def.mpr (by dsimp only; omega)
    have hge : geO (keyO (σO ⟨o, ho_0⟩)) (keyO (σO ⟨o + 1, ho_1⟩)) :=
      hσO ⟨o, ho_0⟩ ⟨o + 1, ho_1⟩ hle
    have hrow_eq : ∀ q (hq : q < w₂.n' - w₂.r₀), rowO w₂ q = rowO w₁ (σO ⟨q, hq⟩).1 := by
      intro q hq
      unfold rowO
      change List.map _ (List.range (w₁.r₀ - 2)) = List.map _ (List.range (w₁.r₀ - 2))
      apply List.map_congr_left
      intro s hs
      have hslt : s < w₁.r₀ - 2 := List.mem_range.mp hs
      have h2s : 2 + s < w₂.n' := by have := w₂.hr₀_le_n'; omega
      have hrq : w₂.r₀ + q < w₂.n' := by omega
      have hqo : (σO ⟨q, hq⟩).1 < w₁.n' - w₁.r₀ := (σO ⟨q, hq⟩).isLt
      have hrqo : w₁.r₀ + (σO ⟨q, hq⟩).1 < w₁.n' := by omega
      have hφ2s : φ₂ ⟨2 + s, h2s⟩ = ⟨2 + s, h2s⟩ :=
        Fin.ext (by
          have h := liftBlockPerm_S (hr₀_ge := w.hr₀_ge) (hr₀_le := w.hr₀_le_n')
            (σS := Equiv.refl _) (σO := σO) hslt
          simpa using congrArg Fin.val h)
      have hφ2o : φ₂ ⟨w₂.r₀ + q, hrq⟩ = ⟨w₁.r₀ + (σO ⟨q, hq⟩).1, hrqo⟩ :=
        liftBlockPerm_O (hr₀_ge := w.hr₀_ge) (hr₀_le := w.hr₀_le_n')
          (σS := Equiv.refl _) (σO := σO) hq
      have hadj : w₂.G'.Adj ⟨2 + s, h2s⟩ ⟨w₂.r₀ + q, hrq⟩ ↔
          w₁.G'.Adj ⟨2 + s, h2s⟩ ⟨w₁.r₀ + (σO ⟨q, hq⟩).1, hrqo⟩ := by
        dsimp only [w₂, transportWitness]
        rw [SimpleGraph.comap_adj]
        exact iff_of_eq (congrArg₂ w₁.G'.Adj hφ2s hφ2o)
      rw [dif_pos ⟨h2s, hrq⟩, dif_pos ⟨h2s, hrqo⟩]
      simp only [hadj]
    rw [hrow_eq o (by omega), hrow_eq (o + 1) ho]
    exact hge
  have hP₁ : P w₁.G' := hP_comap φ₁.symm hPw
  have hP₂ : P w₂.G' := hP_comap φ₂.symm hP₁
  exact ⟨{ toReducedWitness := w₂, hsorted_S := hS_ok, hsorted_O := hO_ok }, rfl, rfl, hP₂⟩

private lemma cpairs_nodup (n r₀ : ℕ) : (cpairs n r₀).Nodup := by
  unfold cpairs
  have hgen : ∀ l : List ℕ, l.Nodup →
      ((l.flatMap fun u => (List.range (n - (u + 1))).map fun d => (u, u + 1 + d))).Nodup := by
    intro l hl
    induction l with
    | nil => simp
    | cons u rest ih =>
      rw [List.nodup_cons] at hl
      simp only [List.flatMap_cons]
      rw [List.nodup_append]
      refine ⟨?_, ih hl.2, ?_⟩
      · exact List.Nodup.map (fun _ _ h => by injection h with _ h2; omega) List.nodup_range
      · intro a ha b hb hab
        simp only [List.mem_map, List.mem_range] at ha
        simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hb
        rcases ha with ⟨d₁, _, rfl⟩
        rcases hb with ⟨u', hu', d₂, _, hbe⟩
        subst hab
        injection hbe with hu_eq _
        exact hl.1 (hu_eq ▸ hu')
  exact hgen (List.range r₀) List.nodup_range

private lemma countTrue_map_filter_eq {α : Type} [DecidableEq α] (l : List α) (f : α → Lit)
    (a : Nat → Bool) (hl : l.Nodup) :
    countTrue a (l.map f) = ((l.filter fun x => evalLit a (f x)).toFinset).card := by
  induction l with
  | nil => simp [countTrue]
  | cons x rest ih =>
    rw [List.nodup_cons] at hl
    simp only [List.map_cons, countTrue_cons, List.filter_cons]
    by_cases hx : evalLit a (f x) = true
    · have hnotin : x ∉ rest.filter (fun x => evalLit a (f x)) := fun h =>
        hl.1 (List.mem_filter.mp h).1
      simp only [hx, ↓reduceIte, List.toFinset_cons, Finset.card_insert_of_notMem
        (List.mem_toFinset.not.mpr hnotin), ih hl.2]
      omega
    · simp only [hx, Bool.false_eq_true, ↓reduceIte, ih hl.2, Nat.zero_add]

private lemma sorted_witness_core_sat {Δ T : ℕ} (sw : SortedWitness Δ T) :
    evalCNF (baseAssign sw.toReducedWitness) (coreClauses sw.n' sw.r₀) = true := by
  let w := sw.toReducedWitness
  change evalCNF (baseAssign w) (coreClauses w.n' w.r₀) = true
  have h0_lt : 0 < w.n' := by have := w.hr₀_ge; have := w.hr₀_le_n'; omega
  have h1_lt : 1 < w.n' := by have := w.hr₀_ge; have := w.hr₀_le_n'; omega
  apply evalCNF_iff.mpr
  intro c hc
  simp only [coreClauses, List.mem_append] at hc
  rcases hc with (((((((h01 | hR0) | hOut) | hCE) | hSO) | hSV) | hStr) | hSB1)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h01
    rcases h01 with rfl | rfl
    · refine evalClause_iff.mpr ⟨eLit w.n' 0 1, by simp, ?_⟩
      rw [evalLit_baseAssign_eLit w h0_lt h1_lt]
      exact decide_eq_true ((w.G'.mem_edgeSet).mp (w.hclique.subset_edges _ w.hseed_mem))
    · refine evalClause_iff.mpr ⟨cLit w.n' 0 1, by simp, ?_⟩
      rw [evalLit_baseAssign_cLit w h0_lt h1_lt]
      exact decide_eq_true w.hseed_mem
  · simp only [List.mem_map, List.mem_range] at hR0
    rcases hR0 with ⟨s, hs, rfl⟩
    have hslt : 2 + s < w.n' := by have := w.hr₀_le_n'; omega
    apply evalClause_iff.mpr
    rcases w.hR₀_in ⟨2 + s, hslt⟩ (by dsimp only; omega) (by dsimp only; omega) with h0 | h1
    · exact ⟨eLit w.n' 0 (2 + s), by simp, by rw [evalLit_baseAssign_eLit w h0_lt hslt]; exact decide_eq_true h0⟩
    · exact ⟨eLit w.n' 1 (2 + s), by simp, by rw [evalLit_baseAssign_eLit w h1_lt hslt]; exact decide_eq_true h1⟩
  · simp only [List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hOut
    rcases hOut with ⟨o, ho, hc2⟩
    have holt : w.r₀ + o < w.n' := by omega
    have hno := w.hR₀_out ⟨w.r₀ + o, holt⟩ (by dsimp only; omega)
    rcases hc2 with rfl | rfl
    · refine evalClause_iff.mpr ⟨-eLit w.n' 0 (w.r₀ + o), by simp, ?_⟩
      rw [evalLit_baseAssign_neg_eLit w h0_lt holt]; simp [hno.1]
    · refine evalClause_iff.mpr ⟨-eLit w.n' 1 (w.r₀ + o), by simp, ?_⟩
      rw [evalLit_baseAssign_neg_eLit w h1_lt holt]; simp [hno.2]
  · simp only [List.mem_map] at hCE
    rcases hCE with ⟨⟨u, v⟩, hcp, rfl⟩
    obtain ⟨hu, _, hv⟩ := mem_cpairs hcp
    have hult : u < w.n' := by have := w.hr₀_le_n'; omega
    apply evalClause_iff.mpr
    by_cases hmem : s(⟨u, hult⟩, ⟨v, hv⟩) ∈ w.C'
    · refine ⟨eLit w.n' u v, by simp, ?_⟩
      rw [evalLit_baseAssign_eLit w hult hv]
      exact decide_eq_true ((w.G'.mem_edgeSet).mp (w.hclique.subset_edges _ hmem))
    · refine ⟨-cLit w.n' u v, by simp, ?_⟩
      rw [evalLit_baseAssign_neg_cLit w hult hv]
      simp [hmem]
  · simp only [List.mem_map, List.mem_range] at hSO
    rcases hSO with ⟨o, ho, rfl⟩
    have holt : w.r₀ + o < w.n' := by omega
    rcases w.houtside_to_S ⟨w.r₀ + o, holt⟩ (by dsimp only; omega) with ⟨s, hs2, hsr0, hso⟩
    apply evalClause_iff.mpr
    refine ⟨cLit w.n' (2 + (s.1 - 2)) (w.r₀ + o),
      List.mem_map.mpr ⟨s.1 - 2, List.mem_range.mpr (by omega), rfl⟩, ?_⟩
    rw [evalLit_baseAssign_cLit w (by have := w.hr₀_le_n'; omega) holt]
    have hs_eq : (⟨2 + (s.1 - 2), by have := w.hr₀_le_n'; omega⟩ : Fin w.n') = s :=
      Fin.ext (by dsimp only; omega)
    rw [hs_eq]
    exact decide_eq_true hso
  · simp only [List.mem_map, List.mem_range] at hSV
    rcases hSV with ⟨s, hs, rfl⟩
    have hslt : 2 + s < w.n' := by have := w.hr₀_le_n'; omega
    rcases w.hvertex_min ⟨2 + s, hslt⟩ with ⟨e, heC, hme⟩
    obtain ⟨x, y, rfl⟩ := sym2_exists_pair e
    have hadj : w.G'.Adj x y := (w.G'.mem_edgeSet).mp (w.hclique.subset_edges _ heC)
    have hxy : x ≠ y := w.G'.ne_of_adj hadj
    simp only [Sym2.mem_iff] at hme
    have hex : ∃ wv : Fin w.n', wv.1 ≠ 2 + s ∧ s(⟨2 + s, hslt⟩, wv) ∈ w.C' := by
      rcases hme with hxs | hys
      · have hxval : 2 + s = x.1 := by have := congrArg Fin.val hxs; dsimp only at this; exact this
        refine ⟨y, fun h => hxy (Fin.ext (hxval.symm.trans h.symm)), ?_⟩
        rw [← hxs] at heC; exact heC
      · have hyval : 2 + s = y.1 := by have := congrArg Fin.val hys; dsimp only at this; exact this
        refine ⟨x, fun h => hxy (Fin.ext (h.trans hyval)), ?_⟩
        rw [← hys, Sym2.eq_swap] at heC; exact heC
    rcases hex with ⟨wv, hwne, hwc⟩
    apply evalClause_iff.mpr
    refine ⟨cLit w.n' (2 + s) wv.1, List.mem_map.mpr ⟨wv.1,
      List.mem_filter.mpr ⟨List.mem_range.mpr wv.isLt, by simp [hwne]⟩, rfl⟩, ?_⟩
    rw [evalLit_baseAssign_cLit w hslt wv.isLt]
    exact decide_eq_true hwc
  · simp only [List.mem_filterMap] at hStr
    rcases hStr with ⟨⟨⟨a, b⟩, ⟨x, y⟩⟩, hp, hopt⟩
    obtain ⟨hcp1, hcp2⟩ := mem_orderedPairs hp
    obtain ⟨ha, _, hb⟩ := mem_cpairs hcp1
    obtain ⟨hx, _, hy⟩ := mem_cpairs hcp2
    have halt : a < w.n' := by have := w.hr₀_le_n'; omega
    have hxlt : x < w.n' := by have := w.hr₀_le_n'; omega
    split at hopt
    · rename_i hdisj
      simp only [Option.some.injEq] at hopt
      subst hopt
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hdisj
      rcases hdisj with ⟨⟨⟨hax, hay⟩, hbx⟩, hby⟩
      apply evalClause_iff.mpr
      by_cases h1 : s(⟨a, halt⟩, ⟨b, hb⟩) ∈ w.C'
      · by_cases h2 : s(⟨x, hxlt⟩, ⟨y, hy⟩) ∈ w.C'
        · rcases w.hclique.pairwise_strong _ h1 _ h2 with ⟨p, q, hpC, hqC, hpq⟩
          simp only [Sym2.mem_iff] at hpC hqC
          rcases hpC with rfl | rfl <;> rcases hqC with rfl | rfl
          · rcases hpq with h | hadj
            · exact absurd (congrArg Fin.val h) hax
            · exact ⟨eLit w.n' a x, by simp, by rw [evalLit_baseAssign_eLit w halt hxlt]; exact decide_eq_true hadj⟩
          · rcases hpq with h | hadj
            · exact absurd (congrArg Fin.val h) hay
            · exact ⟨eLit w.n' a y, by simp, by rw [evalLit_baseAssign_eLit w halt hy]; exact decide_eq_true hadj⟩
          · rcases hpq with h | hadj
            · exact absurd (congrArg Fin.val h) hbx
            · exact ⟨eLit w.n' b x, by simp, by rw [evalLit_baseAssign_eLit w hb hxlt]; exact decide_eq_true hadj⟩
          · rcases hpq with h | hadj
            · exact absurd (congrArg Fin.val h) hby
            · exact ⟨eLit w.n' b y, by simp, by rw [evalLit_baseAssign_eLit w hb hy]; exact decide_eq_true hadj⟩
        · exact ⟨-cLit w.n' x y, by simp, by rw [evalLit_baseAssign_neg_cLit w hxlt hy]; simp [h2]⟩
      · exact ⟨-cLit w.n' a b, by simp, by rw [evalLit_baseAssign_neg_cLit w halt hb]; simp [h1]⟩
    · contradiction
  · simp only [List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hSB1
    rcases hSB1 with ⟨s, hs, hc2⟩
    have hslt : 2 + s < w.n' := by have := w.hr₀_le_n'; omega
    have hs1lt : 3 + s < w.n' := by have := w.hr₀_le_n'; omega
    have hsb := sw.hsorted_S s (by change s + 1 < w.r₀ - 2; omega)
    have hsb' : (w.G'.Adj ⟨0, h0_lt⟩ ⟨3 + s, hs1lt⟩ → w.G'.Adj ⟨0, h0_lt⟩ ⟨2 + s, hslt⟩) ∧
        (w.G'.Adj ⟨0, h0_lt⟩ ⟨2 + s, hslt⟩ → w.G'.Adj ⟨0, h0_lt⟩ ⟨3 + s, hs1lt⟩ →
         w.G'.Adj ⟨1, h1_lt⟩ ⟨3 + s, hs1lt⟩ → w.G'.Adj ⟨1, h1_lt⟩ ⟨2 + s, hslt⟩) := by
      change (w.G'.Adj ⟨0, _⟩ ⟨2 + (s + 1), _⟩ → w.G'.Adj ⟨0, _⟩ ⟨2 + s, _⟩) ∧
        (w.G'.Adj ⟨0, _⟩ ⟨2 + s, _⟩ → w.G'.Adj ⟨0, _⟩ ⟨2 + (s + 1), _⟩ →
         w.G'.Adj ⟨1, _⟩ ⟨2 + (s + 1), _⟩ → w.G'.Adj ⟨1, _⟩ ⟨2 + s, _⟩) at hsb
      have heq_idx : (⟨2 + (s + 1), by have := w.hr₀_le_n'; omega⟩ : Fin w.n') = ⟨3 + s, hs1lt⟩ :=
        Fin.ext (by dsimp only; omega)
      simpa only [heq_idx] using hsb
    apply evalClause_iff.mpr
    rcases hc2 with rfl | rfl
    · by_cases ha : w.G'.Adj ⟨0, h0_lt⟩ ⟨3 + s, hs1lt⟩
      · exact ⟨eLit w.n' 0 (2 + s), by simp, by
          rw [evalLit_baseAssign_eLit w h0_lt hslt]; exact decide_eq_true (hsb'.1 ha)⟩
      · exact ⟨-eLit w.n' 0 (3 + s), by simp, by
          rw [evalLit_baseAssign_neg_eLit w h0_lt hs1lt]; simp [ha]⟩
    · by_cases ha : w.G'.Adj ⟨0, h0_lt⟩ ⟨2 + s, hslt⟩
      · by_cases hb : w.G'.Adj ⟨0, h0_lt⟩ ⟨3 + s, hs1lt⟩
        · by_cases hc_adj : w.G'.Adj ⟨1, h1_lt⟩ ⟨3 + s, hs1lt⟩
          · exact ⟨eLit w.n' 1 (2 + s), by simp, by
              rw [evalLit_baseAssign_eLit w h1_lt hslt]; exact decide_eq_true (hsb'.2 ha hb hc_adj)⟩
          · exact ⟨-eLit w.n' 1 (3 + s), by simp, by
              rw [evalLit_baseAssign_neg_eLit w h1_lt hs1lt]; simp [hc_adj]⟩
        · exact ⟨-eLit w.n' 0 (3 + s), by simp, by
            rw [evalLit_baseAssign_neg_eLit w h0_lt hs1lt]; simp [hb]⟩
      · exact ⟨-eLit w.n' 0 (2 + s), by simp, by
          rw [evalLit_baseAssign_neg_eLit w h0_lt hslt]; simp [ha]⟩

theorem sorted_witness_sat_cnfGen_base {Δ T : ℕ} (sw : SortedWitness Δ T)
    (hr₀_ge3 : 3 ≤ sw.r₀) (hT_cp : T ≤ (cpairs sw.n' sw.r₀).length) :
    ∃ σ : ℕ → Bool,
      (∀ v < baseTop sw.n', σ v = baseAssign sw.toReducedWitness v) ∧
      evalCNF σ (cnfGen sw.n' sw.r₀ Δ T).1 = true := by
  let w := sw.toReducedWitness
  have hr₀_ge3' : 3 ≤ w.r₀ := hr₀_ge3
  have hT_cp' : T ≤ (cpairs w.n' w.r₀).length := hT_cp
  change ∃ σ : ℕ → Bool,
    (∀ v < baseTop w.n', σ v = baseAssign w v) ∧
    evalCNF σ (cnfGen w.n' w.r₀ Δ T).1 = true
  let a0 := baseAssign w
  have hb_pos : 0 < baseTop w.n' := by unfold baseTop; omega
  let b1 := chainBlocks (List.range w.n') (fun u top => atMostSeq (degLits w.n' w.r₀ u) Δ top) (baseTop w.n')
  let b2 := atLeastSeq ((cpairs w.n' w.r₀).map fun (u, v) => cLit w.n' u v) T b1.2
  let b3 := chainBlocks (List.range (w.n' - w.r₀ - 1))
    (fun o top =>
      lexGeEnc
        ((List.range (w.r₀ - 2)).map fun s => eLit w.n' (2 + s) (w.r₀ + o))
        ((List.range (w.r₀ - 2)).map fun s => eLit w.n' (2 + s) (w.r₀ + o + 1))
        top)
    b2.2
  have hb1_ge : baseTop w.n' ≤ b1.2 := chainBlocks_top_le _ _ (fun _ _ => atMostSeq_top_le _ _ _) _
  have hb2_ge : b1.2 ≤ b2.2 := atLeastSeq_top_le _ _ _
  have hb3_ge : b2.2 ≤ b3.2 := chainBlocks_top_le _ _ (fun _ _ => lexGeEnc_top_le _ _ _) _
  have hb1_step := chainBlocks_ext (List.range w.n')
    (fun u top => atMostSeq (degLits w.n' w.r₀ u) Δ top) (baseTop w.n') a0
    (fun _ _ => atMostSeq_top_le _ _ _)
    (fun u hu top ht => atMostSeq_valid (by omega) (degLits_valid (List.mem_range.mp hu) ht))
    (fun u hu top a ht hag0 => by
      have hu_lt : u < w.n' := List.mem_range.mp hu
      have hcnt : countTrue a (degLits w.n' w.r₀ u) ≤ Δ := by
        rw [countTrue_eq_of_agree (degLits_valid hu_lt (Nat.le_refl _)) hag0]
        let vs := (List.range w.n').filter fun v =>
          v != u && !((u < 2 && w.r₀ ≤ v) || (v < 2 && w.r₀ ≤ u))
        have hnodup : vs.Nodup := List.Nodup.filter _ List.nodup_range
        change countTrue a0 (vs.map fun v => eLit w.n' u v) ≤ Δ
        rw [countTrue_map_filter_eq vs (fun v => eLit w.n' u v) a0 hnodup]
        have hsub : (vs.filter fun v => evalLit a0 (eLit w.n' u v)).toFinset ⊆
            (w.G'.neighborFinset ⟨u, hu_lt⟩).image Fin.val := by
          intro v hv
          rw [List.mem_toFinset, List.mem_filter] at hv
          have hv_lt : v < w.n' := List.mem_range.mp (List.mem_filter.mp hv.1).1
          have hadj : w.G'.Adj ⟨u, hu_lt⟩ ⟨v, hv_lt⟩ := by
            have := hv.2
            rw [evalLit_baseAssign_eLit w hu_lt hv_lt, decide_eq_true_eq] at this
            exact this
          exact Finset.mem_image.mpr ⟨⟨v, hv_lt⟩, (w.G'.mem_neighborFinset _ _).mpr hadj, rfl⟩
        have hle := (Finset.card_le_card hsub).trans Finset.card_image_le
        rw [w.G'.card_neighborFinset_eq_degree] at hle
        exact hle.trans (w.hmaxDeg ⟨u, hu_lt⟩)
      exact atMostSeq_ext (by omega) (degLits_valid hu_lt ht) hcnt)
    (baseTop w.n') a0 (Nat.le_refl _) (fun _ _ => rfl)
  obtain ⟨σ₁, hσ₁_ag, hσ₁_sat⟩ := hb1_step
  have hb2_step : ∃ σ₂ : ℕ → Bool, (∀ v < b1.2, σ₂ v = σ₁ v) ∧ evalCNF σ₂ b2.1 = true := by
    have hcl_valid : ∀ l ∈ (cpairs w.n' w.r₀).map fun (u, v) => cLit w.n' u v, ValidLitLt b1.2 l := by
      intro l hl
      simp only [List.mem_map] at hl
      rcases hl with ⟨⟨u, v⟩, hcp, rfl⟩
      obtain ⟨hu, _, hv⟩ := mem_cpairs hcp
      exact cLit_valid w.n' u v b1.2 (by omega) hv hb1_ge
    have hcnt : T ≤ countTrue σ₁ ((cpairs w.n' w.r₀).map fun (u, v) => cLit w.n' u v) := by
      have hag_bt : ∀ v < baseTop w.n', σ₁ v = a0 v := fun v hv => hσ₁_ag v hv
      have hvalid_bt : ∀ l ∈ (cpairs w.n' w.r₀).map fun (u, v) => cLit w.n' u v,
          ValidLitLt (baseTop w.n') l := by
        intro l hl
        simp only [List.mem_map] at hl
        rcases hl with ⟨⟨u, v⟩, hcp, rfl⟩
        obtain ⟨hu, _, hv⟩ := mem_cpairs hcp
        exact cLit_valid w.n' u v (baseTop w.n') (by omega) hv (Nat.le_refl _)
      rw [countTrue_eq_of_agree hvalid_bt hag_bt]
      have hmap_eq : (cpairs w.n' w.r₀).map (fun p => cLit w.n' p.1 p.2) =
          (cpairs w.n' w.r₀).map fun (u, v) => cLit w.n' u v := rfl
      rw [← hmap_eq, countTrue_map_filter_eq (cpairs w.n' w.r₀)
          (fun p => cLit w.n' p.1 p.2) a0 (cpairs_nodup w.n' w.r₀)]
      have h0_lt : 0 < w.n' := by have := w.hr₀_ge; have := w.hr₀_le_n'; omega
      let F := ((cpairs w.n' w.r₀).filter fun p => evalLit a0 (cLit w.n' p.1 p.2)).toFinset
      let toEdge : ℕ × ℕ → Sym2 (Fin w.n') := fun p =>
        if h : p.1 < w.n' ∧ p.2 < w.n' then s(⟨p.1, h.1⟩, ⟨p.2, h.2⟩)
        else s(⟨0, h0_lt⟩, ⟨0, h0_lt⟩)
      have hC_sub : w.C' ⊆ F.image toEdge := by
        intro e he
        obtain ⟨x, y, rfl⟩ := sym2_exists_pair e
        have hadj : w.G'.Adj x y := (w.G'.mem_edgeSet).mp (w.hclique.subset_edges _ he)
        have hxy : x.1 ≠ y.1 := fun h => w.G'.ne_of_adj hadj (Fin.ext h)
        rcases w.hall_meet_R₀ _ he with ⟨z, hz_mem, hz_lt⟩
        simp only [Sym2.mem_iff] at hz_mem
        rcases Nat.lt_trichotomy x.1 y.1 with hlt | heq | hgt
        · have hx_lt : x.1 < w.r₀ := by
            rcases hz_mem with rfl | rfl <;> omega
          have hcp : (x.1, y.1) ∈ cpairs w.n' w.r₀ :=
            mem_cpairs_iff.mpr ⟨hx_lt, hlt, y.isLt⟩
          have heval : evalLit a0 (cLit w.n' x.1 y.1) = true := by
            rw [evalLit_baseAssign_cLit w x.isLt y.isLt]
            exact decide_eq_true he
          have hmemF : (x.1, y.1) ∈ F :=
            List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hcp, heval⟩)
          refine Finset.mem_image.mpr ⟨(x.1, y.1), hmemF, ?_⟩
          simp [toEdge, x.isLt, y.isLt]
        · exact absurd heq hxy
        · have hy_lt : y.1 < w.r₀ := by
            rcases hz_mem with rfl | rfl <;> omega
          have hcp : (y.1, x.1) ∈ cpairs w.n' w.r₀ :=
            mem_cpairs_iff.mpr ⟨hy_lt, hgt, x.isLt⟩
          have heval : evalLit a0 (cLit w.n' y.1 x.1) = true := by
            rw [evalLit_baseAssign_cLit w y.isLt x.isLt, Sym2.eq_swap]
            exact decide_eq_true he
          have hmemF : (y.1, x.1) ∈ F :=
            List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hcp, heval⟩)
          refine Finset.mem_image.mpr ⟨(y.1, x.1), hmemF, ?_⟩
          simp [toEdge, x.isLt, y.isLt, Sym2.eq_swap]
      have hcard_le : w.C'.card ≤ F.card :=
        (Finset.card_le_card hC_sub).trans Finset.card_image_le
      change T ≤ F.card
      exact w.hclique.card_ge.trans hcard_le
    exact atLeastSeq_ext (by omega) hcl_valid hcnt
  obtain ⟨σ₂, hσ₂_ag, hσ₂_sat⟩ := hb2_step
  have hσ₂_ag_bt : ∀ v < baseTop w.n', σ₂ v = a0 v := fun v hv =>
    (hσ₂_ag v (Nat.lt_of_lt_of_le hv hb1_ge)).trans (hσ₁_ag v hv)
  have hO_row_valid : ∀ o ∈ List.range (w.n' - w.r₀ - 1), ∀ top, b2.2 ≤ top →
      (∀ l ∈ (List.range (w.r₀ - 2)).map (fun s => eLit w.n' (2 + s) (w.r₀ + o)), ValidLitLt top l) ∧
      (∀ l ∈ (List.range (w.r₀ - 2)).map (fun s => eLit w.n' (2 + s) (w.r₀ + o + 1)), ValidLitLt top l) := by
    intro o ho top htop
    have ho_lt : o < w.n' - w.r₀ - 1 := List.mem_range.mp ho
    have ht : baseTop w.n' ≤ top := hb1_ge.trans (hb2_ge.trans htop)
    constructor <;>
    · intro l hl
      simp only [List.mem_map, List.mem_range] at hl
      rcases hl with ⟨s, hs, rfl⟩
      exact eLit_valid w.n' _ _ top (by have := w.hr₀_le_n'; omega) (by omega) ht
  have hb3_step := chainBlocks_ext (List.range (w.n' - w.r₀ - 1))
    (fun o top =>
      lexGeEnc
        ((List.range (w.r₀ - 2)).map fun s => eLit w.n' (2 + s) (w.r₀ + o))
        ((List.range (w.r₀ - 2)).map fun s => eLit w.n' (2 + s) (w.r₀ + o + 1))
        top)
    b2.2 σ₂
    (fun _ _ => lexGeEnc_top_le _ _ _)
    (fun o ho top htop =>
      have hv := hO_row_valid o ho top htop
      lexGeEnc_valid (by omega) (by simp) hv.1 hv.2)
    (fun o ho top a htop hag0 => by
      have ho_lt : o < w.n' - w.r₀ - 1 := List.mem_range.mp ho
      have hv := hO_row_valid o ho top htop
      have hv_bt : (∀ l ∈ (List.range (w.r₀ - 2)).map (fun s => eLit w.n' (2 + s) (w.r₀ + o)),
          ValidLitLt (baseTop w.n') l) ∧
          (∀ l ∈ (List.range (w.r₀ - 2)).map (fun s => eLit w.n' (2 + s) (w.r₀ + o + 1)),
          ValidLitLt (baseTop w.n') l) := by
        constructor <;>
        · intro l hl
          simp only [List.mem_map, List.mem_range] at hl
          rcases hl with ⟨s, hs, rfl⟩
          exact eLit_valid w.n' _ _ (baseTop w.n') (by have := w.hr₀_le_n'; omega) (by omega)
            (Nat.le_refl _)
      have hlex_a0 : lexGeBool a0
          ((List.range (w.r₀ - 2)).map fun s => eLit w.n' (2 + s) (w.r₀ + o))
          ((List.range (w.r₀ - 2)).map fun s => eLit w.n' (2 + s) (w.r₀ + o + 1)) = true := by
        have hr1 : ((List.range (w.r₀ - 2)).map fun s => eLit w.n' (2 + s) (w.r₀ + o + 1)) =
            ((List.range (w.r₀ - 2)).map fun s => eLit w.n' (2 + s) (w.r₀ + (o + 1))) := by
          refine List.map_congr_left fun s _ => ?_
          rw [Nat.add_assoc]
        rw [hr1, lexGeBool_baseAssign_eq_rowO w (by omega) (by omega)]
        exact sw.hsorted_O o (by change o + 1 < w.n' - w.r₀; omega)
      have hlex_a : lexGeBool a
          ((List.range (w.r₀ - 2)).map fun s => eLit w.n' (2 + s) (w.r₀ + o))
          ((List.range (w.r₀ - 2)).map fun s => eLit w.n' (2 + s) (w.r₀ + o + 1)) = true := by
        rw [lexGeBool_eq_of_agree hv_bt.1 hv_bt.2 (fun v hv =>
          (hag0 v (Nat.lt_of_lt_of_le hv (hb1_ge.trans hb2_ge))).trans (hσ₂_ag_bt v hv)), hlex_a0]
      exact lexGeEnc_ext (by omega) (by simp) hv.1 hv.2 hlex_a)
    b2.2 σ₂ (Nat.le_refl _) (fun _ _ => rfl)
  obtain ⟨σ₃, hσ₃_ag, hσ₃_sat⟩ := hb3_step
  have hσ₃_ag_b1 : ∀ v < b1.2, σ₃ v = σ₁ v := fun v hv =>
    (hσ₃_ag v (Nat.lt_of_lt_of_le hv hb2_ge)).trans (hσ₂_ag v hv)
  have hσ₃_ag_bt : ∀ v < baseTop w.n', σ₃ v = a0 v := fun v hv =>
    (hσ₃_ag_b1 v (Nat.lt_of_lt_of_le hv hb1_ge)).trans (hσ₁_ag v hv)
  have hb1_valid : ValidCNFLt b1.2 b1.1 :=
    chainBlocks_valid (List.range w.n') (fun u top => atMostSeq (degLits w.n' w.r₀ u) Δ top)
      (fun _ _ => atMostSeq_top_le _ _ _)
      (fun u hu top ht => atMostSeq_valid (by omega) (degLits_valid (List.mem_range.mp hu) ht))
      (Nat.le_refl _)
  have hb2_valid : ValidCNFLt b2.2 b2.1 := by
    have hcl_valid : ∀ l ∈ (cpairs w.n' w.r₀).map fun (u, v) => cLit w.n' u v, ValidLitLt b1.2 l := by
      intro l hl
      simp only [List.mem_map] at hl
      rcases hl with ⟨⟨u, v⟩, hcp, rfl⟩
      obtain ⟨hu, _, hv⟩ := mem_cpairs hcp
      exact cLit_valid w.n' u v b1.2 (by omega) hv hb1_ge
    have hT_map : T ≤ ((cpairs w.n' w.r₀).map fun (u, v) => cLit w.n' u v).length := by
      simpa using hT_cp'
    exact atLeastSeq_valid (by omega) hT_map hcl_valid
  have hc0_valid : ValidCNFLt (baseTop w.n') (coreClauses w.n' w.r₀) :=
    coreClauses_valid hr₀_ge3' w.hr₀_le_n' (Nat.le_refl _)
  refine ⟨σ₃, hσ₃_ag_bt, ?_⟩
  unfold cnfGen
  dsimp only
  change evalCNF σ₃ (coreClauses w.n' w.r₀ ++ b1.1 ++ b2.1 ++ b3.1) = true
  rw [evalCNF_append, evalCNF_append, evalCNF_append]
  have hc0_sat : evalCNF σ₃ (coreClauses w.n' w.r₀) = true := by
    rw [evalCNF_eq_of_agree hc0_valid hσ₃_ag_bt]
    exact sorted_witness_core_sat sw
  have hb1_sat : evalCNF σ₃ b1.1 = true := by
    rw [evalCNF_eq_of_agree hb1_valid hσ₃_ag_b1]
    exact hσ₁_sat
  have hb2_sat : evalCNF σ₃ b2.1 = true := by
    rw [evalCNF_eq_of_agree hb2_valid hσ₃_ag]
    exact hσ₂_sat
  rw [hc0_sat, hb1_sat, hb2_sat, hσ₃_sat]
  rfl

end

end D6
