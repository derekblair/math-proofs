import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.GroupTheory.OrderOfElement
import MathProofs.ErdosGyarfas.LinearC3.WalkKernel

/-!
# Shared `𝔽_p` row-table kernel (`FpKernel`)

Pure `Nat`-modulo-`p` reduced row-echelon table verifier shared by all three
finite-characteristic certificate kernels:
- `QuadraticKernel` (`p ∈ {2, 5}`, side 0)
- `TripleKernel` (`p ∈ {7, 13, 19, 31}`, all 3 eigenspace blocks)
- `Jordan3Kernel` (`p = 3`, single `3r`-coordinate Jordan-3 block via `restrictMod3`)
-/

namespace EGLinearC3

/-! ## Computable `𝔽_p` vector and row-table primitives -/

abbrev FpRow := Option (List ℕ)

def getFp (l : List ℕ) (i : ℕ) : ℕ := l.getD i 0

def addAtFp (p : ℕ) : List ℕ → ℕ → ℕ → List ℕ
  | [], _, _ => []
  | x :: xs, 0, v => ((x + v) % p) :: xs
  | x :: xs, n + 1, v => x :: addAtFp p xs n v

def subVecFp (p r : ℕ) (a b : List ℕ) : List ℕ :=
  (List.range r).map (fun j => (getFp a j + (p - 1) * getFp b j) % p)

def unitFpVec (r k : ℕ) : List ℕ :=
  (List.range r).map (fun j => if j == k then 1 else 0)

def initFpRows (r : ℕ) : List FpRow := List.replicate r none

def initFpRowsPinned (r q : ℕ) : List FpRow :=
  match BaseKind.firstNonzeroDigit r q with
  | none => List.replicate r none
  | some k => (List.range r).map (fun i => if i == k then some (unitFpVec r k) else none)

def fpCountPivots {α : Type*} : List (Option α) → ℕ
  | [] => 0
  | none :: rest => fpCountPivots rest
  | some _ :: rest => fpCountPivots rest + 1

def validFpRows (r : ℕ) (rows : List FpRow) : Bool :=
  rows.length == r &&
  allLt r (fun i =>
    match rows.getD i none with
    | none => true
    | some cs =>
        cs.length == r && getFp cs i == 1 &&
        allLt r (fun j =>
          if j == i then true
          else match rows.getD j none with
               | none => true
               | some _ => getFp cs j == 0))

def reduceFpEntry (p r : ℕ) (rows : List FpRow) (v : List ℕ) (j : ℕ) : ℕ :=
  match rows.getD j none with
  | some _ => 0
  | none =>
      let rec go : ℕ → ℕ → ℕ
        | 0, acc => acc
        | i + 1, acc =>
            match rows.getD i none with
            | none => go i acc
            | some ri => go i (acc + getFp v i * getFp ri j)
      (getFp v j + (p - 1) * go r 0) % p

def reduceFp (p r : ℕ) (rows : List FpRow) (v : List ℕ) : List ℕ :=
  (List.range r).map (reduceFpEntry p r rows v)

def firstNonzeroFp (r : ℕ) (v : List ℕ) : Option ℕ :=
  (List.range r).find? (fun i => getFp v i != 0)

/-- Verify a collision transition on an `𝔽_p` row table.
Returns `0` (invalid), `1` (unchanged), or `2` (strictly gained one pivot). -/
def checkFpStep (p r : ℕ) (rows : List FpRow) (d : List ℕ) (rows' : List FpRow) : ℕ :=
  let red := reduceFp p r rows d
  match firstNonzeroFp r red with
  | none => if rows == rows' then 1 else 0
  | some piv =>
      match rows.getD piv none, rows'.getD piv none with
      | none, some rNew =>
          let u := getFp red piv
          if Nat.blt 0 u && Nat.blt u p then
            let okNew := allLt r (fun j => (u * getFp rNew j) % p == getFp red j)
            let okOld := allLt r (fun i =>
              if i == piv then true
              else match rows.getD i none, rows'.getD i none with
                   | none, none => true
                   | some ri, some ri' =>
                       let c := getFp ri piv
                       allLt r (fun j => (getFp ri' j + c * getFp rNew j) % p == getFp ri j % p)
                   | _, _ => false)
            if okNew && okOld then 2 else 0
          else 0
      | _, _ => 0

/-- Direct canonical row-echelon restriction over `𝔽_3` (where `u⁻¹ = u` for `u ∈ {1, 2}`). -/
def restrictMod3 (r : ℕ) (rows : List FpRow) (v : List ℕ) : List FpRow :=
  let red := reduceFp 3 r rows v
  match firstNonzeroFp r red with
  | none => rows
  | some piv =>
      let u := getFp red piv
      let rNew := (List.range r).map (fun j => (u * getFp red j) % 3)
      (List.range r).map (fun i =>
        if i == piv then some rNew
        else match rows.getD i none with
             | none => none
             | some ri =>
                 let c := getFp ri piv
                 some ((List.range r).map (fun j => (getFp ri j + 2 * (c * getFp rNew j)) % 3)))

/-! ## Semantic evaluation and soundness proofs -/

section Soundness

def evalFp {r : ℕ} {A : Type*} [AddCommGroup A] (cs : List ℕ) (x : Fin r → A) : A :=
  ∑ j : Fin r, (getFp cs j.val) • x j

def SatFpRows {r : ℕ} {A : Type*} [AddCommGroup A] (rows : List FpRow) (x : Fin r → A) : Prop :=
  ∀ i : Fin r, ∀ cs, rows.getD i.val none = some cs → evalFp cs x = 0

private theorem getD_eq_getElem_of_lt' {α : Type*} (l : List α) (d : α) (i : ℕ) (hi : i < l.length) :
    l.getD i d = l[i] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

theorem getD_map_range_fp {α : Type*} (r : ℕ) (f : ℕ → α) (d : α) (j : ℕ) (hj : j < r) :
    ((List.range r).map f).getD j d = f j := by
  have hlen : j < ((List.range r).map f).length := by simp [hj]
  rw [getD_eq_getElem_of_lt' _ _ _ hlen]
  simp [List.getElem_map, List.getElem_range]

theorem getFp_addAtFp (p : ℕ) (l : List ℕ) (idx v j : ℕ) (hidx : idx < l.length) :
    getFp (addAtFp p l idx v) j = if j = idx then (getFp l j + v) % p else getFp l j := by
  induction l generalizing idx j with
  | nil => simp at hidx
  | cons x xs ih =>
    cases idx with
    | zero =>
      cases j with
      | zero => simp [addAtFp, getFp]
      | succ j => simp [addAtFp, getFp]
    | succ idx =>
      cases j with
      | zero => simp [addAtFp, getFp]
      | succ j =>
        simp only [addAtFp, getFp, List.getD_cons_succ]
        have := ih idx j (by simpa using hidx)
        simpa [getFp] using this

theorem length_addAtFp (p : ℕ) (l : List ℕ) (idx v : ℕ) :
    (addAtFp p l idx v).length = l.length := by
  induction l generalizing idx with
  | nil => rfl
  | cons x xs ih => cases idx <;> simp [addAtFp, ih]

theorem fpCountPivots_le_length {α : Type*} (l : List (Option α)) :
    fpCountPivots l ≤ l.length := by
  induction l with
  | nil => simp [fpCountPivots]
  | cons x xs ih => cases x <;> simp [fpCountPivots] <;> omega

theorem fpCountPivots_eq_sum {α : Type*} (l : List (Option α)) :
    fpCountPivots l = ∑ i : Fin l.length, if (l.getD i.val none).isSome then 1 else 0 := by
  induction l with
  | nil => simp [fpCountPivots]
  | cons x xs ih =>
    simp only [List.length_cons]
    rw [Fin.sum_univ_succ]
    have htail : (∑ i : Fin xs.length,
        if ((x :: xs).getD i.succ.val none).isSome then 1 else 0) =
        ∑ i : Fin xs.length, if (xs.getD i.val none).isSome then 1 else 0 := rfl
    rw [htail, ← ih]
    cases x <;> simp [fpCountPivots, add_comm]

theorem nsmul_neg_of_tor {p : ℕ} (hp : 0 < p) {A : Type*} [AddCommGroup A]
    (htor : ∀ a : A, p • a = 0) (a : A) : (p - 1) • a = -a := by
  have h1 : (p - 1) • a + a = 0 := by
    calc (p - 1) • a + a = ((p - 1) + 1) • a := by rw [add_nsmul, one_smul]
      _ = p • a := by rw [Nat.sub_add_cancel hp]
      _ = 0 := htor a
  exact eq_neg_of_add_eq_zero_left h1

theorem mulInj_of_prime_tor {p : ℕ} (hp : Nat.Prime p) {A : Type*} [AddCommGroup A]
    (htor : ∀ a : A, p • a = 0) {u : ℕ} (hu0 : 0 < u) (hup : u < p) : MulInj A u := by
  have hcop : Nat.Coprime u p := by
    rw [Nat.coprime_comm]
    exact hp.coprime_iff_not_dvd.2 (Nat.not_dvd_of_pos_of_lt hu0 hup)
  intro a ha
  have hdvd_u : addOrderOf a ∣ u := addOrderOf_dvd_of_nsmul_eq_zero ha
  have hdvd_p : addOrderOf a ∣ p := addOrderOf_dvd_of_nsmul_eq_zero (htor a)
  have hdvd1 : addOrderOf a ∣ 1 := by
    rw [← hcop.gcd_eq_one]
    exact Nat.dvd_gcd hdvd_u hdvd_p
  have hord1 : addOrderOf a = 1 := Nat.eq_one_of_dvd_one hdvd1
  have hzero : 1 • a = 0 := by rw [← hord1]; exact addOrderOf_nsmul_eq_zero a
  simpa using hzero

theorem evalFp_subVecFp {p r : ℕ} (hp : 0 < p) {A : Type*} [AddCommGroup A]
    (htor : ∀ a : A, p • a = 0) (a b : List ℕ) (x : Fin r → A) :
    evalFp (subVecFp p r a b) x = evalFp a x - evalFp b x := by
  unfold evalFp subVecFp
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [getFp, getD_map_range_fp r _ 0 j.val j.isLt, nsmul_mod_eq htor, add_nsmul,
    mul_nsmul', nsmul_neg_of_tor hp htor, sub_eq_add_neg]

theorem evalFp_addAtFp {p r : ℕ} {A : Type*} [AddCommGroup A]
    (htor : ∀ a : A, p • a = 0) (l : List ℕ) (idx v : ℕ)
    (hlen : l.length = r) (hidx : idx < r) (x : Fin r → A) :
    evalFp (addAtFp p l idx v) x = evalFp l x + v • x ⟨idx, hidx⟩ := by
  unfold evalFp
  have hterm : ∀ j : Fin r,
      getFp (addAtFp p l idx v) j.val • x j =
      getFp l j.val • x j + if j = ⟨idx, hidx⟩ then v • x j else 0 := by
    intro j
    rw [getFp_addAtFp p l idx v j.val (hlen ▸ hidx)]
    by_cases hj : j = ⟨idx, hidx⟩
    · subst hj
      simp only [ite_true]
      rw [nsmul_mod_eq htor, add_nsmul]
    · have hne : j.val ≠ idx := Fin.val_ne_of_ne hj
      simp [hj, hne]
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp

theorem firstNonzeroFp_isNone_imp {r : ℕ} {v : List ℕ}
    (h : (firstNonzeroFp r v).isNone = true) : ∀ j < r, getFp v j = 0 := by
  intro j hj
  unfold firstNonzeroFp at h
  cases hf : (List.range r).find? (fun i => getFp v i != 0) with
  | some k => rw [hf] at h; simp at h
  | none =>
    have hmem : j ∈ List.range r := List.mem_range.2 hj
    have hfalse := List.find?_eq_none.1 hf j hmem
    simp only [bne_iff_ne, ne_eq, not_not] at hfalse
    exact hfalse

theorem firstNonzeroFp_eq_some_imp {r : ℕ} {v : List ℕ} {p : ℕ}
    (h : firstNonzeroFp r v = some p) : p < r ∧ getFp v p ≠ 0 := by
  unfold firstNonzeroFp at h
  have hmem := List.mem_of_find?_eq_some h
  have hpred := List.find?_some h
  exact ⟨List.mem_range.1 hmem, bne_iff_ne.1 hpred⟩

theorem evalFp_eq_zero_of_firstNonzeroFp_isNone {r : ℕ} {A : Type*} [AddCommGroup A]
    {v : List ℕ} (h : (firstNonzeroFp r v).isNone = true) (x : Fin r → A) :
    evalFp v x = 0 := by
  unfold evalFp
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [firstNonzeroFp_isNone_imp h j.val j.isLt, zero_smul]

private theorem reduceFpEntry_go_eq (r : ℕ) (rows : List FpRow) (v : List ℕ) (j : ℕ) :
    ∀ k ≤ r, ∀ acc : ℕ,
      reduceFpEntry.go rows v j k acc =
        acc + ∑ i : Fin r, if i.val < k then
          match rows.getD i.val none with
          | none => 0
          | some ri => getFp v i.val * getFp ri j
        else 0 := by
  intro k
  induction k with
  | zero => intro _ acc; simp [reduceFpEntry.go]
  | succ k ih =>
    intro hk acc
    unfold reduceFpEntry.go
    have hsplit : (∑ i : Fin r, if i.val < k + 1 then
        match rows.getD i.val none with
        | none => 0
        | some ri => getFp v i.val * getFp ri j
      else 0) =
      (∑ i : Fin r, if i.val < k then
        match rows.getD i.val none with
        | none => 0
        | some ri => getFp v i.val * getFp ri j
      else 0) +
      (match rows.getD k none with
       | none => 0
       | some ri => getFp v k * getFp ri j) := by
      have hterm : ∀ i : Fin r,
          (if i.val < k + 1 then
            match rows.getD i.val none with
            | none => 0
            | some ri => getFp v i.val * getFp ri j
          else 0) =
          (if i.val < k then
            match rows.getD i.val none with
            | none => 0
            | some ri => getFp v i.val * getFp ri j
          else 0) +
          (if i = ⟨k, by omega⟩ then
            match rows.getD k none with
            | none => 0
            | some ri => getFp v k * getFp ri j
          else 0) := by
        intro i
        by_cases hik : i.val < k
        · have hne : i ≠ ⟨k, by omega⟩ := fun h => by
            have hv := congrArg Fin.val h; dsimp only at hv; omega
          simp [hik, hne, show i.val < k + 1 by omega]
        · by_cases heq : i.val = k
          · have hieq : i = ⟨k, by omega⟩ := Fin.ext heq
            simp [hieq]
          · have hne : i ≠ ⟨k, by omega⟩ := fun h => heq (congrArg Fin.val h)
            simp [hik, hne, show ¬ (i.val < k + 1) by omega]
      simp_rw [hterm]
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
      simp
    cases hrow : rows.getD k none with
    | none =>
      dsimp only
      rw [ih (by omega) acc, hsplit, hrow, add_zero]
    | some ri =>
      dsimp only
      rw [ih (by omega), hsplit, hrow]
      ring

/-- Key reduction identity over `𝔽_p`: on `SatFpRows rows x`, `evalFp (reduceFp p r rows v) x = evalFp v x`. -/
theorem evalFp_reduceFp {p r : ℕ} (hp : 0 < p) {A : Type*} [AddCommGroup A]
    (htor : ∀ a : A, p • a = 0)
    {rows : List FpRow} (hval : validFpRows r rows = true)
    (v : List ℕ) {x : Fin r → A} (hsat : SatFpRows rows x) :
    evalFp (reduceFp p r rows v) x = evalFp v x := by
  have hval' := hval
  unfold validFpRows at hval'
  simp only [Bool.and_eq_true, beq_iff_eq, allLt_eq_true_iff] at hval'
  rcases hval' with ⟨_, hrows_ok⟩
  have hpiv_eq : ∀ i : Fin r, ∀ ri, rows.getD i.val none = some ri →
      getFp v i.val • x i +
        ∑ j : Fin r, (if (rows.getD j.val none).isNone then
          (getFp v i.val * getFp ri j.val) • x j else 0) = 0 := by
    intro i ri hri
    have hri_ok := hrows_ok i.val i.isLt
    rw [hri] at hri_ok
    simp only [Bool.and_eq_true, beq_iff_eq, allLt_eq_true_iff] at hri_ok
    have hdiag : getFp ri i.val = 1 := hri_ok.1.2
    have hoff : ∀ j : Fin r, j ≠ i → (rows.getD j.val none).isSome → getFp ri j.val = 0 := by
      intro j hne hsome
      have hj := hri_ok.2 j.val j.isLt
      have hne' : j.val ≠ i.val := Fin.val_ne_of_ne hne
      simp only [hne', ite_false] at hj
      cases h : rows.getD j.val none with
      | none => rw [h] at hsome; simp at hsome
      | some _ => rw [h] at hj; exact beq_iff_eq.1 hj
    have hev : evalFp ri x = 0 := hsat i ri hri
    have hsplit_ri : evalFp ri x = x i +
        ∑ j : Fin r, if (rows.getD j.val none).isNone then getFp ri j.val • x j else 0 := by
      unfold evalFp
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hdiag, one_smul]
      congr 1
      have hi_not_none : (rows.getD i.val none).isNone = false := by rw [hri]; rfl
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hi_not_none]
      simp only [Bool.false_eq_true, ite_false, zero_add]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hne : j ≠ i := (Finset.mem_erase.1 hj).1
      cases h : rows.getD j.val none with
      | none => simp
      | some _ =>
        simp only [Option.isNone_some, Bool.false_eq_true, ite_false]
        rw [hoff j hne (by rw [h]; rfl), zero_smul]
    rw [hsplit_ri] at hev
    have hsc := congrArg (fun a => getFp v i.val • a) hev
    rw [smul_zero, smul_add, Finset.smul_sum] at hsc
    refine Eq.trans ?_ hsc
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [smul_ite, smul_zero]
    split_ifs
    · rw [← mul_nsmul']
    · rfl
  have hred : evalFp (reduceFp p r rows v) x =
      ∑ j : Fin r, if (rows.getD j.val none).isNone then
        getFp v j.val • x j -
          ∑ i : Fin r, (match rows.getD i.val none with
            | none => 0
            | some ri => getFp v i.val * getFp ri j.val) • x j
      else 0 := by
    unfold evalFp reduceFp
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [getFp, getD_map_range_fp r _ 0 j.val j.isLt]
    unfold reduceFpEntry
    cases h : rows.getD j.val none with
    | some _ => simp
    | none =>
      simp only [Option.isNone_none, ite_true]
      rw [reduceFpEntry_go_eq r rows v j.val r (le_refl r), zero_add,
        nsmul_mod_eq htor, add_nsmul, mul_nsmul', nsmul_neg_of_tor hp htor,
        Finset.sum_smul, sub_eq_add_neg]
      congr 2
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [i.isLt]
  rw [hred]
  have hswap : (∑ j : Fin r, if (rows.getD j.val none).isNone then
        ∑ i : Fin r, (match rows.getD i.val none with
          | none => 0
          | some ri => getFp v i.val * getFp ri j.val) • x j
      else 0) =
      ∑ i : Fin r, match rows.getD i.val none with
        | none => (0 : A)
        | some ri =>
            ∑ j : Fin r, if (rows.getD j.val none).isNone then
              (getFp v i.val * getFp ri j.val) • x j else 0 := by
    trans (∑ j : Fin r, ∑ i : Fin r,
      if (rows.getD j.val none).isNone then
        (match rows.getD i.val none with
         | none => 0
         | some ri => getFp v i.val * getFp ri j.val) • x j
      else 0)
    · refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> simp
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      cases rows.getD i.val none with
      | none => simp
      | some _ => rfl
  have hsplit_lhs : (∑ j : Fin r, if (rows.getD j.val none).isNone then
        getFp v j.val • x j -
          ∑ i : Fin r, (match rows.getD i.val none with
            | none => 0
            | some ri => getFp v i.val * getFp ri j.val) • x j
      else 0) =
      (∑ j : Fin r, if (rows.getD j.val none).isNone then getFp v j.val • x j else 0) -
      (∑ j : Fin r, if (rows.getD j.val none).isNone then
        ∑ i : Fin r, (match rows.getD i.val none with
          | none => 0
          | some ri => getFp v i.val * getFp ri j.val) • x j
      else 0) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp
  rw [hsplit_lhs, hswap]
  have hpiv_sum : (∑ i : Fin r, match rows.getD i.val none with
        | none => (0 : A)
        | some ri =>
            ∑ j : Fin r, if (rows.getD j.val none).isNone then
              (getFp v i.val * getFp ri j.val) • x j else 0) =
      -(∑ i : Fin r, if (rows.getD i.val none).isSome then getFp v i.val • x i else 0) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    cases h : rows.getD i.val none with
    | none => simp
    | some ri =>
      simp only [Option.isSome_some, ite_true]
      exact eq_neg_of_add_eq_zero_right (hpiv_eq i ri h)
  rw [hpiv_sum, sub_neg_eq_add, ← Finset.sum_add_distrib]
  unfold evalFp
  refine Finset.sum_congr rfl fun j _ => ?_
  cases rows.getD j.val none <;> simp

theorem checkFpStep_ne_zero_iff (p r : ℕ) (rows : List FpRow) (d : List ℕ) (rows' : List FpRow) :
    checkFpStep p r rows d rows' ≠ 0 →
      checkFpStep p r rows d rows' = 1 ∨ checkFpStep p r rows d rows' = 2 := by
  unfold checkFpStep
  dsimp only
  cases firstNonzeroFp r (reduceFp p r rows d) with
  | none =>
    split_ifs <;> simp
  | some piv =>
    dsimp only
    cases rows.getD piv none with
    | some _ => simp
    | none =>
      cases rows'.getD piv none with
      | none => simp
      | some rNew =>
        dsimp only
        split_ifs <;> simp

/-- Soundness of `checkFpStep` over any `p`-torsion group for prime `p`. -/
theorem checkFpStep_sound {p r : ℕ} (hp : Nat.Prime p) {A : Type*} [AddCommGroup A]
    (htor : ∀ a : A, p • a = 0)
    {rows rows' : List FpRow} (hval : validFpRows r rows = true)
    (hval' : validFpRows r rows' = true)
    {d : List ℕ} {x : Fin r → A}
    (hsat : SatFpRows rows x) (hd : evalFp d x = 0)
    (hstep : checkFpStep p r rows d rows' ≠ 0) :
    SatFpRows rows' x ∧
    (checkFpStep p r rows d rows' = 1 → fpCountPivots rows' = fpCountPivots rows) ∧
    (checkFpStep p r rows d rows' = 2 → fpCountPivots rows' = fpCountPivots rows + 1) := by
  have hlen : rows.length = r := by
    unfold validFpRows at hval
    simp only [Bool.and_eq_true, beq_iff_eq] at hval; exact hval.1
  have hlen' : rows'.length = r := by
    unfold validFpRows at hval'
    simp only [Bool.and_eq_true, beq_iff_eq] at hval'; exact hval'.1
  unfold checkFpStep at hstep ⊢
  dsimp only at hstep ⊢
  generalize hfn : firstNonzeroFp r (reduceFp p r rows d) = fn at hstep ⊢
  cases fn with
  | none =>
    dsimp only at hstep ⊢
    by_cases heq : (rows == rows') = true
    · simp only [heq, ite_true] at hstep ⊢
      have hr : rows = rows' := beq_iff_eq.1 heq
      subst hr
      exact ⟨hsat, fun _ => rfl, (fun h => by cases h)⟩
    · have hf : (rows == rows') = false := Bool.eq_false_iff.2 heq
      simp only [hf, Bool.false_eq_true, ite_false] at hstep
      exact absurd rfl hstep
  | some piv =>
    dsimp only at hstep ⊢
    have hpiv_lt : piv < r := (firstNonzeroFp_eq_some_imp hfn).1
    generalize hrp : rows.getD piv none = rp at hstep ⊢
    cases rp with
    | some _ => dsimp only at hstep; exact absurd rfl hstep
    | none =>
      generalize hrp' : rows'.getD piv none = rp' at hstep ⊢
      cases rp' with
      | none => dsimp only at hstep; exact absurd rfl hstep
      | some rNew =>
        dsimp only at hstep ⊢
        set red := reduceFp p r rows d
        set u := getFp red piv
        by_cases hu : (Nat.blt 0 u && Nat.blt u p) = true
        · simp only [hu, ite_true] at hstep ⊢
          simp only [Bool.and_eq_true, Nat.blt_eq] at hu
          rcases hu with ⟨hu0, hup⟩
          set okNew := allLt r (fun j => (u * getFp rNew j) % p == getFp red j)
          set okOld := allLt r (fun i =>
            if i == piv then true
            else match rows.getD i none, rows'.getD i none with
                 | none, none => true
                 | some ri, some ri' =>
                     let c := getFp ri piv
                     allLt r (fun j => (getFp ri' j + c * getFp rNew j) % p == getFp ri j % p)
                 | _, _ => false)
          by_cases hok : (okNew && okOld) = true
          · simp only [hok, ite_true] at hstep ⊢
            simp only [Bool.and_eq_true] at hok
            rcases hok with ⟨hokNew, hokOld⟩
            have hokNew' := (allLt_eq_true_iff r _).1 hokNew
            have hokOld' := (allLt_eq_true_iff r _).1 hokOld
            have hred0 : evalFp red x = 0 := by
              rw [evalFp_reduceFp hp.pos htor hval d hsat, hd]
            have hrNew0 : evalFp rNew x = 0 := by
              apply mulInj_of_prime_tor hp htor hu0 hup
              unfold evalFp at hred0 ⊢
              rw [Finset.smul_sum]
              rw [← hred0]
              refine Finset.sum_congr rfl fun j _ => ?_
              have hj : (u * getFp rNew j.val) % p = getFp red j.val :=
                beq_iff_eq.1 (hokNew' j.val j.isLt)
              rw [← mul_nsmul', ← nsmul_mod_eq htor (u * getFp rNew j.val), hj]
            refine ⟨?_, (fun h => by cases h), fun _ => ?_⟩
            · intro i cs hcs
              by_cases hip : i.val = piv
              · rw [hip, hrp'] at hcs
                cases hcs
                exact hrNew0
              · have hi := hokOld' i.val i.isLt
                have hbeq : (i.val == piv) = false := beq_false_of_ne hip
                simp only [hbeq, Bool.false_eq_true, ite_false] at hi
                cases hri : rows.getD i.val none with
                | none => rw [hri, hcs] at hi; simp at hi
                | some ri =>
                  rw [hri, hcs] at hi
                  have hforall := (allLt_eq_true_iff r _).1 hi
                  have hri0 : evalFp ri x = 0 := hsat i ri hri
                  have hcomb : evalFp cs x + getFp ri piv • evalFp rNew x = evalFp ri x := by
                    unfold evalFp
                    rw [Finset.smul_sum, ← Finset.sum_add_distrib]
                    refine Finset.sum_congr rfl fun j _ => ?_
                    have hj : (getFp cs j.val + getFp ri piv * getFp rNew j.val) % p =
                        getFp ri j.val % p := beq_iff_eq.1 (hforall j.val j.isLt)
                    rw [← mul_nsmul', ← add_nsmul, ← nsmul_mod_eq htor, hj, nsmul_mod_eq htor]
                  rw [hrNew0, smul_zero, add_zero, hri0] at hcomb
                  exact hcomb
            · rw [fpCountPivots_eq_sum rows', fpCountPivots_eq_sum rows]
              have hsum_eq : ∀ (l : List FpRow) (hl : l.length = r),
                  (∑ i : Fin l.length, if (l.getD i.val none).isSome then 1 else 0) =
                  ∑ i : Fin r, if (l.getD i.val none).isSome then 1 else 0 := by
                intro l hl; subst hl; rfl
              rw [hsum_eq rows' hlen', hsum_eq rows hlen]
              let pivF : Fin r := ⟨piv, hpiv_lt⟩
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ pivF),
                  ← Finset.add_sum_erase _ _ (Finset.mem_univ pivF)]
              have hp1 : (rows'.getD pivF.val none).isSome = true := by
                change (rows'.getD piv none).isSome = true; rw [hrp']; rfl
              have hp0 : (rows.getD pivF.val none).isSome = false := by
                change (rows.getD piv none).isSome = false; rw [hrp]; rfl
              simp only [hp1, hp0, ite_true, Bool.false_eq_true, ite_false, zero_add]
              have hrest : (∑ i ∈ Finset.univ.erase pivF,
                  if (rows'.getD i.val none).isSome then 1 else 0) =
                  ∑ i ∈ Finset.univ.erase pivF,
                    if (rows.getD i.val none).isSome then 1 else 0 := by
                refine Finset.sum_congr rfl fun i hi => ?_
                have hne : i.val ≠ piv := Fin.val_ne_of_ne (Finset.mem_erase.1 hi).1
                have hiok := hokOld' i.val i.isLt
                have hbeq : (i.val == piv) = false := beq_false_of_ne hne
                simp only [hbeq, Bool.false_eq_true, ite_false] at hiok
                cases h1 : rows.getD i.val none <;> cases h2 : rows'.getD i.val none
                · rfl
                · rw [h1, h2] at hiok; simp at hiok
                · rw [h1, h2] at hiok; simp at hiok
                · rfl
              rw [hrest, add_comm]
          · have hokf : (okNew && okOld) = false := Bool.eq_false_iff.2 hok
            simp only [hokf, Bool.false_eq_true, ite_false] at hstep
            exact absurd rfl hstep
        · have huf : (Nat.blt 0 u && Nat.blt u p) = false := Bool.eq_false_iff.2 hu
          simp only [huf, Bool.false_eq_true, ite_false] at hstep
          exact absurd rfl hstep

/-- Soundness of `restrictMod3`: preserves `validFpRows`, `SatFpRows`, and increases
`fpCountPivots` by `1` whenever the table changes. -/
theorem restrictMod3_sound {r : ℕ} {A : Type*} [AddCommGroup A]
    (htor : ∀ a : A, 3 • a = 0)
    {rows : List FpRow} (hval : validFpRows r rows = true)
    (v : List ℕ) {x : Fin r → A}
    (hsat : SatFpRows rows x) (hv : evalFp v x = 0) :
    validFpRows r (restrictMod3 r rows v) = true ∧
    SatFpRows (restrictMod3 r rows v) x ∧
    fpCountPivots rows ≤ fpCountPivots (restrictMod3 r rows v) ∧
    (restrictMod3 r rows v ≠ rows →
      fpCountPivots (restrictMod3 r rows v) = fpCountPivots rows + 1) := by
  have hval' := hval
  unfold validFpRows at hval'
  simp only [Bool.and_eq_true, beq_iff_eq, allLt_eq_true_iff] at hval'
  rcases hval' with ⟨hlen, hrows_ok⟩
  unfold restrictMod3
  dsimp only
  cases hfn : firstNonzeroFp r (reduceFp 3 r rows v) with
  | none =>
    exact ⟨hval, hsat, le_refl _, fun hne => absurd rfl hne⟩
  | some piv =>
    dsimp only
    have ⟨hpiv_lt, hu_ne⟩ := firstNonzeroFp_eq_some_imp hfn
    set red := reduceFp 3 r rows v
    set u := getFp red piv
    set rNew := (List.range r).map (fun j => (u * getFp red j) % 3)
    set rows' : List FpRow := (List.range r).map (fun i =>
      if i == piv then some rNew
      else match rows.getD i none with
           | none => none
           | some ri =>
               let c := getFp ri piv
               some ((List.range r).map (fun j => (getFp ri j + 2 * (c * getFp rNew j)) % 3)))
    -- First show `rows.getD piv none = none` (since `red[piv] ≠ 0`, and `reduceFpEntry` is `0` on pivots).
    have hred_entry : ∀ j < r, getFp red j = reduceFpEntry 3 r rows v j := fun j hj => by
      dsimp only [red, reduceFp, getFp]
      exact getD_map_range_fp r _ 0 j hj
    have hrp_none : rows.getD piv none = none := by
      cases h : rows.getD piv none with
      | none => rfl
      | some _ =>
        have h0 : getFp red piv = 0 := by
          rw [hred_entry piv hpiv_lt]
          unfold reduceFpEntry
          rw [h]
        exact absurd h0 hu_ne
    have hu_lt : u < 3 := by
      dsimp only [u]
      rw [hred_entry piv hpiv_lt]
      unfold reduceFpEntry
      rw [hrp_none]
      exact Nat.mod_lt _ (by omega)
    have hu_pos : 0 < u := Nat.pos_of_ne_zero hu_ne
    have hu_sq : (u * u) % 3 = 1 := by
      interval_cases u <;> decide
    have hrNew_get : ∀ j < r, getFp rNew j = (u * getFp red j) % 3 := fun j hj => by
      dsimp only [rNew, getFp]
      exact getD_map_range_fp r _ 0 j hj
    have hred_zero_on_piv : ∀ j < r, (rows.getD j none).isSome → getFp red j = 0 := by
      intro j hj hsome
      rw [hred_entry j hj]
      unfold reduceFpEntry
      cases h : rows.getD j none with
      | none => rw [h] at hsome; simp at hsome
      | some _ => rfl
    have hval_new : validFpRows r rows' = true := by
      unfold validFpRows
      simp only [Bool.and_eq_true, beq_iff_eq, allLt_eq_true_iff]
      refine ⟨by simp [rows'], fun i hi => ?_⟩
      dsimp only [rows']
      rw [getD_map_range_fp r _ none i hi]
      by_cases hip : i = piv
      · subst hip
        simp only [beq_self_eq_true, ite_true, Bool.and_eq_true, beq_iff_eq, allLt_eq_true_iff]
        refine ⟨⟨by simp [rNew], by rw [hrNew_get i hi]; exact hu_sq⟩, fun j hj => ?_⟩
        by_cases hji : j = i
        · subst hji; simp
        · simp only [hji, ite_false]
          rw [getD_map_range_fp r _ none j hj]
          simp only [hji, ite_false]
          cases h : rows.getD j none with
          | none => rfl
          | some _ =>
            rw [hrNew_get j hj, hred_zero_on_piv j hj (by rw [h]; rfl)]
            rfl
      · have hbeq : (i == piv) = false := beq_false_of_ne hip
        simp only [hbeq, Bool.false_eq_true, ite_false]
        cases hri : rows.getD i none with
        | none => rfl
        | some ri =>
          have hri_ok := hrows_ok i hi
          rw [hri] at hri_ok
          simp only [Bool.and_eq_true, beq_iff_eq, allLt_eq_true_iff] at hri_ok
          simp only [Bool.and_eq_true, beq_iff_eq, allLt_eq_true_iff]
          refine ⟨⟨by simp, ?_⟩, fun j hj => ?_⟩
          · rw [getFp, getD_map_range_fp r _ 0 i hi, hrNew_get i hi,
              hred_zero_on_piv i hi (by rw [hri]; rfl), hri_ok.1.2]
            rfl
          · by_cases hji : j = i
            · subst hji; simp
            · simp only [hji, ite_false]
              rw [getD_map_range_fp r _ none j hj]
              by_cases hjp : j = piv
              · subst hjp
                simp only [ite_true]
                rw [getFp, getD_map_range_fp r _ 0 j hj, hrNew_get j hj, hu_sq]
                have hmod : (getFp ri j + 2 * (getFp ri j * 1)) % 3 = 0 := by omega
                exact beq_iff_eq.2 hmod
              · simp only [hjp, ite_false]
                cases hrj : rows.getD j none with
                | none => rfl
                | some _ =>
                  have h0 : getFp ri j = 0 := by
                    have hok := hri_ok.2 j hj
                    simp only [hji, ite_false, hrj] at hok
                    exact beq_iff_eq.1 hok
                  rw [getFp, getD_map_range_fp r _ 0 j hj, h0, hrNew_get j hj,
                    hred_zero_on_piv j hj (by rw [hrj]; rfl)]
                  rfl
    -- Now invoke `checkFpStep_sound` by showing `checkFpStep 3 r rows v rows' = 2`!
    have hstep2 : checkFpStep 3 r rows v rows' = 2 := by
      unfold checkFpStep
      dsimp only
      rw [hfn]
      dsimp only
      rw [hrp_none]
      have hrp' : rows'.getD piv none = some rNew := by
        dsimp only [rows']
        rw [getD_map_range_fp r _ none piv hpiv_lt]
        simp
      rw [hrp']
      have hu_cond : (Nat.blt 0 (getFp (reduceFp 3 r rows v) piv) &&
          Nat.blt (getFp (reduceFp 3 r rows v) piv) 3) = true := by
        simp only [Bool.and_eq_true, Nat.blt_eq]; exact ⟨hu_pos, hu_lt⟩
      dsimp only
      simp only [hu_cond, ite_true]
      have hokNew : allLt r (fun j => (u * getFp rNew j) % 3 == getFp red j) = true := by
        rw [allLt_eq_true_iff]
        intro j hj
        rw [hrNew_get j hj]
        have hlt : getFp red j < 3 := by
          rw [hred_entry j hj]
          unfold reduceFpEntry
          cases rows.getD j none with
          | some _ => dsimp only; omega
          | none => exact Nat.mod_lt _ (by omega)
        have hcalc : (u * ((u * getFp red j) % 3)) % 3 = getFp red j := by
          interval_cases u <;> omega
        exact beq_iff_eq.2 hcalc
      have hokOld : allLt r (fun i =>
          if i == piv then true
          else match rows.getD i none, rows'.getD i none with
               | none, none => true
               | some ri, some ri' =>
                   let c := getFp ri piv
                   allLt r (fun j => (getFp ri' j + c * getFp rNew j) % 3 == getFp ri j % 3)
               | _, _ => false) = true := by
        rw [allLt_eq_true_iff]
        intro i hi
        by_cases hip : i = piv
        · simp [hip]
        · have hbeq : (i == piv) = false := beq_false_of_ne hip
          simp only [hbeq, Bool.false_eq_true, ite_false]
          have hri' : rows'.getD i none = match rows.getD i none with
              | none => none
              | some ri =>
                  let c := getFp ri piv
                  some ((List.range r).map (fun j => (getFp ri j + 2 * (c * getFp rNew j)) % 3)) := by
            dsimp only [rows']
            rw [getD_map_range_fp r _ none i hi]
            simp [hbeq]
          rw [hri']
          cases hri : rows.getD i none with
          | none => rfl
          | some ri =>
            rw [allLt_eq_true_iff]
            intro j hj
            rw [getFp, getD_map_range_fp r _ 0 j hj]
            have hmod : ((getFp ri j + 2 * (getFp ri piv * getFp rNew j)) % 3 +
                getFp ri piv * getFp rNew j) % 3 = getFp ri j % 3 := by omega
            exact beq_iff_eq.2 hmod
      have hboth : ((allLt r fun j => getFp (reduceFp 3 r rows v) piv * getFp rNew j % 3 ==
          getFp (reduceFp 3 r rows v) j) &&
        allLt r fun i =>
          if i == piv then true
          else match rows.getD i none, rows'.getD i none with
               | none, none => true
               | some ri, some ri' =>
                   let c := getFp ri piv
                   allLt r (fun j => (getFp ri' j + c * getFp rNew j) % 3 == getFp ri j % 3)
               | _, _ => false) = true := by
        rw [Bool.and_eq_true]
        exact ⟨hokNew, hokOld⟩
      rw [hboth]
      rfl
    have hs := checkFpStep_sound (by decide : Nat.Prime 3) htor hval hval_new hsat hv
      (by rw [hstep2]; decide)
    have hcnt : fpCountPivots rows' = fpCountPivots rows + 1 := hs.2.2 hstep2
    exact ⟨hval_new, hs.1, by omega, fun _ => hcnt⟩

end Soundness

end EGLinearC3
