import MathProofs.PolyspacePoset.Factors

/-! Signed path families and an integer implementation. The list of
paths and the permutation sum are specifications. The executable part
uses only the depth-first midpoint recursion. -/

namespace PolyspacePoset.Volume

open Finset

variable {α : Type} [DecidableEq α]

def denominators (t : Form α) (S : Finset α) : List α → List ℕ
  | [] => []
  | x :: xs =>
    let T := insert x S
    degree t T :: denominators t T xs

theorem denom_length (t : Form α) (S : Finset α) (w : List α) :
    (denominators t S w).length = w.length := by
  induction w generalizing S with
  | nil => rfl
  | cons x xs ih => simp [denominators,ih]

theorem denom_range {t : Form α} {S H : Finset α} {w : List α}
    (hs : S ⊆ H) (hw : w.toFinset ⊆ H) {d : ℕ} (h : d ∈ denominators t S w) :
    0 < d ∧ d ≤ H.card+t.factors.length := by
  induction w generalizing S with
  | nil => simp [denominators] at h
  | cons x xs ih =>
    rw [List.toFinset_cons,insert_subset_iff] at hw
    have ht := insert_subset hw.1 hs
    rcases List.mem_cons.mp h with rfl | h
    · have pos := card_pos.mpr (insert_nonempty x S)
      exact ⟨Nat.add_pos_left pos _,Nat.add_le_add (card_le_card ht) (List.length_filter_le ..)⟩
    · exact ih ht hw.2 h

def transition (n : ℕ) (t : Form α) : Weight α :=
  fun S x => if t.tests.all (firstTest S x) then n.factorial / degree t (insert x S) else 0

theorem path_scale (n : ℕ) (t : Form α) (S : Finset α) (w : List α) :
    path (transition n t) S w =
      if passes t S w then scaledPath n (denominators t S w) else 0 := by
  induction w generalizing S with
  | nil => simp [path,passes,scaledPath,denominators]
  | cons x xs ih =>
    simp only [path,transition,ih,passes,scaledPath,denominators,List.map_cons,List.prod_cons]
    cases t.tests.all (firstTest S x) <;> cases passes t (insert x S) xs <;> simp

def signedWord (t : Form α) (w : List α) : ℤ × List ℕ :=
  (if enabled t && passes t ∅ w then t.coeff else 0,denominators t ∅ w)

variable [PartialOrder α]

noncomputable def family (H : Finset α) (t : Form α) :=
  (extensions H).toList.map (signedWord t)

theorem family_legal {H : Finset α} {n : ℕ} {t : Form α}
    (size : H.card+t.factors.length ≤ n) : Legal n H.card (family H t) := by
  intro p hp
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hp
  have h := mem_toList.mp hw
  refine ⟨(denom_length ..).trans (extension_length h),?_⟩
  intro d hd
  have r := denom_range (t := t) (w := w) (empty_subset H) (mem_extensions.mp h).2.1.le hd
  exact ⟨r.1,r.2.trans size⟩

variable [DecidableLT α]

def termValue (xs : List α) (H : Finset α) (n : ℕ) (t : Form α) : ℤ :=
  if enabled t then t.coeff * paths xs (transition n t) H.card ∅ H else 0

theorem term_value {xs : List α} {H : Finset α} (hn : xs.Nodup) (hh : H ⊆ xs.toFinset)
    (n : ℕ) (t : Form α) :
    termValue xs H n t = numerator n (family H t) := by
  unfold termValue numerator family
  rw [paths_correct hn _ hh _ le_rfl,interval,List.map_map,
    ← List.sum_toFinset _ (nodup_toList _),toList_toFinset]
  cases he : enabled t with
  | false => simp [signedWord,he]
  | true =>
    simp only [ite_true,Nat.cast_sum,mul_sum]
    apply sum_congr rfl
    intro w _
    cases hp : passes t ∅ w <;> simp [signedWord,he,path_scale,hp]

def compute (xs : List α) (H : Finset α) (n : ℕ) (ts : List (Form α)) : ℤ :=
  (ts.map (termValue xs H n)).sum

noncomputable def families (H : Finset α) (ts : List (Form α)) := ts.flatMap (family H)

theorem compute_eq {xs : List α} {H : Finset α} (hn : xs.Nodup) (hh : H ⊆ xs.toFinset)
    (n : ℕ) (ts : List (Form α)) :
    compute xs H n ts = numerator n (families H ts) := by
  induction ts with
  | nil => simp [compute,numerator,families]
  | cons t ts ih =>
    simp only [compute,List.map_cons,List.sum_cons,term_value hn hh] at ih ⊢
    rw [ih]
    simp [numerator,families]

theorem computed_recovery {xs : List α} {H : Finset α} (hn : xs.Nodup) (hh : H ⊆ xs.toFinset)
    {n units count : ℕ} {ts : List (Form α)}
    (size : ∀ t ∈ ts, H.card+t.factors.length ≤ n)
    (vol : (n.factorial : ℚ) * pathSum (families H ts) = 2^units * (count : ℚ)) :
    ((n.factorial : ℤ) * compute xs H n ts) /
      (2^units * (n.factorial : ℤ)^H.card) = (count : ℤ) := by
  rw [compute_eq hn hh]
  apply recover _ vol
  intro p hp
  obtain ⟨t,ht,hp⟩ := List.mem_flatMap.mp hp
  exact family_legal (size t ht) p hp

end PolyspacePoset.Volume
