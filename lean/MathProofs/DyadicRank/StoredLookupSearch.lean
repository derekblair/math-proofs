import MathProofs.DyadicRank.StoredPassStart

/-! Membership on a packed interval of sorted words. The active
interval is half open. Each iteration reads one word, which
determines both comparisons and the bounds of the next interval. -/
noncomputable section
namespace DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Lookup
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank Window fetch fetch_probes)

def Packed (base w : ℕ) (b : Bank) (ks : List ℕ) :=
  ∀ i, ∀ hi : i < ks.length, (fetch w (base + w*i) b).1.val = ks[i]

variable {base w : ℕ} {b : Bank} {ks : List ℕ}

theorem Packed.keep {lo hi : ℕ} {c : Bank} (hp : Packed base w b ks)
    (e : Window lo hi b c) (h : base + w*ks.length ≤ lo ∨ hi ≤ base) :
    Packed base w c ks := by
  intro i hi'
  refine (congrArg Fin.val (e.read (k := base + w*i) (w := w) ?_)).trans (hp i hi')
  have hmul := Nat.mul_le_mul_left w (Nat.succ_le_of_lt hi')
  rw [Nat.mul_succ] at hmul
  omega

theorem file_read {h : Store} {p : ℕ} (hf : File h p ks)
    (i : ℕ) (hi : i < ks.length) : h (.key (p+i)) = ks[i] := by
  induction ks generalizing i p with
  | nil => simp at hi
  | cons k ks ih =>
    cases i with
    | zero => exact hf.1
    | succ i =>
      rw [show p + (i+1) = p+1+i by omega, List.getElem_cons_succ]
      exact ih hf.2 i (by simpa using hi)

theorem of_file {l : Frame} (hf : File (peek l b) 0 ks) : Packed l.base l.w b ks := by
  intro i hi
  have h := file_read hf i hi
  rw [Nat.zero_add] at h
  exact h

def search (base w k : ℕ) (b : Bank) : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, _, _ => (0,0)
  | fuel+1, lo, hi =>
    if lo < hi then
      let mid := lo + (hi-lo)/2
      let z := fetch w (base + w*mid) b
      if z.1.val = k then (1,z.2)
      else
        let r := if z.1.val < k then search base w k b fuel (mid+1) hi
                 else search base w k b fuel lo mid
        (r.1,z.2+r.2)
    else (0,0)

def query (base w m k : ℕ) (b : Bank) : ℕ × ℕ :=
  search base w k b (Nat.log2 m + 1) 0 m

theorem search_probes (base w k : ℕ) (b : Bank) (fuel lo hi : ℕ) :
    (search base w k b fuel lo hi).2 ≤ w * fuel := by
  induction fuel generalizing lo hi with
  | zero => exact Nat.zero_le _
  | succ fuel ih =>
    simp only [search,fetch_probes,Nat.mul_succ]
    split
    · split
      · exact Nat.le_add_left _ _
      · split <;> exact (Nat.add_le_add_left (ih _ _) w).trans_eq (Nat.add_comm ..)
    · exact Nat.zero_le _

theorem probes (base w m k : ℕ) (b : Bank) :
    (query base w m k b).2 ≤ w * (Nat.log2 m + 1) :=
  search_probes ..

theorem ordered (hs : ks.Pairwise (· ≤ ·)) {i j : ℕ}
    (hi : i < ks.length) (hj : j < ks.length) (h : i ≤ j) : ks[i] ≤ ks[j] := by
  rcases lt_or_eq_of_le h with hlt | rfl
  · exact List.pairwise_iff_getElem.mp hs _ _ hi hj hlt
  · exact le_refl _

def Inside (ks : List ℕ) (k lo hi : ℕ) :=
  ∀ i, ∀ h : i < ks.length, ks[i] = k → lo ≤ i ∧ i < hi

theorem absent {k lo hi : ℕ} (hs : Inside ks k lo hi) (he : hi ≤ lo) : k ∉ ks := by
  intro hm
  obtain ⟨i,hi,heq⟩ := List.mem_iff_getElem.mp hm
  have := hs i hi heq
  omega

theorem search_spec (hp : Packed base w b ks) (hs : ks.Pairwise (· ≤ ·))
    {k fuel lo hi : ℕ} (hu : hi ≤ ks.length) (hf : hi-lo < 2^fuel)
    (hc : Inside ks k lo hi) :
    (search base w k b fuel lo hi).1 = if k ∈ ks then 1 else 0 := by
  induction fuel generalizing lo hi with
  | zero =>
    rw [pow_zero] at hf
    rw [search,ite_eq_right (absent hc (by omega))]
  | succ fuel ih =>
    rw [pow_succ] at hf
    by_cases h : lo < hi
    · let mid := lo + (hi-lo)/2
      have hm : mid < ks.length := by unfold mid; omega
      have hr := hp mid hm
      unfold mid at hr
      simp only [search,h,ite_true,hr]
      by_cases he : ks[mid] = k
      · have hk : k ∈ ks := List.mem_iff_getElem.mpr ⟨mid,hm,he⟩
        rw [ite_eq_left he,ite_eq_left hk]
      rw [ite_eq_right he]
      by_cases hl : ks[mid] < k
      · rw [ite_eq_left hl]
        refine ih (lo := mid+1) hu (by unfold mid; omega) ?_
        intro i hi' he'
        refine ⟨?_,(hc i hi' he').2⟩
        by_contra! hle
        have hz := ordered hs hi' hm (by omega)
        omega
      · rw [ite_eq_right hl]
        refine ih (lo := lo) (hi := mid) hm.le (by unfold mid; omega) ?_
        intro i hi' he'
        refine ⟨(hc i hi' he').1,?_⟩
        by_contra! hle
        have hz := ordered hs hm hi' hle
        omega
    · rw [search,ite_eq_right h,ite_eq_right (absent hc (by omega))]

theorem query_spec (hp : Packed base w b ks) (hs : ks.Pairwise (· ≤ ·)) (k : ℕ) :
    (query base w ks.length k b).1 = if k ∈ ks then 1 else 0 :=
  search_spec hp hs (le_refl _) (by rw [Nat.sub_zero]; exact Nat.lt_log2_self)
    (fun _ hi _ => ⟨Nat.zero_le _,hi⟩)

end DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Lookup
