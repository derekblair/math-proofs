import MathProofs.DyadicRank.StoredBitGrouped

/-! One pool of the directed factor routine. Enumerate candidate rows,
including misses, and append j*a+i for each entry in the other shore.
A selector may return identifiers in pivot order. -/
namespace DyadicRank.StoredBit.FastLoop

abbrev Rows := ℕ → List ℕ
abbrev Shore := ℕ × ℕ
abbrev Pick := Shore → List ℕ → List ℕ → List ℕ

def volume (N : Rows) (xs : List ℕ) := (xs.map fun x => (N x).length).sum

theorem volume_append (N : Rows) (xs ys : List ℕ) :
    volume N (xs ++ ys) = volume N xs + volume N ys := by
  simp only [volume, List.map_append, List.sum_append]

def selects (pick : Pick) := ∀ t xs keys, ∃ unused, ((pick t xs keys) ++ unused).Perm xs

def smaller (N : Rows) (ys xs : List ℕ) :=
  ys.length ≤ xs.length ∧ volume N ys ≤ volume N xs

variable {pick : Pick} {N : Rows} {xs ys us vs : List ℕ}

theorem selects.smaller_pool (h : selects pick) (N : Rows) (t : Shore) (xs keys : List ℕ) :
    smaller N (pick t xs keys) xs := by
  obtain ⟨unused,hp⟩ := h t xs keys
  have h₁ := hp.length_eq
  rw [List.length_append] at h₁
  have h₂ : volume N (pick t xs keys ++ unused) = volume N xs :=
    (hp.map (fun x => (N x).length)).sum_eq
  rw [volume_append] at h₂
  exact ⟨by omega, by omega⟩

theorem smaller.join (h : smaller N us xs) (k : smaller N vs ys) :
    smaller N (us ++ vs) (xs ++ ys) := by
  simp only [smaller, List.length_append, volume_append]
  exact ⟨Nat.add_le_add h.1 k.1, Nat.add_le_add h.2 k.2⟩

structure Scan where
  keys : List ℕ
  seen : ℕ

def inspect (N : Rows) (t : Shore) (a : ℕ) : List ℕ → ℕ → Scan
  | [], _ => ⟨[],0⟩
  | x :: xs, i =>
    let row := N x
    let hits := row.filter fun j => decide (t.1 ≤ j ∧ j < t.2)
    let tail := inspect N t a xs (i+1)
    ⟨(hits.map fun j => j*a+i) ++ tail.keys, row.length + tail.seen⟩

theorem inspect_size (N : Rows) (t : Shore) (a : ℕ) (xs : List ℕ) (i : ℕ) :
    let b := inspect N t a xs i
    b.seen = volume N xs ∧ b.keys.length ≤ b.seen := by
  induction xs generalizing i with
  | nil => exact ⟨rfl,le_refl _⟩
  | cons x xs ih =>
    obtain ⟨he,hl⟩ := ih (i+1)
    simp only [inspect, List.length_append, List.length_map]
    exact ⟨congrArg ((N x).length + ·) he, Nat.add_le_add (List.length_filter_le ..) hl⟩

theorem inspect_key (t : Shore) {a i n : ℕ} (ha : a ≤ n) (ht : t.2 ≤ n)
    (hi : i + xs.length ≤ a) {k : ℕ} (hk : k ∈ (inspect N t a xs i).keys) :
    k < n*n ∧ t.1 ≤ k/a ∧ k/a < t.2 ∧ i ≤ k%a ∧ k%a < i+xs.length := by
  induction xs generalizing i with
  | nil => simp [inspect] at hk
  | cons x xs ih =>
    rw [List.length_cons] at hi ⊢
    simp only [inspect, List.mem_append, List.mem_map, List.mem_filter, decide_eq_true_eq] at hk
    rcases hk with ⟨j,⟨_,h₁,h₂⟩,rfl⟩ | hk
    · have h : i < a := by omega
      rw [hit_key_div (by omega) h, hit_key_mod h]
      exact ⟨hit_key_lt ha (h₂.trans_le ht) h, h₁, h₂, le_refl _, by omega⟩
    · obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := ih (i := i+1) (by omega) hk
      exact ⟨h₁,h₂,h₃,by omega,by omega⟩

end DyadicRank.StoredBit.FastLoop
