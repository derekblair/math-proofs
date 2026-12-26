import MathProofs.HasseStarForest.PrimeWindow

namespace HasseStarForest.PrimeSearch

/-- Test every possible proper divisor, charging once per visited list cell. -/
def trial (n : ℕ) : List ℕ → Bool × ℕ
  | [] => (decide (2 ≤ n), 0)
  | d :: ds =>
    let z := trial n ds
    (decide (2 ≤ d → ¬ d ∣ n) && z.1, z.2 + 1)

theorem trial_spec (n : ℕ) (ds : List ℕ) :
    ((trial n ds).1 = true ↔ 2 ≤ n ∧ ∀ d ∈ ds, 2 ≤ d → ¬ d ∣ n) ∧
    (trial n ds).2 = ds.length := by
  induction ds with
  | nil => simp [trial]
  | cons d ds ih =>
    simp only [trial, Bool.and_eq_true, decide_eq_true_eq, ih.1, ih.2, List.length_cons,
      List.forall_mem_cons]
    tauto

def keep (b n : ℕ) := decide (b < n) && (trial n (List.range n)).1

theorem keep_spec (b n : ℕ) : keep b n = true ↔ b < n ∧ n.Prime := by
  simp only [keep, Bool.and_eq_true, decide_eq_true_eq, (trial_spec _ _).1,
    List.mem_range, Nat.prime_def_lt']
  grind

def scan (b : ℕ) : List ℕ → List ℕ × ℕ
  | [] => ([], 0)
  | n :: ns =>
    let z := scan b ns
    let t := trial n (List.range n)
    (if decide (b < n) && t.1 then n :: z.1 else z.1, z.2 + t.2 + 1)

theorem scan_spec (b M : ℕ) (ns : List ℕ) (h : ∀ n ∈ ns, n ≤ M) :
    (scan b ns).1 = ns.filter (keep b) ∧
    (scan b ns).2 ≤ ns.length * (M+1) := by
  induction ns with
  | nil => simp [scan]
  | cons n ns ih =>
    rw [List.forall_mem_cons] at h
    obtain ⟨e, c⟩ := ih h.2
    constructor
    · simp only [scan, List.filter_cons, e, keep]
      split <;> simp_all
    · simp only [scan, (trial_spec _ _).2, List.length_range, List.length_cons, Nat.succ_mul]
      omega

def bound (b k : ℕ) := (8*(b+k+1))^2
def search (b k : ℕ) := scan b (List.range (bound b k + 1))

theorem search_spec (b k : ℕ) :
    (search b k).1.Nodup ∧ k ≤ (search b k).1.length ∧
    (∀ n ∈ (search b k).1, n.Prime ∧ b < n ∧ n ≤ bound b k) ∧
    (search b k).2 ≤ (bound b k + 1)^2 := by
  obtain ⟨e, c⟩ := scan_spec b (bound b k) (List.range (bound b k + 1))
    (fun _ h => Nat.le_of_lt_succ (List.mem_range.mp h))
  have hn : (search b k).1.Nodup := by
    unfold search
    rw [e]
    exact List.nodup_range.filter _
  have mem (n : ℕ) : n ∈ (search b k).1 ↔ n.Prime ∧ b < n ∧ n ≤ bound b k := by
    unfold search
    rw [e, List.mem_filter, List.mem_range, keep_spec, Nat.lt_succ_iff]
    tauto
  refine ⟨hn, ?_, fun n h => (mem n).mp h, by simpa [search, pow_two] using c⟩
  obtain ⟨p, hp, inj, lo, hi⟩ := window b k
  rw [← List.toFinset_card_of_nodup hn]
  apply le_trans (Fintype.card_fin k).symm.le
  exact Fintype.card_le_of_injective
    (fun i => (⟨p i, List.mem_toFinset.mpr ((mem _).mpr ⟨hp i, lo i, hi i⟩)⟩ :
      ↥(search b k).1.toFinset))
    (fun _ _ h => inj (congrArg Subtype.val h)) |>.trans_eq (Fintype.card_coe _)

def selected (b k : ℕ) (i : Fin k) : ℕ :=
  (search b k).1.get ⟨i.val, i.isLt.trans_le (search_spec b k).2.1⟩

theorem selected_spec (b k : ℕ) :
    (∀ i, (selected b k i).Prime) ∧ Function.Injective (selected b k) ∧
    (∀ i, b < selected b k i) ∧ (∀ i, selected b k i ≤ (8*(b+k+1))^2) := by
  have h (i : Fin k) := (search_spec b k).2.2.1 (selected b k i) (List.get_mem _ _)
  refine ⟨fun i => (h i).1, ?_, fun i => (h i).2.1, fun i => (h i).2.2⟩
  intro i j e
  have he := List.nodup_iff_injective_get.mp (search_spec b k).1 e
  exact Fin.ext (congrArg (fun z : Fin (search b k).1.length => z.val) he)

end HasseStarForest.PrimeSearch
