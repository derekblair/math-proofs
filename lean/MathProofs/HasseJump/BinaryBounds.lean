import MathProofs.HasseJump.BinaryRun

/-! # Sizes of padded binary tables along folds -/
namespace HasseJump.Binary
open HasseTreedepth Param

def Fits (n m : ℕ) (t : Rows) :=
  t.length ≤ n ∧ ∀ e ∈ t, csize e.1 ≤ n ∧ e.2.length ≤ m

variable {n m : ℕ} {u : List State} {t : Rows}

theorem Fits.mono (h : Fits n m t) {r : ℕ} (hr : m ≤ r) : Fits n r t :=
  ⟨h.1, fun e he => ⟨(h.2 e he).1, (h.2 e he).2.trans hr⟩⟩

theorem Fits.size (h : Fits n m t) : csize t ≤ n * (n + 3*m + 2) + n + 1 := by
  have he : ∀ e ∈ t, csize e ≤ n + 3*m + 2 := by
    intro e he
    obtain ⟨a,b⟩ := h.2 e he
    have := csize_bools e.2
    change csize e.1 + csize e.2 + 1 ≤ _
    omega
  rw [csize_list]
  have := (sum_map_le_of_mem he).trans (Nat.mul_le_mul_right _ h.1)
  have := h.1
  omega

theorem fits_input (h : csize t ≤ n) : Fits n n t := by
  refine ⟨(length_le_csize _).trans h, fun e he => ?_⟩
  have a := (csize_le_of_mem he).trans h
  exact ⟨(csize_fst_le e).trans a, (length_le_csize _).trans ((csize_snd_le e).trans a)⟩

theorem fits_start (hu : csize u ≤ n) : Fits n m (start u) := by
  constructor
  · rw [start, List.length_map]
    exact List.length_filter_le _ _ |>.trans ((length_le_csize _).trans hu)
  · intro e he
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp he
    exact ⟨(csize_le_of_mem (List.mem_filter.mp hs).1).trans hu, Nat.zero_le _⟩

theorem add_length (x y : Word) : (add x y).length = max x.length y.length + 1 := by
  simp [add, scan_length, width]

private theorem best_length (l : List Word) (h : ∀ b ∈ l, b.length ≤ m) :
    (best l).length ≤ m := by
  suffices ∀ a : Word, a.length ≤ m → (l.foldl larger a).length ≤ m from this [] (Nat.zero_le _)
  induction l with
  | nil => exact fun _ ha => ha
  | cons b l ih =>
    intro a ha
    apply ih (fun _ hx => h _ (List.mem_cons_of_mem _ hx))
    unfold larger
    cases (scan a b (width a b)).2.2
    · exact ha
    · exact h b List.mem_cons_self

private theorem fits_flat (hu : csize u ≤ n) (f : State → List Word)
    (h : ∀ s, ∀ b ∈ f s, b.length ≤ m) :
    Fits n m (u.flatMap fun s => bestEntry s (f s)) := by
  constructor
  · refine (length_flatMap_le_one _ _ ?_).trans ((length_le_csize _).trans hu)
    intro s _
    unfold bestEntry
    cases decide (0 < (f s).length) <;> simp
  · intro e he
    obtain ⟨s,hs,hb⟩ := List.mem_flatMap.mp he
    simp [bestEntry] at hb
    obtain ⟨_, rfl⟩ := hb
    exact ⟨(csize_le_of_mem hs).trans hu, best_length _ (h s)⟩

/-- Combining only needs a word bound on the right, even for an expanded table. -/
theorem fits_combine_words (hu : csize u ≤ n) (ht : Fits n m t) {c : Rows}
    (hc : ∀ p ∈ c, p.2.length ≤ m) : Fits n (m+1) (combine u t c) := by
  apply fits_flat hu
  intro s b hb
  obtain ⟨e,he,hb⟩ := List.mem_flatMap.mp hb
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hb
  rw [add_length]
  exact Nat.succ_le_succ (max_le (ht.2 e he).2 (hc r (List.mem_filter.mp hr).1))

theorem fits_combine (hu : csize u ≤ n) (ht : Fits n m t) {c : Rows} (hc : Fits n m c) :
    Fits n (m+1) (combine u t (shrink c)) := by
  apply fits_combine_words hu ht
  intro r hr
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hr
  exact (hc.2 p hp).2

theorem fits_introduce (hu : csize u ≤ n) (ht : Fits n m t) {w : Word}
    (hw : w.length ≤ m) (i j : ℕ) : Fits n (m+1) (introduce w u i j t) := by
  apply fits_flat hu
  intro s b hb
  rcases List.mem_append.mp hb with h|h <;> obtain ⟨e,he,rfl⟩ := List.mem_map.mp h
  · exact Nat.le_succ_of_le (ht.2 e (List.mem_filter.mp he).1).2
  · rw [add_length]
    exact Nat.succ_le_succ (max_le (ht.2 e (List.mem_filter.mp he).1).2 hw)

end HasseJump.Binary
