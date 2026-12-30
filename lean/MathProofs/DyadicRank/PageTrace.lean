import MathProofs.DyadicRank.PageClose
import MathProofs.DyadicRank.PageInit

/-! There is no admissibility predicate on the command stream.
Dropping an empty page and opening when full are both no-ops. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap
open Route (Input)
variable {n m p : ℕ} {s : Pages n m} {i : Fin m} {t : Ticket n} {N : Input n}

inductive PageOp (n m : ℕ) where
  | put (rows : Input n) (arity : ℕ)
  | drop (index : Fin m)

def pageStep (s : Pages n m) : PageOp n m → Pages n m
  | .put rows q => (openPage s rows q).2
  | .drop j => (closePage s j).2

theorem pageStep_spec (h : Sound s) (op : PageOp n m) :
    Sound (pageStep s op) ∧ ∀ i, slot (s.atPage i) 0 ≠ none →
      op ≠ .drop i → (pageStep s op).atPage i = s.atPage i := by
  cases op with
  | put rows q =>
    obtain ⟨xs,hx⟩ := h
    cases xs with
    | nil =>
      simp only [pageStep,openPage,hx.stack.empty]
      exact ⟨⟨[],hx⟩,fun _ _ _ => True.intro⟩
    | cons j xs =>
      obtain ⟨r,u,he,hr,_,hk⟩ := hx.openPage rows q
      rw [pageStep,he]
      refine ⟨⟨xs,hr⟩,?_⟩
      intro i hi _
      exact hk i (fun e => hi ((hx.free i).mpr (List.mem_cons.mpr (Or.inl e))))
  | drop j =>
    obtain ⟨hr,_,hk⟩ := h.closed j
    refine ⟨hr,?_⟩
    intro i _ hi
    exact hk i (fun e => hi (by rw [e]))

def pageRun (s : Pages n m) (ops : List (PageOp n m)) := ops.foldl pageStep s

theorem pageRun_spec (h : Sound s) (ops : List (PageOp n m)) :
    Sound (pageRun s ops) ∧ ∀ i, slot (s.atPage i) 0 ≠ none →
      PageOp.drop i ∉ ops → (pageRun s ops).atPage i = s.atPage i := by
  induction ops generalizing s with
  | nil => exact ⟨h,fun _ _ _ => rfl⟩
  | cons op ops ih =>
    obtain ⟨hr,hk⟩ := pageStep_spec h op
    obtain ⟨hb,hu⟩ := ih hr
    refine ⟨hb,?_⟩
    intro i hi hn
    have he := hk i hi (fun e => hn (List.mem_cons.mpr (Or.inl e.symm)))
    exact (hu i (by rw [he]; exact hi) (fun e => hn (List.mem_cons_of_mem _ e))).trans he

theorem Held.survives (ht : Held s i t N p) (h : Sound s) (ops : List (PageOp n m))
    (hi : PageOp.drop i ∉ ops) : Held (pageRun s ops) i t N p := by
  have he := (pageRun_spec h ops).2 i (by rw [ht.reader.ticket]; simp) hi
  exact ⟨by rw [he]; exact ht.reader,ht.heads,ht.data⟩

theorem makePages_run (n m : ℕ) :
    ∃ s, makePages n m = some (s,startup n m) ∧
      ∀ (ops : List (PageOp n m)) (N : Input n) (p : ℕ),
        (openPage (pageRun s ops) N p).1 = none ↔ AllBusy (pageRun s ops) := by
  obtain ⟨s,he,h⟩ := makePages_spec n m
  exact ⟨s,he,fun ops N p => (pageRun_spec ⟨_,h⟩ ops).1.rejected N p⟩

end DyadicRank.Sieve.Pinned.Discovery.Bitmap
