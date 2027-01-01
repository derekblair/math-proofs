import MathProofs.DyadicRank.ElasticLive

/-! Arbitrarily many operations from an empty store. The persistent
array length is exactly the peak live count times the stride. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap.Elastic
open Arena (Word)
variable {w i : ℕ} {s : Store w}

inductive Op (w : ℕ) where
  | put (x : Word w)
  | drop (i : ℕ)

def step (s : Store w) : Op w → Store w
  | .put x => s.insert x
  | .drop j => (s.retire j).2

def run (s : Store w) (ops : List (Op w)) := ops.foldl step s

def peak (s : Store w) : List (Op w) → ℕ
  | [] => s.live.card
  | op :: ops => max s.live.card (peak (step s op) ops)

theorem step_spec (h : s.Fits) (op : Op w) :
    (step s op).Fits ∧ (step s op).count = max s.count (step s op).live.card ∧
      ∀ j, s.read j ≠ none → op ≠ .drop j → (step s op).read j = s.read j := by
  cases op with
  | put x =>
    obtain ⟨hf,_,ha,_⟩ := insert_spec h x
    refine ⟨hf,insert_peak h x,?_⟩
    intro j hj _
    exact ha j (fun e => hj (by rw [e]; exact (next_spec s).2.1))
  | drop k =>
    obtain ⟨hf,hc,_,ha,_⟩ := retire_spec h k
    refine ⟨hf,?_,fun j _ hn => ha j (fun e => hn (by rw [e]))⟩
    exact hc.trans (max_eq_left ((live_le (s.retire k).2).trans_eq hc)).symm

theorem run_peak (h : s.Fits) (ops : List (Op w)) :
    (run s ops).Fits ∧ (run s ops).count = max s.count (peak s ops) := by
  induction ops generalizing s with
  | nil => exact ⟨h,(max_eq_left (live_le s)).symm⟩
  | cons op ops ih =>
    obtain ⟨hf,hc,_⟩ := step_spec h op
    obtain ⟨hu,he⟩ := ih hf
    have hl := live_le s
    have hp : (step s op).live.card ≤ peak (step s op) ops := by
      cases ops with
      | nil => exact le_rfl
      | cons _ _ => exact le_max_left _ _
    refine ⟨hu,he.trans ?_⟩
    rw [peak]
    omega

theorem run_size (ops : List (Op w)) :
    (run (empty w) ops).bits.size = peak (empty w) ops * (w+1) := by
  obtain ⟨hf,hc⟩ := run_peak (empty_fits w) ops
  have h : (run (empty w) ops).count = peak (empty w) ops := by simpa [empty] using hc
  exact Eq.trans hf (congrArg (start w) h)

theorem held (h : s.Fits) (hi : s.read i ≠ none) (ops : List (Op w))
    (hn : Op.drop i ∉ ops) : (run s ops).read i = s.read i := by
  induction ops generalizing s with
  | nil => rfl
  | cons op ops ih =>
    obtain ⟨hf,_,ha⟩ := step_spec h op
    have he := ha i hi (fun e => hn (List.mem_cons.mpr (Or.inl e.symm)))
    have hb : (step s op).read i ≠ none := by rw [he]; exact hi
    exact (ih hf hb (fun e => hn (List.mem_cons_of_mem _ e))).trans he

end DyadicRank.Sieve.Pinned.Discovery.Bitmap.Elastic
