import MathProofs.DyadicRank.BitmapRecovery

/-! Suspend a reader through a finite trace of acquire and release
attempts. The trace projects onto heap state only. The client retains
each successful query's own inputs and accounting totals. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap
open Route (Input)
open Reservation (request)
variable {n p i : ℕ} {a : Heap n} {N : Input n} {t : Ticket n}

inductive Op (n : ℕ) where
  | put (index : ℕ) (rows : Input n) (arity : ℕ)
  | drop (index : ℕ)

def Op.index : Op n → ℕ
  | .put j _ _ => j
  | .drop j => j

def nextHeap (a : Heap n) : Op n → Heap n
  | .put j rows q => (acquire a j rows q).2
  | .drop j => (release a j).2

theorem Keeps.refl (a : Heap n) (i : ℕ) : Keeps a a i :=
  ⟨rfl,fun _ _ _ _ _ => rfl,fun _ _ _ _ _ => rfl⟩

theorem next_spec (ha : Valid a) (op : Op n) (hi : i ≠ op.index) :
    Valid (nextHeap a op) ∧ Keeps a (nextHeap a op) i := by
  cases op with
  | put j rows q =>
    by_cases h : Available a j (request rows q)
    · obtain ⟨b,s,he,hp,_⟩ := acquire_spec ha h
      rw [nextHeap,he]
      exact ⟨hp.valid,hp.others i hi⟩
    · rw [nextHeap,(acquire_reject ha j rows q).mpr h]
      exact ⟨ha,Keeps.refl _ _⟩
  | drop j =>
    cases h : slot a j with
    | none =>
      rw [nextHeap,(release_reject a j).mpr h]
      exact ⟨ha,Keeps.refl _ _⟩
    | some s =>
      obtain ⟨he,hf⟩ := release_spec ha h
      rw [nextHeap,he]
      exact ⟨hf.valid,hf.others i hi⟩

theorem trace_spec (ha : Valid a) (ops : List (Op n)) (hi : ∀ op ∈ ops, i ≠ op.index) :
    Valid (ops.foldl nextHeap a) ∧ Keeps a (ops.foldl nextHeap a) i := by
  induction ops generalizing a with
  | nil => exact ⟨ha,Keeps.refl _ _⟩
  | cons op ops ih =>
    obtain ⟨hv,hk⟩ := next_spec ha op (hi op (by simp))
    obtain ⟨hu,ht⟩ := ih hv (fun q hq => hi q (List.mem_cons_of_mem _ hq))
    exact ⟨hu,hk.trans ht⟩

theorem Resident.after (h : Resident a i t N p) (ha : Valid a)
    (ops : List (Op n)) (hi : ∀ op ∈ ops, i ≠ op.index)
    (σ : PrimeTable.Screening) (o : Order (Fin n)) (hn : ∀ x, x ∉ N x)
    (M : ℕ) (w : Rows n p) (hm : 1 ≤ M) (hw : ∀ j, small M (w j))
    (old : InitialBank (WordSieve.bound n M p)) :
    let b := ops.foldl nextHeap a
    ∃ y, resume b i σ M w old (fees N p) = some y ∧
      y.1 = (fun j => entry N w j.1 j.2) ∧
      y.2 + reservationSaving N p ≤ reservationLimit σ N M p + limit b := by
  obtain ⟨hv,hk⟩ := trace_spec ha ops hi
  exact (h.keep hk).result hv σ o hn M w hm hw old

end DyadicRank.Sieve.Pinned.Discovery.Bitmap
