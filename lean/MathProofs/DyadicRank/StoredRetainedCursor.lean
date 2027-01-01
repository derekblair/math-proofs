import MathProofs.DyadicRank.StoredRetainedEntry

/-! A cursor assertion hides all packet lengths. Consuming the left
subtree exposes the right one at the returned address. -/
noncomputable section
namespace DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Archive.Retained
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
open Lookup (Packed)
variable {n q w s i x lo y r h : ℕ} [Fact q.Prime] {b : Bank} {o : Order (Fin n)}
  {G : Route.Input n} {f : Fin n → ℕ} {N : Rows} {js ks : List Job}

structure Cursor (q n w h r : ℕ) [Fact q.Prime] (N : Rows) (b : Bank)
    (js : List Job) (s : ℕ) : Prop where
  safe : ∀ j ∈ js, Safe n q h r N j
  packed : ∃ xs, Tape q n w N js xs ∧ Packed s w b xs

structure Checked (q r : ℕ) (G : Route.Input n) (f : Fin n → ℕ)
    (i x lo y : ℕ) (t : Packet) : Prop where
  rank : t.data.rank ≤ r
  holds : ∀ a c, (i ≤ f a ∧ f a < i+x) → (lo ≤ f c ∧ f c < lo+y) →
    Hier.entry (t.data.strip q f i lo) a c = Sparse.edge (ZMod q) G a c

theorem Cursor.pop (hc : Cursor q n w h r (Raw.positioned o G) b (task i x lo y :: js) s)
    (hf : Inverse o f) :
    let t := unpack s w x lo y b
    Checked q r G f i x lo y t ∧ Cursor q n w h r (Raw.positioned o G) b js t.next := by
  obtain ⟨_,ht,hp⟩ := hc.packed
  cases ht with
  | cons hv ht =>
    obtain ⟨ha,hb⟩ := Emit.packed_append.mp hp
    have he := (hv s b ha).2.1
    refine ⟨⟨rank_le hv ha (hc.safe _ List.mem_cons_self),entry hf hv ha⟩,
      fun j hj => hc.safe j (List.mem_cons_of_mem _ hj),_,ht,?_⟩
    change Packed (header s w (task i x lo y).size b).next w b _
    rwa [he]

theorem Cursor.skip (hc : Cursor q n w h r N b (js ++ ks) s) :
    Cursor q n w h r N b ks (scan w b js s).1 := by
  induction js generalizing s with
  | nil => exact hc
  | cons j js ih =>
    obtain ⟨_,ht,hp⟩ := hc.packed
    cases ht with
    | cons hv ht =>
      obtain ⟨ha,hb⟩ := Emit.packed_append.mp hp
      have he := (hv s b ha).2.1
      rw [scan,he]
      exact ih ⟨fun j hj => hc.safe j (List.mem_cons_of_mem _ hj),_,ht,hb⟩

theorem scan_append (w : ℕ) (b : Bank) (js ks : List Job) (s : ℕ) :
    (scan w b (js ++ ks) s).1 = (scan w b ks (scan w b js s).1).1 := by
  induction js generalizing s with
  | nil => rfl
  | cons j js ih => exact ih _

end DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Archive.Retained
