import MathProofs.DyadicRank.StoredPassClear

/-! The normal is written to the final output slot before any
square entry changes. Older output slots are left intact. -/
namespace DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine
open Site Action Code

def normalRow (q a b i z : ℕ) := loop (fun y =>
  read (mat (i*a+y)) fun t => write (record (b+1+y))
    (t * power q (Batch.bits q) z (q-2) % q) (done ())) (List.range a)

def rowLog (a b i : ℕ) := (List.range a).flatMap fun y =>
  [rd (mat (i*a+y)), wr (record (b+1+y))]

variable {q w a b i j r : ℕ} {h g u : Store} {m v : Array ℕ}

theorem normal_spec (hq : 0 < q) (hw : q ≤ 2^w) (hm : Square a h m)
    (hi : i < a) (b : ℕ) (v : Array ℕ) :
    ∃ g, Steps w (normalRow q a b i (cell v i)) h () g (rowLog a b i) ∧
      Norm a b g (normalize q a m v i) ∧
      (∀ s, (∀ y < a, s ≠ record (b+1+y)) → g s = h s) := by
  unfold normalRow rowLog Norm
  refine sweep (fun y => record (b+1+y)) _ _ _
    (fun _ _ e => Nat.add_left_cancel (Site.record.inj e)) ?_
  intro y hy u hu
  refine .get (.put ((Nat.mod_lt _ hq).trans_le hw) ?_)
  rw [hu (mat _) (.inl (by simp)),hm _ (hit_key_lt (le_refl _) hi hy),normalize,read_cell _ _ hy]
  exact .stop

structure Fixed (r a : ℕ) (h g : Store) : Prop where
  keys : ∀ k, g (key k) = h (key k)
  names : ∀ i, g (Site.pool i) = h (Site.pool i)
  ids : ∀ l < r, g (idSlot l) = h (idSlot l)
  records : ∀ k < r*(a+1), g (record k) = h (record k)

theorem Fixed.join (x : Fixed r a h g) (y : Fixed r a g u) : Fixed r a h u :=
  ⟨fun k => (y.keys k).trans (x.keys k),fun k => (y.names k).trans (x.names k),
    fun l hl => (y.ids l hl).trans (x.ids l hl),
    fun k hk => (y.records k hk).trans (x.records k hk)⟩

theorem Fixed.prev (x : Fixed (r+1) a h g) : Fixed r a h g :=
  ⟨x.keys,x.names,fun l hl => x.ids l (Nat.lt_succ_of_lt hl),
    fun k hk => x.records k (by rw [Nat.succ_mul]; omega)⟩

theorem Local.fixed (x : Local a h g) (r : ℕ) : Fixed r a h g :=
  ⟨fun _ => x _ (by simp),fun _ => x _ (by simp),
    fun _ _ => x _ (by simp),fun _ _ => x _ (by simp)⟩

structure Entry (a r : ℕ) (g : Store) (x : ℕ) (e : Record) : Prop where
  name : g (idSlot r) = x
  target : g (record (r*(a+1))) = e.target
  normal : Norm a (r*(a+1)) g e.norm

theorem Entry.keep {e : Record} {x : ℕ} (he : Entry a r h x e)
    (hf : Fixed (r+1) a h g) : Entry a r g x e := by
  refine ⟨(hf.ids _ (Nat.lt_succ_self r)).trans he.name,
    (hf.records _ (by rw [Nat.succ_mul]; omega)).trans he.target, fun y hy => ?_⟩
  exact (hf.records _ (by rw [Nat.succ_mul]; omega)).trans (he.normal y hy)

def commit (q a r i j : ℕ) : Code Unit :=
  let b := r*(a+1)
  read (Site.pool i) fun x => write (idSlot r) x (write (record b) j (
    read (sampleCell i) fun z =>
      seq (fun _ => loop (eraseCell q a b) (List.range (a*a))) (normalRow q a b i z)))

end DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine
