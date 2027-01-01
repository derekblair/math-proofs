import MathProofs.DyadicRank.StoredWalkStream

/-! Follow the scalar and marked component at every live address.
The product rule permits two reads from the same operand. -/
noncomputable section
namespace DyadicRank.StoredWalk
open StoredBit StoredUniform
variable {p n : ℕ} (q : ℕ) (w : Site p n → ℤ) (i : Site p n)

theorem translate_read (t : Code) (h : legal (base p n) t) {j : ℕ}
    (hj : live (base p n) t j) :
    let u := translate q w t
    let a := read Jet.op (load (Jet.mark w i)) (base p n) t j
    Stream.values u j = (a.1 : ZMod q) ∧ Stream.mark (port i) u j = (a.2 : ZMod q) := by
  induction t generalizing j with
  | nil => exact (seed_spec q w i hj).2
  | cons g t ih =>
    rw [live] at hj
    rcases hj with rfl | hj
    · obtain ⟨hx, dx⟩ := ih h.1 h.2.1
      obtain ⟨hy, dy⟩ := ih h.1 h.2.2
      cases g with
      | mk c x y =>
        cases c <;>
          simp [translate, Stream.values, Stream.mark, Stream.dst, Stream.eval, Stream.diff,
            Stream.recOf, cursor_eq, opOf, Heap.result, differential, gains, read,
            Jet.op, Jet.plus, Jet.times, hx, hy, dx, dy]
    · have hl := live_eq q w t hj
      simp only [translate, Stream.old_value hl, Stream.old_mark hl,
        (prior Jet.op (load (Jet.mark w i)) hj g).2]
      exact ih h.1 hj

theorem translate_mod (t : Code) (h : legal (base p n) t) {j : ℕ}
    (hj : live (base p n) t j) :
    let a := read (modular q) (fun x => reduce q (load (Jet.mark w i) x)) (base p n) t j
    Stream.values (translate q w t) j = (a.1 : ZMod q) ∧
      Stream.mark (port i) (translate q w t) j = (a.2 : ZMod q) := by
  dsimp only
  rw [read_reduce]
  simp only [reduce, ZMod.intCast_mod]
  exact translate_read q w i t h hj

theorem translate_source (N : Graph n) (ws : List (List ℕ)) {a : List ℕ} (ha : a ∈ ws) :
    let t := compile p N ws
    let u := translate q w t.code
    source t a ∈ Stream.live u ∧ Stream.mark (port i) u (source t a) =
      (Jet.pinned w i (words N (decode p a)) : ZMod q) := by
  obtain ⟨hl,hm⟩ := source_spec q N ws ha w i
  have ht := (prefix_spec (p := p) q N ws).1
  exact ⟨live_eq q w _ hl, (translate_mod q w i _ ht hl).2.trans
    ((congrArg (Int.cast : ℤ → ZMod q) hm).trans (ZMod.intCast_mod _ q))⟩

end DyadicRank.StoredWalk
