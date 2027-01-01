import MathProofs.DyadicRank.TapeWords
import MathProofs.DyadicRank.Formula

/-! Price a complete word sweep, with an explicit stack of local frames.
The input file already holds canonical residues. The client prices its
initial conversion and the final scaling separately. -/
namespace DyadicRank.Tape.Words
open Bits
variable {I : Type} [DecidableEq I] {q b : ℕ}

def gradient (b q : ℕ) (r : I) (ps : Code I) (x : I → ℕ) :=
  let a := advance b q ps x []
  let y := rewind b q a.1 (fun j => if j = r then 1 else 0)
  (y.1,a.2+y.2)

theorem gradient_spec [Fact q.Prime] (hq : q ≤ 2^b) (r : I) (ps : Code I) (x : I → ZMod q) :
    let y := gradient b q r ps (regs x)
    y.1 = regs (stacked r ps x).2.1 ∧ y.2 ≤ ps.length*(3*price b) := by
  let u := fun j => if j = r then (1 : ZMod q) else 0
  have hu : (fun j => if j = r then 1 else 0) = regs u := by
    funext j
    by_cases h : j = r <;> simp [regs,u,h,ZMod.val_one'' (Fact.out : q.Prime).ne_one]
  have ht : (forward ps x []).2.length = ps.length := (storage ps x []).2.1
  obtain ⟨ha,hc⟩ := advance_spec hq ps x []
  obtain ⟨hy,hd⟩ := rewind_spec hq (forward ps x []).2 u 0
  rw [ht] at hd
  simp only [List.map_nil] at ha
  simp only [gradient,ha,hu]
  exact ⟨hy,(Nat.add_le_add hc hd).trans_eq (by ring)⟩

/-- Scratch addresses are disjoint from every input. This also gives
the complete frame count for a word execution, before the first pop. -/
theorem frame_count [Fact q.Prime] (hq : q ≤ 2^b) (a : Formula I) (x : I → ZMod q) :
    let y := advance b q (a.emit a.peak 0) (regs (Formula.initial a.peak x)) []
    y.1.length = a.size ∧ (y.1.map payload).sum ≤ 2*a.size := by
  let ps := a.emit a.peak 0
  let u := Formula.initial a.peak x
  have ha := (advance_spec hq ps u []).1
  obtain ⟨_,hl,hp⟩ := storage ps u []
  have he : ps.length = a.size := Formula.emit_length _ _ _
  have hf : ∀ e : Frame (Formula.File I a.peak) (ZMod q),
      payload (frame e) = payload e := by intro e; cases e <;> rfl
  simp only [List.map_nil] at ha
  change (advance b q ps (regs u) []).1.length = _ ∧
    ((advance b q ps (regs u) []).1.map payload).sum ≤ _
  rw [ha,List.length_map,List.map_map]
  refine ⟨hl.trans he,?_⟩
  simpa only [Function.comp_def,hf,he,List.map_nil,List.sum_nil,Nat.add_zero] using hp

def allWords (b q : ℕ) (a : Formula I) (x : I → ℕ) :=
  let u : Formula.File I a.peak → ℕ := Sum.elim x (fun _ => 0)
  let y := gradient b q (Formula.slot I a.peak 0) (a.emit a.peak 0) u
  (fun i => times b q (x i) b (y.1 (.inl i)),y.2)

theorem allWords_spec [Fact q.Prime] (hq : q ≤ 2^b) (a : Formula I) (x : I → ZMod q) :
    let y := allWords b q a (regs x)
    y.2 ≤ a.size*(3*price b) ∧ ∀ i, y.1 i = (((a.all x).1 i).val,productCost b) := by
  let r := Formula.slot I a.peak 0
  let ps := a.emit a.peak 0
  let u := Formula.initial a.peak x
  have hu : (Sum.elim (regs x) (fun _ => 0) : Formula.File I a.peak → ℕ) = regs u := by
    funext j
    cases j <;> simp [regs,u,Formula.initial]
  obtain ⟨hy,hc⟩ := gradient_spec hq r ps u
  have he : ps.length = a.size := Formula.emit_length _ _ _
  rw [he] at hc
  simp only [allWords,hu]
  refine ⟨hc,fun i => ?_⟩
  change times b q (x i).val b ((gradient b q r ps (regs u)).1 (.inl i)) = _
  rw [hy]
  exact times_spec b hq (x i) ((stacked r ps u).2.1 (.inl i))

end DyadicRank.Tape.Words
