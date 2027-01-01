import MathProofs.HasseJump.CountWindowSize
import MathProofs.HasseJump.CountHistogramCost
import MathProofs.HasseJump.CountTemplateWidth

/-! # Treewidth cost of using a prepared window

The code size depends on the number of internal scores and the number
of requested scores. Only the readouts depend on the latter. The cost
of constructing the packet from the raw order is separate.
-/

namespace HasseJump.CountProgram.Window
open Sheets HasseTreedepth Param
open Builder (capacity bagBound)
open Guarded (factor capacity_le)
open Frontier.Transfer (listBudget)
open Frontier.Transfer.Traversal (universeIndex width_factor)
open Binary (Word)
noncomputable section

private abbrev Sizes := Poset × ℕ × ℕ × ℕ

private def scale (x : Sizes) :=
  Q (universeIndex (treewidth (HasseAdj x.1.code.rel))) +
    (x.1.code.N + x.2.1 + x.2.2.1 + x.2.2.2)

private def allowance (x : Sizes) :=
  budget x.1.code.N (bagBound x.1) x.2.1 x.2.2.1 + x.2.2.2 + 1

private theorem poly_list {a b : Sizes → ℕ} (p : PolyIn a scale) (q : PolyIn b scale) :
    PolyIn (fun x => listBudget (a x) (b x)) scale :=
  ((p.mul q).add p).add (PolyIn.const 1)

private theorem poly_allowance : PolyIn allowance scale := by
  have self : PolyIn scale scale := PolyIn.self
  have n : PolyIn (fun x : Sizes => x.1.code.N) scale :=
    self.mono fun x => by unfold scale; omega
  have h : PolyIn (fun x : Sizes => x.2.1) scale :=
    self.mono fun x => by unfold scale; omega
  have m : PolyIn (fun x : Sizes => x.2.2.1) scale :=
    self.mono fun x => by unfold scale; omega
  have u : PolyIn (fun x : Sizes => x.2.2.2) scale :=
    self.mono fun x => by unfold scale; omega
  have cap : PolyIn (fun x : Sizes => capacity (bagBound x.1)) scale :=
    self.mono fun x => (capacity_le (bagBound x.1)).trans (Nat.le_add_right _ _)
  have a := cap.mul h
  have s := ((PolyIn.const 2).mul (((PolyIn.const 2).mul n).add (PolyIn.const 1))).mul a
  have d := ((a.mul (a.mul a)).add a).add (PolyIn.const 1)
  have g := poly_list (n.mul n) (PolyIn.const 5)
  have prog := poly_list s (poly_list d ((g.add ((PolyIn.const 2).mul s)).add (PolyIn.const 6)))
  have out := poly_list m (poly_list a (s.add (PolyIn.const 5)))
  have rest := (g.add ((prog.add out).add (PolyIn.const 1))).add (PolyIn.const 1)
  exact ((((n.add (PolyIn.const 1)).add rest).add (PolyIn.const 1)).add u).add (PolyIn.const 1)

theorem prepared_time {M : CostModel} {A B : Type} [Code A] [Code B] {f : Packet × A → B}
    (run : PTS M f) :
    ∃ (t : Packet × A → ℕ) (C e : ℕ), M.Runs f t ∧
      ∀ (H : Finset ℤ) (P : Poset) (v : Weight (Fin P.code.N)), Spans v H →
      ∀ (zs : List ℤ) (u : A), t (packet H P v zs,u) ≤
        C * (factor P * (P.code.N + H.card + zs.length + csize u + 1))^e := by
  obtain ⟨t,r,c,d,cost⟩ := run.1
  have outer : PolyIn (fun i : ℕ => c * (i+1)^d) (fun i => i) := ⟨c,d,fun _ => le_rfl⟩
  obtain ⟨C,e,h⟩ := PolyIn.comp (f := allowance) outer poly_allowance
  refine ⟨t,C,e,r,?_⟩
  intro H P v span zs u
  let x : Sizes := (P,H.card,zs.length,csize u)
  have size : csize (packet H P v zs,u) ≤ allowance x := by
    rw [csize_prod]
    exact Nat.succ_le_succ (Nat.add_le_add_right (packet_size H P v span zs) _)
  refine (cost _).trans ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
    (Nat.succ_le_succ size) d)).trans ((h x).trans ?_))
  refine Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ _)
  let w := treewidth (HasseAdj P.code.rel)
  let z := P.code.N + H.card + zs.length + csize u
  change Q (universeIndex w) + z + 1 ≤ factor P * (z+1)
  refine le_trans ?_ (Nat.mul_le_mul_right (z+1) (width_factor w))
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_add,Nat.mul_one]
  omega

theorem histogram_time (M : CostModel) :
    ∃ (t : Packet × Word → ℕ) (C e : ℕ),
      M.Runs (fun q : Packet × Word => histogram q.1 q.2) t ∧
      ∀ (H : Finset ℤ) (P : Poset) (v : Weight (Fin P.code.N)), Spans v H →
      ∀ (zs : List ℤ) (u : Word), t (packet H P v zs,u) ≤
        C * (factor P * (P.code.N + H.card + zs.length + csize u + 1))^e :=
  prepared_time pts_histogram

theorem indexed_time (M : CostModel) :
    ∃ (t : Packet × ℕ × Bool × Word → ℕ) (C e : ℕ),
      M.Runs (fun q : Packet × ℕ × Bool × Word => indexed q.1 q.2.1 q.2.2.1 q.2.2.2) t ∧
      ∀ (H : Finset ℤ) (P : Poset) (v : Weight (Fin P.code.N)), Spans v H →
      ∀ (zs : List ℤ) (u : ℕ × Bool × Word), t (packet H P v zs,u) ≤
        C * (factor P * (P.code.N + H.card + zs.length + csize u + 1))^e :=
  prepared_time pts_indexed

end
end HasseJump.CountProgram.Window
