import MathProofs.HasseJump.BagDistrictRun

/-! # Automatic search with a power of the largest component size

The polynomial degree in the displayed sum is independent of width.
The extra power uses only the order's largest Hasse component.
-/

namespace HasseJump.Frontier.Exact.District
open HasseTreedepth Param Transfer.Traversal
open Slices (ceiling)

def automaticJoint (P : Poset) := joint P (ceiling (guess P.code))

theorem automaticJoint_spec (P : Poset) :
    let s := automaticJoint P
    verdict P s = (true,true) ∧ s.1 = jumpResult P ∧
      s.2.1 = guess P.code ∧ s.2.2.1 = treewidth (HasseAdj P.code.rel) ∧
      s.2.2.2.length = 2*P.code.N+1 :=
  joint_spec P (ceiling (guess P.code)) ((decompose_bounds P).2.1.trans (decompose_bounds P).2.2.1)

noncomputable def scale (P : Poset) :=
  let w := treewidth (HasseAdj P.code.rel)
  Q (universeIndex w) + (Blocks.largest P+1)^(5*(w+1)+1) + P.code.N

private theorem size_bounds :
    PolyIn (fun P : Poset => P.code.N) scale ∧
    PolyIn (fun P : Poset => Q (universeIndex (treewidth (HasseAdj P.code.rel)))) scale ∧
    PolyIn (fun P : Poset => (Blocks.largest P+1)^(ceiling (treewidth (HasseAdj P.code.rel))+1)) scale := by
  have self : PolyIn scale scale := PolyIn.self
  refine ⟨self.mono ?_,self.mono ?_,self.mono ?_⟩
  · intro P
    exact Nat.le_add_left _ _
  · intro P
    exact le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
  · intro P
    exact le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)

private theorem guess_bound (M : CostModel) :
    ∃ v, M.Runs (fun P : Poset => guess P.code) v ∧ PolyIn v scale := by
  obtain ⟨v,search,hv⟩ := guess_time M
  obtain ⟨n,r,_⟩ := size_bounds
  have order := PolyIn.comp (f := fun P : Poset => P) polyIn_csize_posets n
  refine ⟨v,search,PolyIn.comp (f := fun P : Poset => P) hv
    (((r.add r).add order).mono fun P : Poset => ?_)⟩
  exact Nat.add_le_add_right (Nat.add_le_add (guess_budget P).2.1 (guess_budget P).2.2) _

theorem with_guess {M : CostModel} {Y : Type} [Code Y] {f : Poset × ℕ → Y}
    (cost : ∃ t, M.Runs f t ∧ PolyIn t (fun q => (Blocks.largest q.1+1)^(q.2+1) + csize q)) :
    ∃ t, M.Runs (fun P : Poset => f (P,ceiling (guess P.code))) t ∧ PolyIn t scale := by
  obtain ⟨z,right,hz⟩ := cost
  obtain ⟨v,search,g⟩ := guess_bound M
  obtain ⟨a,copy,ha⟩ := (PTS.ident (M := M) (α := Poset)).1
  have lim : PTS M ceiling := (PTS.const 5).mul (PTS.ident.add (PTS.const 1))
  obtain ⟨b,scaleRun,hb⟩ := lim.1
  obtain ⟨n,r,d⟩ := size_bounds
  let pack := fun P : Poset => (P,ceiling (guess P.code))
  have order := PolyIn.comp (f := fun P : Poset => P) polyIn_csize_posets n
  have init : PolyIn a scale := PolyIn.comp (f := fun P : Poset => P) ha order
  have t : PolyIn (fun P : Poset => csize (guess P.code)) scale :=
    (r.add (PolyIn.const 1)).mono fun P : Poset => by
      rw [csize_nat]
      exact Nat.succ_le_succ (guess_budget P).2.2
  have scaled := PolyIn.comp (f := fun P : Poset => guess P.code) hb t
  have limit := PolyIn.comp (f := fun P : Poset => guess P.code) lim.2 t
  have final : PolyIn (fun P : Poset => z (pack P)) scale := by
    refine PolyIn.comp (f := pack) hz
      ((d.add ((order.add limit).add (PolyIn.const 1))).mono fun P : Poset => ?_)
    change (Blocks.largest P+1)^(ceiling (guess P.code)+1) + csize (P,ceiling (guess P.code)) ≤
      (Blocks.largest P+1)^(ceiling (treewidth (HasseAdj P.code.rel))+1) +
        (csize P + csize (ceiling (guess P.code)) + 1)
    rw [csize_prod]
    exact Nat.add_le_add_right (Nat.pow_le_pow_right (Nat.succ_pos _)
      (Nat.succ_le_succ (Nat.mul_le_mul_left 5 (Nat.succ_le_succ (guess_spec P).1)))) _
  exact ⟨_,M.comp (M.pair copy (M.comp search scaleRun)) right,(init.add (g.add scaled)).add final⟩

theorem automaticJoint_time (M : CostModel) :
    ∃ time, M.Runs automaticJoint time ∧ PolyIn time scale := by
  obtain ⟨u,C,e,left,hu⟩ := jumpResult_time M
  obtain ⟨v,search,g⟩ := guess_bound M
  obtain ⟨z,right,hz⟩ := with_guess (cutoff_time M)
  obtain ⟨n,r,_⟩ := size_bounds
  have product := (r.add (PolyIn.const 1)).mul (n.add (PolyIn.const 1))
  have power : PolyIn (fun i : ℕ => C * i^e) id :=
    ⟨C,e,fun i => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ i) _)⟩
  have l : PolyIn u scale := (PolyIn.comp (f := fun P : Poset =>
    (Q (universeIndex (treewidth (HasseAdj P.code.rel))) + 1)*(P.code.N+1)) power product).mono hu
  exact ⟨_,M.pair left (M.pair search right),l.add (g.add hz)⟩

end HasseJump.Frontier.Exact.District
