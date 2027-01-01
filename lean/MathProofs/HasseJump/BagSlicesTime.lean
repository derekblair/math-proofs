import MathProofs.HasseJump.BagSlicesGuard

/-! # One exact algorithm from the order alone

Use the automatic guess to determine the cutoff. The machine and the
polynomial degree in the padded size are independent of the width.
The exponent of the vertex count still depends on the width.
-/

namespace HasseJump.Frontier.Exact.Slices
open HasseTreedepth Param Transfer.Traversal

def ceiling (t : ℕ) := 5*(t+1)

def automaticJoint (P : Poset) := joint P (ceiling (guess P.code))

theorem automaticJoint_spec (P : Poset) :
    let s := automaticJoint P
    verdict P s = (true,true) ∧ s.1 = jumpResult P ∧
      s.2.1 = guess P.code ∧ s.2.2.1 = treewidth (HasseAdj P.code.rel) ∧
      s.2.2.2.length = 2*P.code.N+1 :=
  joint_spec P (ceiling (guess P.code)) ((decompose_bounds P).2.1.trans (decompose_bounds P).2.2.1)

theorem automaticJoint_time (M : CostModel) :
    ∃ time, M.Runs automaticJoint time ∧ PolyIn time (fun P =>
      let w := treewidth (HasseAdj P.code.rel)
      Q (universeIndex w) + (P.code.N+1)^(5*(w+1)+1) + P.code.N) := by
  obtain ⟨u,C,e,left,hu⟩ := jumpResult_time M
  obtain ⟨v,search,hv⟩ := guess_time M
  obtain ⟨z,right,hz⟩ := cutoff_time M
  obtain ⟨a,copy,ha⟩ := (PTS.ident (M := M) (α := Poset)).1
  have lim : PTS M ceiling := (PTS.const 5).mul (PTS.ident.add (PTS.const 1))
  obtain ⟨b,scale,hb⟩ := lim.1
  let w := fun P : Poset => treewidth (HasseAdj P.code.rel)
  let R := fun P : Poset => Q (universeIndex (w P))
  let D := fun P : Poset => (P.code.N+1)^(ceiling (w P)+1)
  let s := fun P : Poset => R P + D P + P.code.N
  let pack := fun P : Poset => (P,ceiling (guess P.code))
  have self : PolyIn s s := PolyIn.self
  have n : PolyIn (fun P => P.code.N) s := self.mono fun P => by unfold s; omega
  have r : PolyIn R s := self.mono fun P => by unfold s; omega
  have d : PolyIn D s := self.mono fun P => by unfold s; omega
  have order := PolyIn.comp (f := fun P : Poset => P) polyIn_csize_posets n
  have product := (r.add (PolyIn.const 1)).mul (n.add (PolyIn.const 1))
  have power : PolyIn (fun i : ℕ => C * i^e) id :=
    ⟨C,e,fun i => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ i) _)⟩
  have l : PolyIn u s := (PolyIn.comp
    (f := fun P => (R P + 1)*(P.code.N+1)) power product).mono hu
  have g : PolyIn v s := by
    refine PolyIn.comp (f := fun P : Poset => P) hv (((r.add r).add order).mono fun P => ?_)
    exact Nat.add_le_add_right (Nat.add_le_add (guess_budget P).2.1 (guess_budget P).2.2) _
  have init : PolyIn a s := PolyIn.comp (f := fun P : Poset => P) ha order
  have t : PolyIn (fun P => csize (guess P.code)) s :=
    (r.add (PolyIn.const 1)).mono fun P => by
      rw [csize_nat]
      exact Nat.succ_le_succ (guess_budget P).2.2
  have scaled := PolyIn.comp (f := fun P : Poset => guess P.code) hb t
  have limit := PolyIn.comp (f := fun P : Poset => guess P.code) lim.2 t
  have final : PolyIn (fun P => z (pack P)) s := by
    refine PolyIn.comp (f := pack) hz
      ((d.add ((order.add limit).add (PolyIn.const 1))).mono fun P => ?_)
    change (P.code.N+1)^(ceiling (guess P.code)+1) + csize (P,ceiling (guess P.code)) ≤
      (P.code.N+1)^(ceiling (w P)+1) + (csize P + csize (ceiling (guess P.code)) + 1)
    rw [csize_prod]
    exact Nat.add_le_add_right (Nat.pow_le_pow_right (Nat.succ_pos _)
      (Nat.succ_le_succ (Nat.mul_le_mul_left 5 (Nat.succ_le_succ (guess_spec P).1)))) _
  exact ⟨_,M.pair left (M.pair search (M.comp (M.pair copy (M.comp search scale)) right)),
    l.add (g.add ((init.add (g.add scaled)).add final))⟩

end HasseJump.Frontier.Exact.Slices
