import MathProofs.HasseJump.BagActiveCost
import MathProofs.HasseJump.BagAdaptiveTime

/-! # Exact minimum-width search exponential only in the nonisolates -/

namespace HasseJump.Frontier.Exact.Active
open HasseTreedepth Param BagTree Transfer.Traversal

variable {M : CostModel} {A : Type} [Code A] {P : A → Poset} {K : A → ℕ}

theorem pts_searchAt (p : PTS M P) (k : PTS M K)
    (power : PolyIn (fun x => 3^(vertices (P x)).length) csize) :
    PTS M fun x => searchAt (P x) (K x) := by
  have choices := PTS.map₂ (F := fun x w => expand (P x) w) (pts_table p k power)
    (((pts_up p).pair PTS.snd).comp pts_expand)
  exact pts_pick (p := fun x => shortBit (P x) (K x)) choices
    (((pts_up p).pair ((pts_up k).pair PTS.snd)).comp pts_shortBit)

theorem pts_least (p : PTS M P)
    (power : PolyIn (fun x => 3^(vertices (P x)).length) csize) :
    PTS M fun x => least (P x) := by
  have n := (p.comp pts_posetCode).comp pts_N
  have next : PolyIn (fun q : A × ℕ => 3^(vertices (P q.1)).length) csize :=
    PolyIn.comp (f := Prod.fst) power (PTS.fst (M := M)).2
  have w := pts_searchAt (P := fun q : A × ℕ => P q.1) (K := Prod.snd) (pts_up p) PTS.snd next
  have test := ((pts_up p).pair (PTS.snd.pair w)).comp pts_shortBit
  exact PTS.length' (PTS.filter₂ (P := fun x => reject (P x)) (PTS.range' n) test.not')

theorem pts_bestTape (p : PTS M P)
    (power : PolyIn (fun x => 3^(vertices (P x)).length) csize) :
    PTS M fun x => bestTape (P x) := by
  have k := pts_least p power
  exact k.pair (pts_searchAt p k power)

abbrev ActivePad := PowerPad (fun _ : Poset => 3) (fun P => (vertices P).length)

theorem pts_padded : PTS M fun q : ActivePad => bestTape q.val.1 := by
  have v : PTS M fun q : ActivePad => q.val := PTS.ident.recode fun _ => rfl
  have power : PolyIn (fun q : ActivePad => 3^(vertices q.val.1).length) csize :=
    v.snd'.2.mono fun q => q.property.trans (by rw [csize_nat]; exact Nat.le_succ _)
  exact pts_bestTape v.fst' power

variable (M)

theorem bestTape_time :
    ∃ t, M.Runs bestTape t ∧ PolyIn t (fun P => 3^(vertices P).length + P.code.N) := by
  obtain ⟨t,run,cost⟩ := unpadPower (M := M) (f := bestTape) (PTS.const 3)
    (PTS.length' pts_vertices) pts_padded
  let s := fun P : Poset => 3^(vertices P).length + P.code.N
  have self : PolyIn s s := PolyIn.self
  have n : PolyIn (fun P => P.code.N) s := self.mono fun _ => Nat.le_add_left _ _
  have order := PolyIn.comp (f := fun P : Poset => P) polyIn_csize_posets n
  exact ⟨t,run,PolyIn.comp (f := fun P : Poset => P) cost
    ((self.add order).mono fun P => Nat.add_le_add_right (Nat.le_add_right _ _) _)⟩

theorem joint_time :
    ∃ time, M.Runs joint time ∧ PolyIn time (fun P =>
      Q (universeIndex (treewidth (HasseAdj P.code.rel))) + (3^(vertices P).length + P.code.N)) := by
  obtain ⟨u,C,e,left,hu⟩ := jumpResult_time M
  obtain ⟨v,search,hv⟩ := guess_time M
  obtain ⟨z,right,hz⟩ := bestTape_time M
  let R := fun P : Poset => Q (universeIndex (treewidth (HasseAdj P.code.rel)))
  let s := fun P : Poset => R P + (3^(vertices P).length + P.code.N)
  have self : PolyIn s s := PolyIn.self
  have n : PolyIn (fun P => P.code.N) s := self.mono fun P =>
    (Nat.le_add_left P.code.N (3^(vertices P).length)).trans (Nat.le_add_left _ (R P))
  have r : PolyIn R s := self.mono fun _ => Nat.le_add_right _ _
  have order := PolyIn.comp (f := fun P : Poset => P) polyIn_csize_posets n
  have product := (r.add (PolyIn.const 1)).mul (n.add (PolyIn.const 1))
  have power : PolyIn (fun i : ℕ => C * i^e) id :=
    ⟨C,e,fun i => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ i) _)⟩
  have l : PolyIn u s := (PolyIn.comp
    (f := fun P => (R P + 1)*(P.code.N+1)) power product).mono hu
  have g : PolyIn v s := by
    refine PolyIn.comp (f := fun P : Poset => P) hv (((r.add r).add order).mono fun P => ?_)
    exact Nat.add_le_add_right (Nat.add_le_add (guess_budget P).2.1 (guess_budget P).2.2) _
  have b : PolyIn z s := PolyIn.comp (f := fun P : Poset => P) hz
    (self.mono fun _ => Nat.le_add_left _ _)
  exact ⟨_,M.pair left (M.pair search right),l.add (g.add b)⟩

end HasseJump.Frontier.Exact.Active
