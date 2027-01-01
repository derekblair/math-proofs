import MathProofs.HasseJump.BagTableCost
import MathProofs.HasseJump.BagMinimum

/-! # Charging all rounds and all allowances

Padding is needed only for the ternary key list. The final machine
produces its own padding from the vertex count.
-/

namespace HasseJump.Frontier.Exact
open HasseTreedepth Param BagTree Transfer.Traversal

variable {M : CostModel} {A : Type} [Code A] {P : A → Poset} {K : A → ℕ}

theorem pts_finalBank (p : PTS M P) (k : PTS M K)
    (power : PolyIn (fun x => 3^(P x).code.N) csize) :
    PTS M fun x => bank (P x) (K x) ((P x).code.N+1) := by
  have n := (p.comp pts_posetCode).comp pts_N
  have pn : PolyIn (fun x => (P x).code.N) csize := n.2.mono fun _ => by simp
  have keys := pts_assignments (PTS.range' n) (by simpa only [List.length_range] using power)
  have op : PTS M fun q : A × Bank × ℕ =>
      nextBank (P q.1) (K q.1) (assignments (List.range (P q.1).code.N)) q.2.1 :=
    ((pts_up p).pair ((pts_up k).pair ((pts_up keys).pair PTS.snd.fst'))).comp pts_nextBank
  have ticks := PTS.range' (n.add (PTS.const 1))
  refine (pts_foldl_gen op PTS.ident (PTS.const []) ticks (bankSpace_poly pn power) ?_).of_eq
    fun x => ?_
  · intro x i _
    change csize (((List.range ((P x).code.N+1)).take i).foldl
      (fun d _ => nextBank (P x) (K x) (assignments (List.range (P x).code.N)) d) []) ≤ _
    rw [fold_ticks]
    exact bank_size (P x) (K x) _
  · change bank (P x) (K x) ((P x).code.N+1) =
      (List.range ((P x).code.N+1)).foldl
        (fun d _ => nextBank (P x) (K x) (assignments (List.range (P x).code.N)) d) []
    rw [fold_ticks,List.length_range,bank]

theorem pts_probe (p : PTS M P) (k : PTS M K)
    (power : PolyIn (fun x => 3^(P x).code.N) csize) :
    PTS M fun x => probe (P x) (K x) :=
  pts_pick (p := fun x => shortBit (P x) (K x)) (pts_finalBank p k power)
    (((pts_up p).pair ((pts_up k).pair PTS.snd)).comp pts_shortBit)

theorem pts_leastWidth (p : PTS M P) (power : PolyIn (fun x => 3^(P x).code.N) csize) :
    PTS M fun x => leastWidth (P x) := by
  have n := (p.comp pts_posetCode).comp pts_N
  have next : PolyIn (fun q : A × ℕ => 3^(P q.1).code.N) csize :=
    PolyIn.comp (f := Prod.fst) power (PTS.fst (M := M)).2
  have w := pts_probe (P := fun q : A × ℕ => P q.1) (K := Prod.snd) (pts_up p) PTS.snd next
  have test := ((pts_up p).pair (PTS.snd.pair w)).comp pts_shortBit
  exact PTS.length' (PTS.filter₂ (P := fun x => fails (P x)) (PTS.range' n) test.not')

theorem pts_minimum_of_power (p : PTS M P) (power : PolyIn (fun x => 3^(P x).code.N) csize) :
    PTS M fun x => minimum (P x) := by
  have k := pts_leastWidth p power
  exact k.pair (pts_probe p k power)

abbrev Pad := PowerPad (fun _ : Poset => 3) (fun P => P.code.N)

theorem pts_minimum : PTS M fun q : Pad => minimum q.val.1 := by
  have v : PTS M fun q : Pad => q.val := PTS.ident.recode fun _ => rfl
  have power : PolyIn (fun q : Pad => 3^q.val.1.code.N) csize :=
    v.snd'.2.mono fun q => q.property.trans (by rw [csize_nat]; exact Nat.le_succ _)
  exact pts_minimum_of_power v.fst' power

theorem minimum_time (M : CostModel) :
    ∃ t, M.Runs minimum t ∧ PolyIn t (fun P => 3^P.code.N + P.code.N) := by
  obtain ⟨t,run,cost⟩ := unpadPower (M := M) (f := minimum) (PTS.const 3)
    (pts_posetCode.comp pts_N) pts_minimum
  let s := fun P : Poset => 3^P.code.N + P.code.N
  have self : PolyIn s s := PolyIn.self
  have n : PolyIn (fun P => P.code.N) s := self.mono fun _ => Nat.le_add_left _ _
  have order := PolyIn.comp (f := fun P : Poset => P) polyIn_csize_posets n
  exact ⟨t,run,PolyIn.comp (f := fun P : Poset => P) cost
    ((self.add order).mono fun P => Nat.add_le_add_right (Nat.le_add_right _ _) _)⟩

end HasseJump.Frontier.Exact
