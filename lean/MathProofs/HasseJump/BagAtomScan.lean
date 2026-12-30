import MathProofs.HasseJump.BagAtomRun
import MathProofs.HasseJump.ExpressionScanCost

/-! # Stop at the true width

Each probe uses its own cutoff for both the leaf test and the word
length. There is no need to charge the potentially larger alphabet
at the separator algorithm's upper bound.
-/

namespace HasseJump.Frontier.Exact.Atoms
open HasseTreedepth Param Transfer.Traversal
open BagTree (shortBit pts_shortBit)

def probe (P : Poset) (k : ℕ) := shortBit P k (searchAt P k k)

def scan (P : Poset) := seek (probe P) P.code.N 0

def allowance (P : Poset) (k : ℕ) := (largest P k+2)^(k+1)

noncomputable def population (P : Poset) := largest P (treewidth (HasseAdj P.code.rel))

noncomputable def demand (P : Poset) := allowance P (treewidth (HasseAdj P.code.rel))

theorem width_population (P : Poset) : treewidth (HasseAdj P.code.rel) ≤ population P :=
  width_le P _ le_rfl

theorem allowance_mono (P : Poset) : Monotone (allowance P) := by
  intro i j h
  exact (Nat.pow_le_pow_left (Nat.add_le_add_right (mono P i j h) 2) (i+1)).trans
    (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.succ_le_succ h))

theorem success (P : Poset) : probe P (treewidth (HasseAdj P.code.rel)) = true :=
  (searchAt_iff P _ _ le_rfl).mpr le_rfl

theorem width_size (P : Poset) : treewidth (HasseAdj P.code.rel) ≤ P.code.N := by
  let G := HasseAdj P.code.rel
  have h := treewidthLE_of_treedepth (treedepthLE_card G)
  exact (Nat.sInf_le (s := {t | TreewidthLE G t}) h).trans
    (by rw [Fintype.card_fin]; exact Nat.sub_le _ _)

theorem scan_eq (P : Poset) : scan P = treewidth (HasseAdj P.code.rel) := by
  obtain ⟨lo,ok⟩ := seek_spec (probe P) P.code.N 0 _ (Nat.zero_le _)
    (by rw [Nat.zero_add]; exact width_size P) (success P)
  exact le_antisymm lo ((searchAt_iff P (scan P) (scan P) le_rfl).mp ok)

theorem step_time (M : CostModel) :
    ∃ t, M.Runs (fun q : Poset × ℕ × ℕ => nextGuess (probe q.1) q.2.1) t ∧
      PolyIn t (fun q => allowance q.1 q.2.1 + csize q) := by
  let B := fun q : Poset × ℕ × ℕ => largest q.1 q.2.1+2
  let E := fun q : Poset × ℕ × ℕ => q.2.1+1
  have b : PTS M B := (pts_largest PTS.fst PTS.snd.fst').add (PTS.const 2)
  have e : PTS M E := PTS.snd.fst'.add (PTS.const 1)
  have v : PTS M fun x : PowerPad B E => x.val := PTS.ident.recode fun _ => rfl
  have k := v.fst'.snd'.fst'
  have tape := pts_searchAt v.fst'.fst' k k (v.snd'.2.mono fun x =>
    x.property.trans (by rw [csize_nat]; exact Nat.le_succ _))
  have ok := (v.fst'.fst'.pair (k.pair tape)).comp pts_shortBit
  exact unpadPower (f := fun q : Poset × ℕ × ℕ => nextGuess (probe q.1) q.2.1) b e
    (pts_switch ok k (k.add (PTS.const 1)))

noncomputable def scale (P : Poset) := demand P + P.code.N

theorem scan_time (M : CostModel) : ∃ t, M.Runs scan t ∧ PolyIn t scale := by
  obtain ⟨t,run,cost⟩ := HasseJump.Clique.Search.Coded.seek_cost
    (ok := probe) (stop := fun P => treewidth (HasseAdj P.code.rel)) (budget := allowance)
    (pts_posetCode.comp pts_N) success allowance_mono (step_time M)
  have n : PolyIn (fun P : Poset => P.code.N) scale := PolyIn.self.mono fun _ => Nat.le_add_left _ _
  have order := PolyIn.comp (f := fun P : Poset => P) polyIn_csize_posets n
  have base : PolyIn demand scale := PolyIn.self.mono fun _ => Nat.le_add_right _ _
  exact ⟨t,run,PolyIn.comp (f := fun P : Poset => P) cost
    ((base.add (n.mono width_size)).add order)⟩

theorem with_scan {M : CostModel} {Y : Type} [Code Y] {f : Poset × ℕ → Y}
    (cost : ∃ t, M.Runs f t ∧ PolyIn t (fun q => (largest q.1 q.2+2)^(q.2+1) + csize q)) :
    ∃ t, M.Runs (fun P : Poset => f (P,scan P)) t ∧ PolyIn t scale := by
  obtain ⟨t,run,h⟩ := cost
  obtain ⟨u,find,g⟩ := scan_time M
  obtain ⟨v,copy,c⟩ := (PTS.ident (M := M) (α := Poset)).1
  have n : PolyIn (fun P : Poset => P.code.N) scale := PolyIn.self.mono fun _ => Nat.le_add_left _ _
  have order := PolyIn.comp (f := fun P : Poset => P) polyIn_csize_posets n
  have base : PolyIn demand scale := PolyIn.self.mono fun _ => Nat.le_add_right _ _
  have total := base.add ((order.add (n.add (PolyIn.const 1))).add (PolyIn.const 1))
  refine ⟨_,M.comp (M.pair copy find) run,
    ((PolyIn.comp (f := fun P : Poset => P) c order).add g).add
      (PolyIn.comp (f := fun P : Poset => (P,scan P)) h (total.mono fun P => ?_))⟩
  rw [scan_eq,csize_prod,csize_nat]
  exact Nat.add_le_add_left (Nat.add_le_add_right
    (Nat.add_le_add_left (Nat.succ_le_succ (width_size P)) _) _) _

end HasseJump.Frontier.Exact.Atoms
