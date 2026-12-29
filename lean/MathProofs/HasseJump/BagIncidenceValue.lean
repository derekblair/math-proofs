import MathProofs.HasseJump.BagIncidenceMachine

/-! # Exact width from decisions at height two

Store the excess over two, starting with zero. A strict fold can
repeat the first successful comparison. Its budget never increases
after success. The local branch gives the fold no ticks.
-/

namespace HasseJump.Frontier.Exact.Incidence.Coded
open HasseTreedepth Param Transfer.Traversal

abbrev Question := ℕ × ShortOrder

def Correct (d : Question → Bool) : Prop :=
  ∀ k, 2 ≤ k → ∀ Q : ShortOrder,
    d (k,Q) = true ↔ TreewidthLE (HasseAdj Q.val.code.rel) k

def test (d : Question → Bool) (P : Poset) (i : ℕ) := d (i+2,target P)

def excess (d : Question → Bool) (P : Poset) := seek (test d P) (ticks P) 0

def value (d : Question → Bool) (P : Poset) := Atoms.least P 1 + excess d P

variable {d : Question → Bool} {M : CostModel} {b : ℕ → ℕ} {t : Question → ℕ}

theorem test_iff (ok : Correct d) (P : Poset) (i : ℕ) :
    test d P i = true ↔ treewidth (HasseAdj P.code.rel) ≤ i+2 :=
  (ok _ (by omega : 2 ≤ i+2) (target P)).trans (target_iff P (by omega))

theorem success (ok : Correct d) (P : Poset) :
    test d P (treewidth (HasseAdj P.code.rel) - 2) = true :=
  (test_iff ok P _).mpr (by omega)

theorem excess_eq (ok : Correct d) (P : Poset) :
    excess d P = treewidth (HasseAdj P.code.rel) - 2 := by
  have room : treewidth (HasseAdj P.code.rel) - 2 ≤ 0 + ticks P := by
    by_cases low : Atoms.least P 1 ≤ 1
    · have small := (Atoms.enabled_iff P 1).mp low
      omega
    rw [ticks,decide_eq_false low,Bool.cond_false,Nat.zero_add]
    exact (Nat.sub_le _ _).trans (Atoms.width_size P)
  obtain ⟨hi,yes⟩ := seek_spec (test d P) (ticks P) 0 _ (Nat.zero_le _) room (success ok P)
  have lo := (test_iff ok P _).mp yes
  unfold excess
  omega

theorem value_eq (ok : Correct d) (P : Poset) :
    value d P = treewidth (HasseAdj P.code.rel) := by
  rw [value,Atoms.least_eq,excess_eq ok]
  omega

theorem step_time (run : M.Runs d t) (cost : PolyIn t (fun q => b q.1 + csize q)) :
    ∃ u, M.Runs (fun q : Poset × ℕ × ℕ => nextGuess (test d q.1) q.2.1) u ∧
      PolyIn u (fun q => b (q.2.1+2) + csize q) := by
  let X := Poset × ℕ × ℕ
  let ask := fun q : X => (q.2.1+2,target q.1)
  let reply := fun q : X => (d (ask q),q.2.1)
  let scale := fun q : X => b (q.2.1+2) + csize q
  have k : PTS M fun q : X => q.2.1 := PTS.snd.fst'
  have before : PTS M ask := (k.add (PTS.const 2)).pair (PTS.fst.comp pts_target)
  have after : PTS M fun q : Bool × ℕ => if q.1 then q.2 else q.2+1 :=
    pts_switch PTS.fst PTS.snd (PTS.snd.add (PTS.const 1))
  have input : PolyIn (fun q : X => csize q) scale := PolyIn.self.mono fun _ => Nat.le_add_left _ _
  have param : PolyIn (fun q : X => b (q.2.1+2)) scale :=
    PolyIn.self.mono fun _ => Nat.le_add_right _ _
  have small : SizePoly reply := SizePoly.pair (SizePoly.bool (fun q : X => d (ask q))) k.2
  obtain ⟨_,prepare,hp⟩ := before.1
  obtain ⟨_,copy,hc⟩ := k.1
  obtain ⟨_,post,hr⟩ := after.1
  have queryCost := PolyIn.comp (f := ask) cost
    (param.add (PolyIn.comp (f := fun q : X => q) before.2 input))
  have localCost := PolyIn.comp (f := fun q : X => q) hp input
  have copyCost := PolyIn.comp (f := fun q : X => q) hc input
  have postCost := PolyIn.comp (f := reply) hr
    (PolyIn.comp (f := fun q : X => q) small input)
  exact ⟨_,M.comp (M.pair (M.comp prepare run) copy) post,
    ((localCost.add queryCost).add copyCost).add postCost⟩

/-- A nondecreasing allowance for height-two decisions passes to the exact
width value on arbitrary orders, with polynomial overhead in that allowance
and the original vertex count. -/
theorem value_time (ok : Correct d) (mono : Monotone b)
    (run : M.Runs d t) (cost : PolyIn t (fun q => b q.1 + csize q)) :
    ∃ u, M.Runs (fun P : Poset => treewidth (HasseAdj P.code.rel)) u ∧
      PolyIn u (fun P => b (treewidth (HasseAdj P.code.rel)) + P.code.N) := by
  let w := fun P : Poset => treewidth (HasseAdj P.code.rel)
  let scale := fun P : Poset => b (w P) + P.code.N
  obtain ⟨_,scan,hs⟩ := seek_time (ok := test d) (n := ticks)
    (stop := fun P => w P - 2) (budget := fun i => b (i+2)) pts_ticks (success ok)
    (fun _ _ le => mono (Nat.add_le_add_right le 2)) (step_time run cost)
  have n : PolyIn (fun P : Poset => P.code.N) scale :=
    PolyIn.self.mono fun _ => Nat.le_add_left _ _
  have input := PolyIn.comp (f := fun P : Poset => P) polyIn_csize_posets n
  have param : PolyIn (fun P => b (w P - 2 + 2)) scale := by
    refine (PolyIn.self.add (PolyIn.const (b 2))).mono fun P => ?_
    change b (w P - 2 + 2) ≤ b (w P) + P.code.N + b 2
    by_cases large : 2 ≤ w P
    · rw [Nat.sub_add_cancel large]
      omega
    rw [Nat.sub_eq_zero_of_le (by omega : w P ≤ 2),Nat.zero_add]
    omega
  have ex : PolyIn (excess d) scale := n.mono fun P => by
    rw [excess_eq ok]
    exact (Nat.sub_le _ _).trans (Atoms.width_size P)
  have scanCost := PolyIn.comp (f := fun P : Poset => P) hs
    ((param.add (n.mono fun P => (Nat.sub_le _ 2).trans (Atoms.width_size P))).add input)
  have low := pts_local (M := M)
  have add : PTS M fun q : ℕ × ℕ => q.1 + q.2 := PTS.fst.add PTS.snd
  obtain ⟨_,localRun,hl⟩ := low.1
  obtain ⟨_,plus,ha⟩ := add.1
  have pairSize : PolyIn (fun P : Poset => csize (Atoms.least P 1,excess d P)) scale := by
    simp only [csize_prod,csize_nat]
    have small : PolyIn (fun P : Poset => Atoms.least P 1) scale :=
      (PolyIn.const 2).mono fun P => by rw [Atoms.least_eq]; exact min_le_left _ _
    exact ((small.add (PolyIn.const 1)).add (ex.add (PolyIn.const 1))).add (PolyIn.const 1)
  exact ⟨_,M.of_eq (M.comp (M.pair localRun scan) plus) (fun P => (value_eq ok P).symm),
    ((PolyIn.comp (f := fun P : Poset => P) hl input).add scanCost).add
      (PolyIn.comp (f := fun P : Poset => (Atoms.least P 1,excess d P)) ha pairSize)⟩

end HasseJump.Frontier.Exact.Incidence.Coded
