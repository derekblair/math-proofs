import MathProofs.HasseJump.SlotBlockSize

/-! # Bounds after every prefix, including malformed postorder tapes -/
namespace HasseJump.Clique.Slots.Syntax.Compiler
open Extrema Extrema.Program CountProgram HasseTreedepth Param Finset
open Frontier.Transfer (listBudget listBudget_bound)
open scoped Classical
noncomputable section

def scan (k n : ℕ) (xs : List Node) : State := xs.foldl (step rules k n) ([],[],[])

def StackFits (k m i : ℕ) (fs : List Frame) :=
  fs.length ≤ i ∧ ∀ a ∈ fs, a.1 ≤ m ∧ a.2.length ≤ k ∧ a.2.toFinset ⊆ range k

structure Limits (k n i : ℕ) (s : State) : Prop where
  program : Builder.Bounded s.1 (fanIn n k)
  lines : s.1.length ≤ 2*i*Extrema.capacity n k
  frames : StackFits k s.1.length i s.2.1
  count : s.2.2.length ≤ Extrema.capacity n k
  tags : ∀ e ∈ s.2.2, e.1 ≤ s.1.length+1 ∧ e.2 ≤ n

variable {k n i m : ℕ} {fs : List Frame}

theorem StackFits.pop (h : StackFits k m i fs) : StackFits k m i fs.tail := by
  cases fs with
  | nil => exact h
  | cons a fs =>
    exact ⟨Nat.le_of_succ_le h.1,fun x hx => h.2 x (List.mem_cons_of_mem a hx)⟩

theorem StackFits.atIndex (h : StackFits k m i fs) (j : ℕ) :
    (fs.getD j emptyFrame).2.toFinset ⊆ range k := by
  by_cases lt : j < fs.length
  · rw [getD_of_lt _ lt]
    exact (h.2 _ (List.getElem_mem lt)).2.2
  · rw [getD_of_ge _ (le_of_not_gt lt)]
    simp [emptyFrame]

theorem limits_step {s : State} (h : Limits k n i s) (a : Node) :
    Limits k n (i+1) (step rules k n s a) := by
  let u := rules (k,request n s a)
  let z := s.2.1
  let tail := bif decide (a.2.1 < 2) then z else
    bif decide (a.2.1 = 2) then z.tail.tail else z.tail
  have rest : StackFits k s.1.length i tail := by
    unfold tail
    cases decide (a.2.1 < 2) <;> cases decide (a.2.1 = 2) <;>
      first | exact h.frames | exact h.frames.pop | exact h.frames.pop.pop
  let j := bif decide (a.2.1 = 2) then 1 else 0
  have b : ValidBlock n k s.1 u :=
    rules_bound (l := z.getD j emptyFrame) (r := z.getD 0 emptyFrame)
      h.program (h.frames.atIndex j) (h.frames.atIndex 0) a
  obtain ⟨colors,size,bounded,len,cnt,tags⟩ := b
  have le : s.1.length ≤ (s.1 ++ u.2.1).length := by simp
  change Limits k n (i+1) (s.1 ++ u.2.1,(s.1.length,u.1) :: tail,u.2.2)
  refine ⟨bounded,len.trans ?_,?_,cnt,tags⟩
  · rw [Nat.mul_add 2 i 1,Nat.mul_one,Nat.add_mul]
    exact Nat.add_le_add_right h.lines _
  · refine ⟨Nat.succ_le_succ rest.1,?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | old
    · exact ⟨le,size,colors⟩
    · obtain ⟨offset,l,c⟩ := rest.2 _ old
      exact ⟨offset.trans le,l,c⟩

theorem scan_limits (k n : ℕ) (xs : List Node) : Limits k n xs.length (scan k n xs) := by
  induction xs using List.reverseRecOn with
  | nil =>
    change Limits k n 0 ([],[],[])
    constructor <;> simp [Builder.Bounded,StackFits]
  | append_singleton xs a ih =>
    rw [List.length_append,List.length_singleton,scan,List.foldl_append,
      List.foldl_cons,List.foldl_nil]
    exact limits_step ih a

def room (n k L : ℕ) :=
  budget n k L + listBudget L (2*L*Extrema.capacity n k + listBudget k k + 2)

theorem scan_size (k n : ℕ) (xs : List Node) {L : ℕ} (le : xs.length ≤ L) :
    csize (scan k n xs) ≤ room n k L := by
  let s := scan k n xs
  have h := scan_limits k n xs
  have len : s.1.length ≤ 2*L*Extrema.capacity n k :=
    h.lines.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ le))
  have pk : csize (n,s.1,s.2.2) ≤ budget n k L :=
    size_of_bounds h.program len (Nat.le_succ_of_le h.count) h.tags
  have frames : csize s.2.1 ≤ listBudget L
      (2*L*Extrema.capacity n k + listBudget k k + 2) := by
    apply listBudget_bound (h.frames.1.trans le)
    intro a ha
    obtain ⟨base,l,c⟩ := h.frames.2 a ha
    have b : csize a.2 ≤ listBudget k k :=
      listBudget_bound l fun j hj => mem_range.mp (c (List.mem_toFinset.mpr hj))
    have ok := base.trans len
    change a.1 + 1 + csize a.2 + 1 ≤ _
    omega
  change csize s.1 + (csize s.2.1 + csize s.2.2 + 1) + 1 ≤ _
  simp only [csize_prod,csize_nat] at pk
  unfold room
  omega

theorem run_size (k n : ℕ) (xs : List Node) :
    csize (run rules k n xs) ≤ budget n k xs.length := by
  by_cases e : n = 0
  · subst n
    have h : csize ((0 : ℕ),([] : Plan),([(0,0)] : Tags)) ≤ budget 0 k xs.length :=
      size_of_bounds (by simp [Builder.Bounded]) (Nat.zero_le _)
        (Nat.succ_le_succ (Nat.zero_le _)) (by simp)
    exact h
  · rw [run,decide_eq_false e,Bool.cond_false]
    have h := scan_limits k n xs
    exact size_of_bounds h.program h.lines (Nat.le_succ_of_le h.count) h.tags

end
end HasseJump.Clique.Slots.Syntax.Compiler
