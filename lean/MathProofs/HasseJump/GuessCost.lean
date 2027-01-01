import MathProofs.HasseJump.GuessCheck
import MathProofs.HasseJump.SeekCost

/-! # Search cost, including unsuccessful tests and generating their padding -/
namespace HasseJump.Frontier.Transfer.Traversal
open HasseTreedepth Param Transport
open Binary (Graph)

variable {α β : Type} [Code α] [Code β] {M : CostModel}

theorem pts_switch {C : α → Bool} {F H : α → β}
    (c : PTS M C) (f : PTS M F) (h : PTS M H) :
    PTS M fun x => if C x then F x else H x :=
  (PTS.cond' c f h).of_eq fun x => by cases C x <;> rfl

namespace Probe

theorem pts_advance {X : α → List ℕ} {G : α → Graph} {K U : α → ℕ} {S : α → Store}
    (x : PTS M X) (g : PTS M G) (k : PTS M K) (s : PTS M S)
    (nd : ∀ i, (X i).Nodup) (u : PTS M U) (pad : ∀ i, 3^(4*K i+1) ≤ U i) :
    PTS M fun i => advance (X i) (G i) (K i) (S i) := by
  let head := fun i => (S i).2.getD 0 ([],[])
  let B := fun i => boundary (X i) (K i) (head i).2
  have p : PTS M head := PTS.getD' s.snd' (PTS.const 0) ([],[])
  have rest := pts_tail s.snd' ([],[])
  have b : PTS M B := pts_prefix (pts_listing x p.snd') ((PTS.const 4).mul k)
  have clean (i : α) : (B i).Nodup := ((nd i).filter _).sublist (List.take_sublist _ _)
  have lim (i : α) : (markList (X i) (K i) (head i).1 (B i)).length ≤ 4*K i+1 :=
    marks_bound _ _ _ _ (nd i) (by simp [B,boundary])
  have q := pts_forkSplit (J := fun i => 4*K i+1) x g k p.fst' b lim u pad
  have cut := pts_checkSplit g k p.fst' (pts_markList x k p.fst' b) q.fst' q.snd'
  have r := pts_regions (J := fun i => 4*K i+1) x g k p.fst' b clean lim u pad
  have left := r.snd'.fst'.pair r.snd'.snd'.fst'
  have right := r.snd'.snd'.snd'.fst'.pair r.snd'.snd'.snd'.snd'
  have kids := (PTS.const true).pair (PTS.cons' left (PTS.cons' right rest))
  have splitStep := pts_switch cut kids (PTS.const (false,[]))
  exact PTS.ite ((PTS.length' s.snd').beq (PTS.const 0)) s
    (PTS.ite ((PTS.length' p.fst').le (((PTS.const 5).mul k).add (PTS.const 1)))
      ((PTS.const true).pair rest) splitStep)

private def Limited (n i : ℕ) (s : Store) :=
  s.2.length ≤ i+1 ∧ ∀ p ∈ s.2, Named (List.range n) p.1 ∧ Named (List.range n) p.2

private theorem limited_step {n i : ℕ} {s : Store} (g : Graph) (k : ℕ)
    (ok : Limited n i s) : Limited n (i+1) (advance (List.range n) g k s) := by
  obtain ⟨flag,stack⟩ := s
  cases stack with
  | nil => simp [advance,Limited]
  | cons p tail =>
    have len : tail.length+1 ≤ i+1 := ok.1
    have rest := (List.forall_mem_cons.mp ok.2).2
    have leaf : Limited n (i+1) (true,tail) := ⟨by change tail.length ≤ _; omega,rest⟩
    change Limited n (i+1) (if p.1.length ≤ 5*k+1 then (true,tail)
      else expand (List.range n) g k p.1 p.2 tail)
    split
    · exact leaf
    simp only [expand,regions]
    split
    · refine ⟨?_,List.forall_mem_cons.mpr ⟨?_,List.forall_mem_cons.mpr ⟨?_,rest⟩⟩⟩
      · simp only [List.length_cons]
        omega
      · exact ⟨⟨_,rfl⟩,⟨_,rfl⟩⟩
      · exact ⟨⟨_,rfl⟩,⟨_,rfl⟩⟩
    · simp [Limited]

def space (n : ℕ) := listBudget (2*n+2) (2*listBudget n n+1) + 3

theorem prefix_size (n : ℕ) (g : Graph) (k : ℕ) {i : ℕ} (hi : i ≤ 2*n+1) :
    csize ((advance (List.range n) g k)^[i] (start (List.range n))) ≤ space n := by
  have init : Limited n 0 (start (List.range n)) := by
    have full : Named (List.range n) (List.range n) := by
      refine ⟨(List.range n).toFinset,?_⟩
      symm
      apply List.filter_eq_self.mpr
      exact fun _ hx => decide_eq_true (List.mem_toFinset.mpr hx)
    have empty : Named (List.range n) [] := ⟨∅,by simp [listing]⟩
    exact ⟨le_rfl,List.forall_mem_cons.mpr ⟨⟨full,empty⟩,by simp⟩⟩
  have all (j : ℕ) : Limited n j ((advance (List.range n) g k)^[j] (start (List.range n))) := by
    induction j with
    | zero => exact init
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact limited_step g k ih
  let s := (advance (List.range n) g k)^[i] (start (List.range n))
  obtain ⟨len,ok⟩ := all i
  have size : csize s.2 ≤ listBudget (2*n+2) (2*listBudget n n+1) := by
    refine listBudget_bound (len.trans (by omega)) ?_
    intro p hp
    obtain ⟨d,b⟩ := ok p hp
    have hd := d.size
    have hb := b.size
    change csize p.1 + csize p.2 + 1 ≤ _
    omega
  have := csize_bool_le s.1
  change csize s.1 + csize s.2 + 1 ≤ space n
  unfold space
  omega

private theorem space_poly {N : α → ℕ} (n : PolyIn N csize) :
    PolyIn (fun a => space (N a)) csize := by
  have l := ((n.mul n).add n).add (PolyIn.const 1)
  have len := ((PolyIn.const 2).mul n).add (PolyIn.const 2)
  have entrySize := ((PolyIn.const 2).mul l).add (PolyIn.const 1)
  exact (((len.mul entrySize).add len).add (PolyIn.const 1)).add (PolyIn.const 3)

theorem pts_test {G : α → Graph} {N T U : α → ℕ}
    (n : PTS M N) (g : PTS M G) (t : PTS M T) (u : PTS M U)
    (pad : ∀ i, 3^(4*(T i+1)+1) ≤ U i) :
    PTS M fun i => test (List.range (N i)) (G i) (T i) := by
  have xs := PTS.range' n
  have init : PTS M fun a => start (List.range (N a)) :=
    (PTS.const true).pair (PTS.cons' (xs.pair (PTS.const [])) (PTS.const []))
  have op : PTS M fun q : α × Store × ℕ =>
      advance (List.range (N q.1)) (G q.1) (T q.1+1) q.2.1 :=
    pts_advance (pts_up xs) (pts_up g) (pts_up (t.add (PTS.const 1))) PTS.snd.fst'
      (fun _ => List.nodup_range) (pts_up u) (fun q => pad q.1)
  have steps := PTS.range' (((PTS.const 2).mul (PTS.length' xs)).add (PTS.const 1))
  have pn : PolyIn N csize := n.2.mono fun _ => by simp
  refine (pts_foldl_gen op PTS.ident init steps (space_poly pn) ?_).fst'
  intro a i hi
  simp only [List.length_range] at hi
  change csize (((List.range (2*(List.range (N a)).length+1)).take i).foldl
    (fun s _ => advance (List.range (N a)) (G a) (T a+1) s) (start (List.range (N a)))) ≤ _
  rw [fold_ticks,List.length_take,List.length_range,List.length_range,min_eq_left hi]
  exact prefix_size (N a) (G a) (T a+1) hi

end Probe

/-- The outer clock is a separate field. Only the current guess is used
in computing the power, even if many clock ticks remain. -/
abbrev StepInput := Poset × ℕ × ℕ

def checkGuess (p : Poset) := accepts (List.finRange p.code.N) (Covers p.code.rel)

def trialBudget (t : ℕ) := 3^(4*(t+1)+1)

theorem nextGuess_time (M : CostModel) :
    ∃ time, M.Runs (fun q : StepInput => nextGuess (checkGuess q.1) q.2.1) time ∧
      PolyIn time (fun q => trialBudget q.2.1 + csize q) := by
  have k : PTS M fun q : StepInput => q.2.1+1 := PTS.snd.fst'.add (PTS.const 1)
  refine unpad (f := fun q : StepInput => nextGuess (checkGuess q.1) q.2.1) k ?_
  have v : PTS M fun q : Padded (fun a : StepInput => a.2.1+1) => q.val :=
    PTS.ident.recode fun _ => rfl
  have p := v.fst'.fst'.comp pts_posetCode
  have t := v.fst'.snd'.fst'
  have test := Probe.pts_test (p.comp pts_N) (p.comp pts_coverRows) t v.snd'
    (fun q => q.property)
  refine (pts_switch test t (t.add (PTS.const 1))).of_eq fun q => ?_
  let t₀ := q.val.1.2.1
  exact congrArg (fun ok : Bool => if ok then t₀ else t₀+1)
    (Probe.test_cover q.val.1.1.code t₀).symm

theorem guess_time (M : CostModel) :
    ∃ time, M.Runs (fun p : Poset => guess p.code) time ∧
      PolyIn time (fun p => trialBudget (guess p.code) + guess p.code + csize p) := by
  have mono : Monotone trialBudget := by
    intro a b h
    unfold trialBudget
    exact Nat.pow_le_pow_right (by decide) (by omega)
  exact seek_time (ok := checkGuess) (stop := fun p => guess p.code)
    (pts_posetCode.comp pts_N) (fun p => (guess_spec p).2) mono (nextGuess_time M)

end HasseJump.Frontier.Transfer.Traversal
