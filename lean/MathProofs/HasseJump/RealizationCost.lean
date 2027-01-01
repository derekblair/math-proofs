import MathProofs.HasseJump.Realization
import MathProofs.HasseJump.Preprocess

/-! # Polynomial cost of both refinements, including all reachability scans -/
namespace HasseJump.Refinement
open HasseTreedepth Param
variable {M : CostModel} {A : Type} [Code A]
abbrev Args (A : Type) := A × ℕ × ℕ

theorem pts_refine {V : Type} [Code V] {p : A → V → V → Bool}
    (hp : PTS M fun q : A × V × V => p q.1 q.2.1 q.2.2)
    {L W : A → List V} (hl : PTS M L) (hw : PTS M W) :
    PTS M fun a => (L a).foldl (splitAtTest (p a)) (W a) := by
  let f := fun q : A × List V × V => splitAtTest (p q.1) q.2.1 q.2.2
  have h : PTS M fun q : (A × List V × V) × V => p q.1.1 q.1.2.2 q.2 :=
    (PTS.fst.fst'.pair (PTS.fst.snd'.snd'.pair PTS.snd)).comp hp
  have step : PTS M f := ((PTS.filter₂ PTS.snd.fst' h).pair
    (PTS.filter₂ PTS.snd.fst' h.not')).comp PTS.append
  refine pts_foldl_gen step PTS.ident hw hl hw.2 ?_
  intro x k _
  have e := perm (p x) ((L x).take k) (W x)
  simp only [csize_list]
  exact le_of_eq (congrArg (· + 1) (congrArg₂ (· + ·) (e.map csize).sum_eq e.length_eq))

theorem pts_sort {p : A → ℕ → ℕ → Bool}
    (hp : PTS M fun q : Args A => p q.1 q.2.1 q.2.2)
    {L W : A → List ℕ} (hl : PTS M L) (hw : PTS M W) :
    PTS M fun a => (L a).foldl (splitAtTest (p a)) (W a) :=
  pts_refine (p := p) hp hl hw

theorem pts_flood {p : A → ℕ → ℕ → Bool}
    (hp : PTS M fun q : Args A => p q.1 q.2.1 q.2.2)
    {L : A → List ℕ} (hl : PTS M L) {v : A → ℕ} (hv : PTS M v) :
    PTS M fun a => flood (p a) (L a) (v a) := by
  let f := fun q : A × List ℕ × ℕ => grow (p q.1) (L q.1) q.2.1
  have h : PTS M fun q : ((A × List ℕ × ℕ) × ℕ) × ℕ => p q.1.1.1 q.1.2 q.2 :=
    (PTS.fst.fst'.fst'.pair (PTS.fst.snd'.pair PTS.snd)).comp hp
  have step : PTS M f := PTS.filter₂ (pts_up hl) (pts_anyB PTS.fst.snd'.fst' h)
  have init : PTS M fun a => [v a] :=
    PTS.map₂ (F := fun a (_ : ℕ) => v a) (PTS.const [0]) (pts_up hv)
  refine pts_foldl_gen step PTS.ident init hl (init.2.add hl.2) ?_
  intro x k _
  generalize (L x).take k = l
  induction l using List.reverseRecOn with
  | nil => exact Nat.le_add_right _ _
  | append_singleton l a _ =>
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    apply le_trans _ (Nat.le_add_left _ _)
    unfold f grow
    rw [csize_list,csize_list]
    refine Nat.add_le_add (Nat.add_le_add ?_ (List.length_filter_le _ _)) le_rfl
    exact (List.filter_sublist.map csize).sum_le_sum (fun _ _ => Nat.zero_le _)

def finish (P : PosetCode) (bits : List Bool) :=
  realize (List.range P.N) (entry (rowsOf P.lt)) (entry (coverRows P))
    (fun x y => bits.getD (x * P.N + y) false)

abbrev Input := PosetCode × List Bool

set_option maxHeartbeats 800000 in
theorem pts_finish : PTS M fun q : Input => finish q.1 q.2 := by
  have l : PTS M fun q : Input => List.range q.1.N := PTS.range' (PTS.fst.comp pts_N)
  have d : PTS M fun q : Args Input => entry (rowsOf q.1.1.lt) q.2.2 q.2.1 :=
    pts_entry (PTS.fst.fst'.comp pts_rowsOf) PTS.snd.snd' PTS.snd.fst'
  let t := fun q : Input => link (entry (coverRows q.1))
    (fun x y => q.2.getD (x * q.1.N + y) false)
  have ht : PTS M fun q : Args (Args Input) => t q.1.1 q.2.1 q.2.2 := by
    unfold t link
    exact
    ((PTS.eq' PTS.snd.fst' PTS.snd.snd').or'
      (pts_entry (PTS.fst.fst'.fst'.comp pts_coverRows) PTS.snd.fst' PTS.snd.snd')).or'
      (PTS.getD' PTS.fst.fst'.snd'
        ((PTS.snd.snd'.mul (PTS.fst.fst'.fst'.comp pts_N)).add PTS.snd.fst') false)
  have reach := pts_flood (p := fun q : Args Input => t q.1) ht (pts_up l) PTS.snd.fst'
  exact pts_sort (p := fun q a x => (flood (t q) (List.range q.1.N) a).any
    fun b => decide (x = b)) (pts_anyB reach (PTS.eq' PTS.fst.snd'.snd' PTS.snd))
    l (pts_sort (p := fun q a x => entry (rowsOf q.1.lt) x a) d l l)
end HasseJump.Refinement
