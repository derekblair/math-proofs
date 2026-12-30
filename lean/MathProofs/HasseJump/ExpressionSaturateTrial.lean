import MathProofs.HasseJump.ExpressionSaturateCost
import MathProofs.HasseJump.ExpressionScanCost
import MathProofs.HasseJump.ForkCost
import MathProofs.HasseJump.SlotSyntaxBounds

/-! # Charging all rounds using a single power -/

namespace HasseJump.Clique.Search.Saturated
open HasseTreedepth Param Coded Slots.Syntax Frontier.Transfer

def volume (n k : ℕ) := (k+1)^n

theorem count (n k : ℕ) : (colourings n k).length = volume n k := by
  rw [colourings,← paintRows_eq,List.length_map,paintRows_length,volume]

namespace Numeric

def spaceBound (n k : ℕ) := listBudget (volume n k) (listBudget (limit n k) (2*k+n+9))

private theorem table_size {n : ℕ} (d : Bool) (G : Fin n → Fin n → Prop)
    [DecidableRel G] (k j : ℕ) :
    csize ((table d G k j).map named) ≤ spaceBound n k := by
  apply listBudget_bound
  · rw [List.length_map,← count]
    exact width_bound d G k j
  intro w m
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp m
  refine listBudget_bound ?_ (fun _ h => instruction (t := t) h)
  rw [named,encode_length]
  exact (Saturated.entry ht).1

theorem run_size (d : Bool) (P : PosetCode) (k j : ℕ) :
    csize (run d P k j) ≤ spaceBound P.N k := by
  cases d with
  | true =>
    rw [run_eq (reflects_true P)]
    exact table_size true _ k j
  | false =>
    letI : DecidableRel (und (Covers P.rel)) := fun x y =>
      inferInstanceAs (Decidable (Covers P.rel x y ∨ Covers P.rel y x))
    rw [run_eq (reflects_false P)]
    exact table_size false _ k j

variable {A : Type} [Code A] {M : CostModel} {N K : A → ℕ} {P : A → PosetCode}

private theorem polynomial (n : PolyIn N csize) (k : PolyIn K csize)
    (p : PolyIn (fun x => volume (N x) (K x)) csize) :
    PolyIn (fun x => spaceBound (N x) (K x)) csize := by
  have h := ((n.mul n).add ((PolyIn.const 3).mul n)).add (PolyIn.const 1)
  have len := h.mul ((PolyIn.const 1).add (k.mul k))
  have width := (((PolyIn.const 2).mul k).add n).add (PolyIn.const 9)
  have tape := ((len.mul width).add len).add (PolyIn.const 1)
  exact ((p.mul tape).add p).add (PolyIn.const 1)

theorem pts_run (d : Bool) (p : PTS M P) (k : PTS M K)
    (cap : PolyIn (fun x => volume (P x).N (K x)) csize) :
    PTS M fun x => run d (P x) (K x) (horizon (P x).N) := by
  have n := p.comp pts_N
  have pn : PolyIn (fun x => (P x).N) csize := n.2.mono fun _ => by simp
  have pk : PolyIn K csize := k.2.mono fun _ => by simp
  have rs := pts_paintRows n k cap
  have op : PTS M fun q : A × List Tape × ℕ =>
      stepList d (P q.1) (K q.1) (paintRows (P q.1).N (K q.1)) q.2.1 :=
    ((pts_up p).pair ((pts_up k).pair ((pts_up rs).pair PTS.snd.fst'))).comp (pts_step d)
  have ticks := PTS.range' (pts_horizon n)
  refine (pts_foldl_gen op PTS.ident (PTS.const []) ticks (polynomial pn pk cap) ?_).of_eq
    fun x => ?_
  · intro x i _
    change csize (((List.range (horizon (P x).N)).take i).foldl
      (fun b _ => stepList d (P x) (K x) (paintRows (P x).N (K x)) b) []) ≤ _
    rw [Traversal.fold_ticks]
    exact run_size d (P x) (K x) _
  · change run d (P x) (K x) (horizon (P x).N) =
      (List.range (horizon (P x).N)).foldl
        (fun b _ => stepList d (P x) (K x) (paintRows (P x).N (K x)) b) []
    rw [Traversal.fold_ticks,List.length_range,run]

theorem pts_trial (d : Bool) (p : PTS M P) (k : PTS M K)
    (cap : PolyIn (fun x => volume (P x).N (K x)) csize) :
    PTS M fun x => trial d (P x) (K x) :=
  (PTS.filter₂ (P := fun x => Coded.finish d (P x)) (pts_run d p k cap)
    (pts_finish d (pts_up p) PTS.snd)).comp pts_pick

theorem trial_time (d : Bool) (p : PTS M P) (k : PTS M K) :
    Within M (fun x => volume (P x).N (K x) + csize x)
      (fun x => trial d (P x) (K x)) := by
  let Q := Frontier.PowerPad (fun x => K x+1) (fun x => (P x).N)
  have v : PTS M fun q : Q => q.val := PTS.ident.recode fun _ => rfl
  have padded : PTS M fun q : Q => trial d (P q.val.1) (K q.val.1) :=
    pts_trial d (v.fst'.comp p) (v.fst'.comp k)
      (v.snd'.2.mono fun q => q.property.trans (by rw [csize_nat]; exact Nat.le_succ _))
  refine ⟨Frontier.unpadPower (f := fun x => trial d (P x) (K x))
    (k.add (PTS.const 1)) (p.comp pts_N) padded,?_⟩
  let pack : A → Q := fun x => ⟨(x,volume (P x).N (K x)),le_rfl⟩
  let s := fun x => volume (P x).N (K x) + csize x
  have bound : PolyIn (fun x => csize (pack x)) s := by
    refine (PolyIn.self.add (PolyIn.const 2)).mono fun x => ?_
    change csize (x,volume (P x).N (K x)) ≤ s x + 2
    rw [csize_prod,csize_nat]
    unfold s
    omega
  exact PolyIn.comp (f := pack) padded.2 bound

end Numeric
end HasseJump.Clique.Search.Saturated
