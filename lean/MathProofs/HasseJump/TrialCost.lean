import MathProofs.HasseJump.MarkCost

/-! # Terminal lists, decoding a cut and verifying its split -/
namespace HasseJump.Frontier
open HasseTreedepth Param Residual
variable {V α : Type} [DecidableEq V] [Code α] {M : CostModel}

def sinkList (W A : List V) :=
  (W.filter fun x => decide (x ∉ A.toFinset)).map fun x => (x,true)

theorem sinkList_spec (W A : List V) :
    (sinkList W A).toFinset = sinks (W.toFinset \ A.toFinset) := by
  ext p
  simp [sinkList,sinks]

def readCut (D : List V) (C : List (V × Bool)) : Pattern V :=
  (D.filter fun x => decide ((x,false) ∈ C.toFinset ∧ (x,true) ∉ C.toFinset),
   D.filter fun x => decide ((x,false) ∈ C.toFinset ∧ (x,true) ∈ C.toFinset))

theorem readCut_spec (D : List V) (C : List (V × Bool)) :
    ((readCut D C).1.toFinset,(readCut D C).2.toFinset) =
      (deleted D.toFinset C.toFinset,kept D.toFinset C.toFinset) := by
  ext <;> simp [readCut,deleted,kept]

theorem trial_spec (xs : List V) (G : V → V → Prop) [DecidableRel G]
    (k : ℕ) (D W : List V) (p : Pattern V) (C : List (V × Bool))
    (h : C.toFinset = cut (terminals xs (W.toFinset \ p.2.toFinset))
      (sinkList W p.1).toFinset (k+1) (network xs G k D.toFinset)) :
    ((readCut D C).1.toFinset,(readCut D C).2.toFinset) =
      terminalTrial xs G k D.toFinset W.toFinset p := by
  rw [readCut_spec,h,sinkList_spec]
  rfl

variable {L D W A Z : α → List ℕ} {C : α → List Port}
  {G : α → List (List Bool)} {K : α → ℕ}

theorem pts_terminals (l : PTS M L) (w : PTS M W) (a : PTS M A) :
    PTS M fun i => terminals (L i) ((W i).toFinset \ (A i).toFinset) :=
  PTS.map₂ (pts_difference l w a) (PTS.snd.pair (PTS.const false))

theorem pts_sinkList (w : PTS M W) (a : PTS M A) :
    PTS M fun i => sinkList (W i) (A i) := by
  refine (PTS.map₂ (F := fun _ (x : ℕ) => (x,true))
    (PTS.filter₂ (P := fun i x => !decide (x ∈ (A i).toFinset)) w (pts_inList (pts_up a) PTS.snd).not')
    (PTS.snd.pair (PTS.const true))).of_eq fun i => ?_
  simp [sinkList]

theorem pts_readCut (d : PTS M D) (c : PTS M C) :
    PTS M fun i => readCut (D i) (C i) := by
  have mem (b : Bool) := pts_portMem (pts_up (β := ℕ) c) (PTS.snd.pair (PTS.const b))
  refine ((PTS.filter₂ (P := fun i x => decide ((x,false) ∈ (C i).toFinset) && !decide ((x,true) ∈ (C i).toFinset)) d ((mem false).and' (mem true).not')).pair
    (PTS.filter₂ (P := fun i x => decide ((x,false) ∈ (C i).toFinset) && decide ((x,true) ∈ (C i).toFinset)) d ((mem false).and' (mem true)))).of_eq fun i => ?_
  simp [readCut]

def checkSplit (g : List (List Bool)) (k : ℕ) (d w z a : List ℕ) :=
  let u := listing d (d.toFinset \ z.toFinset)
  decide (z.length ≤ k) &&
  (a.all fun x => decide (x ∈ u.toFinset)) &&
  ((a ×ˢ u).all fun e => !(entry g e.1 e.2 || entry g e.2 e.1) ||
    decide (e.2 ∈ a.toFinset)) &&
  decide (4*(listing a w.toFinset).length ≤ 3*w.length) &&
  decide (4*(listing (listing u (u.toFinset \ a.toFinset)) w.toFinset).length ≤ 3*w.length)

private theorem list_inter (l : List ℕ) (s : Finset ℕ) :
    (listing l s).toFinset = l.toFinset ∩ s := by
  ext
  simp [listing]

private theorem list_diff (l r : List ℕ) :
    (listing l (l.toFinset \ r.toFinset)).toFinset = l.toFinset \ r.toFinset := by
  ext
  simp [listing]

theorem checkSplit_spec (g : List (List Bool)) (k : ℕ) (d w z a : List ℕ)
    (hd : d.Nodup) (hw : w.Nodup) (hz : z.Nodup) (ha : a.Nodup) :
    checkSplit g k d w z a = good (fun x y => entry g x y) k d.toFinset w.toFinset
      (z.toFinset,a.toFinset) := by
  let u := listing d (d.toFinset \ z.toFinset)
  have hu : u.Nodup := hd.filter _
  have h1 : (listing a w.toFinset).Nodup := ha.filter _
  have h2 : (listing (listing u (u.toFinset \ a.toFinset)) w.toFinset).Nodup :=
    (hu.filter _).filter _
  apply Bool.eq_iff_iff.mpr
  unfold checkSplit good
  dsimp only
  rw [← List.toFinset_card_of_nodup h1,← List.toFinset_card_of_nodup h2,
    list_inter a,list_inter _ w.toFinset,list_diff u a,list_diff d z]
  simp [List.toFinset_card_of_nodup hz,List.toFinset_card_of_nodup hw,
    List.mem_product,Finset.subset_iff,listing]
  grind

theorem pts_checkSplit (g : PTS M G) (k : PTS M K) (d : PTS M D) (w : PTS M W)
    (z : PTS M Z) (a : PTS M A) :
    PTS M fun i => checkSplit (G i) (K i) (D i) (W i) (Z i) (A i) := by
  have u := pts_difference d d z
  have r := pts_up (β := ℕ × ℕ) g
  have cl := pts_allB (PTS.product' a u)
    (((pts_entry r PTS.snd.fst' PTS.snd.snd').or'
      (pts_entry r PTS.snd.snd' PTS.snd.fst')).not'.or'
      (pts_inList (pts_up a) PTS.snd.snd'))
  have sz := (PTS.const 3).mul (PTS.length' w)
  exact ((((PTS.le' (PTS.length' z) k).and'
    (pts_allB a (pts_inList (pts_up u) PTS.snd))).and' cl).and'
      (PTS.le' ((PTS.const 4).mul (PTS.length' (pts_listing a w))) sz)).and'
      (PTS.le' ((PTS.const 4).mul (PTS.length' (pts_listing (pts_difference u u a) w))) sz)

end HasseJump.Frontier
