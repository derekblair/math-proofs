import MathProofs.HasseJump.CountingPairBound
import MathProofs.HasseJump.PairProjectionCount

/-! # A numerical projection from private pairs to an ordinary order

Use strict reachability so that a cycle sets a diagonal entry. The
same matrix construction is total, including on odd and invalid inputs.
-/

namespace HasseJump.PairProjection
open HasseTreedepth Param Relation Finset

def bit (p : PosetCode) (i j : ℕ) :=
  !decide (i = j) && entry (rowsOf p.lt) (2*i) (2*j+1)

def code (p : PosetCode) := StrictPath.matrix (bit p) (p.N / 2)

theorem pts_code {M : CostModel} : PTS M code := by
  have i : PTS M fun q : PosetCode × ℕ × ℕ => q.2.1 := PTS.snd.fst'
  have j : PTS M fun q : PosetCode × ℕ × ℕ => q.2.2 := PTS.snd.snd'
  apply StrictPath.pts_matrix (R := bit) (N := fun p => p.N / 2)
  · exact (PTS.eq' i j).not'.and' (pts_entry (PTS.fst.comp pts_rowsOf)
      ((PTS.const 2).mul i) (((PTS.const 2).mul j).add (PTS.const 1)))
  · exact pts_N.div (PTS.const 2)

abbrev Half (p : PosetCode) := Fin (p.N / 2)

def arc (p : PosetCode) (x y : Half p) := bit p x.val y.val = true

instance (p : PosetCode) : DecidableRel (arc p) :=
  fun x y => inferInstanceAs (Decidable (bit p x.val y.val = true))

theorem reach (p : PosetCode) (x y : Half p) :
    (code p).rel x y ↔ TransGen (arc p) x y :=
  StrictPath.matrix_rel (bit p) x y

theorem cover_arc (p : PosetCode) {x y : Half p} (h : Covers (code p).rel x y) : arc p x y := by
  apply gen_of_covers
  exact ⟨(reach p _ _).mp h.1,fun z a b =>
    h.2 z ((reach p _ _).mpr a) ((reach p _ _).mpr b)⟩

def EvenSize (p : PosetCode) := 2 * (p.N / 2) = p.N

variable {p : PosetCode}

noncomputable def label (hn : EvenSize p) : Node (Half p) ≃ Fin p.N :=
  (copyE (code p)).trans (finCongr hn)

theorem arc_iff (hn : EvenSize p) (i j : Half p) :
    arc p i j ↔ i ≠ j ∧ p.rel (label hn (i,false)) (label hn (j,true)) := by
  have a : 2*i.val < p.N := (label hn (i,false)).isLt
  have b : 2*j.val+1 < p.N := (label hn (j,true)).isLt
  simp only [arc,bit,Bool.and_eq_true,Bool.not_eq_true',decide_eq_false_iff_not,
    Fin.val_inj,entry_rowsOf p a b] <;> rfl

def Private (hn : EvenSize p) :=
  ∀ i : Half p, p.rel (label hn (i,false)) (label hn (i,true))

theorem ranked (h : p.IsPoset) (pairs : KnownPairs p) (hn : EvenSize p) :
    Private hn ∧ (code p).IsPoset := by
  have : IsStrictOrder _ p.rel := h
  obtain ⟨w,hw,top⟩ := maxBumps_mem (exts_nonempty (lt := p.rel))
  let e := label hn
  let rank (i : Half p) := posUnder w (e (i,false))
  have matchAt (i : Half p) : p.rel (e (i,false)) (e (i,true)) ∧
      rank i + 1 = posUnder w (e (i,true)) := by
    have even : (e (i,false)).val % 2 = 0 := by
      change (2*i.val+0) % 2 = 0
      omega
    obtain ⟨j,hj,edge,next⟩ := pairs w (mem_minJumpExts.mpr ⟨hw,top⟩) _ even
    have eq : j = e (i,true) := Fin.ext hj
    rw [eq] at edge next
    exact ⟨edge,((nextOf_eq_some_iff (mem_exts.mp hw).1).mp next).2.2⟩
  have pos := pos_of_mem_exts hw
  have inc (i j) (edge : arc p i j) : rank i < rank j := by
    obtain ⟨ne,r⟩ := (arc_iff hn i j).mp edge
    have lt : rank i < rank j + 1 := (pos.2 _ _ r).trans_eq (matchAt j).2.symm
    have diff : rank i ≠ rank j := by
      intro eq
      have same : e (i,false) = e (j,false) := pos.1.1 eq
      exact ne (congrArg Prod.fst (e.injective same))
    omega
  have up {i j} (path : TransGen (arc p) i j) : rank i < rank j := by
    induction path with
    | single a => exact inc _ _ a
    | tail _ a ih => exact lt_trans ih (inc _ _ a)
  refine ⟨fun i => (matchAt i).1,?_⟩
  change IsStrictOrder _ (code p).rel
  exact { irrefl := fun i a => lt_irrefl _ (up ((reach p i i).mp a))
          trans := fun i j k a b =>
            (reach p i k).mpr (((reach p i j).mp a).trans ((reach p j k).mp b)) }

end HasseJump.PairProjection
