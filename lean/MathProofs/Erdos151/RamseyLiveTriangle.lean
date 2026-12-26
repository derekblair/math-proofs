import MathProofs.Erdos151.RamseyStarCutoffs

/-! At orders 40 and 41, a triangle of vertices with eight live neighbors
would permit a single edge switch. The two endpoint degrees in the
old color after switching are too small for the second deletion. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.ActiveCuts

variable {V : Type*} {G A B : SimpleGraph V} {R T : Finset V} {x y z : V}

/-- Change just one edge from the first color to the second. -/
theorem move_edge (c : GoodOn G R A B)
    (clear : ∀ z ∈ R, B.Adj x z → ¬ B.Adj y z) :
    GoodOn G R (withoutPair A x y) (spokes G B x {y}) := by
  let D := spokes G B x {y}
  have old {u v w} (i : w ∈ R) (e : D.Adj u v) (a : D.Adj u w) (b : D.Adj v w) :
      B.Adj u v := by
    rcases e with e|⟨_,p⟩
    · exact e
    simp only [mem_singleton] at p
    have orig {r s} (rs : D.Adj r s) (sx : s ≠ x) (sy : s ≠ y) :
        B.Adj r s := by
      rcases rs with h|⟨_,f⟩
      · exact h
      exact (f.elim (fun g => sy (mem_singleton.mp g.2)) (fun g => sx g.1)).elim
    rcases p with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact (clear _ i (orig a a.ne.symm b.ne.symm)
        (orig b a.ne.symm b.ne.symm)).elim
    exact (clear _ i (orig b b.ne.symm a.ne.symm)
      (orig a b.ne.symm a.ne.symm)).elim
  refine ⟨(withoutPair_le (x := x) (y := y)).trans c.red,spokes_le c.blue,
    fun _ _ _ i j k a b d => c.redFree i j k a.1 b.1 d.1,
    fun _ _ _ i j k a b d => c.blueFree i j k (old k a b d)
      (old j b a d.symm) (old i d a.symm b.symm),?_,?_⟩
  · intro a b i j e
    rcases c.cover i j e with f|f
    · by_cases p : a = x ∧ b = y ∨ a = y ∧ b = x
      · exact .inr (.inr ⟨e,by simp only [mem_singleton]; exact p.imp_right (fun g => ⟨g.2,g.1⟩)⟩)
      exact .inl ⟨f,p⟩
    exact .inr (.inl f)
  intro a b i j e f
  rcases f with f|⟨_,f⟩
  · exact c.disjoint i j e.1 f
  simp only [mem_singleton] at f
  exact e.2 (f.imp_right (fun g => ⟨g.2,g.1⟩))

theorem drop_edge (m : x ∈ R) (u : y ∈ R) (xy : A.Adj x y) (live : ¬ Lone G x y) :
    (neighborsIn (augment G (withoutPair A x y)) R x).card + 1 ≤
      (neighborsIn (augment G A) R x).card ∧
    (neighborsIn (augment G (withoutPair A x y)) R y).card + 1 ≤
      (neighborsIn (augment G A) R y).card := by
  have sub (v) : neighborsIn (augment G (withoutPair A x y)) R v ⊆
      neighborsIn (augment G A) R v := by
    intro w i
    obtain ⟨m,e⟩ := mem_neighbors.mp i
    exact mem_neighbors.mpr ⟨m,e.imp_left And.left⟩
  have no : ¬ (augment G (withoutPair A x y)).Adj x y :=
    fun e => (e.resolve_right live).2 (.inl ⟨rfl,rfl⟩)
  constructor
  · exact Nat.succ_le_of_lt (card_lt_card ⟨sub x,fun j => no
      (mem_neighbors.mp (j (mem_neighbors.mpr ⟨u,.inl xy⟩))).2⟩)
  · exact Nat.succ_le_of_lt (card_lt_card ⟨sub y,fun j => no
      (mem_neighbors.mp (j (mem_neighbors.mpr ⟨m,.inl xy.symm⟩))).2.symm⟩)

variable [Fintype V]

variable {offset : ℕ}

theorem StarCutoffs.opposite_eleven (cuts : StarCutoffs V offset)
    (c : GoodOn G R A B) (bad : ¬ FreeIn G R 10) (n : 40+offset ≤ R.card)
    (i : x ∈ R) (j : y ∈ R) (xy : A.Adj x y) (live : ¬ Lone G x y)
    (a : (neighborsIn (augment G A) R x).card + (neighborsIn (augment G B) R x).card ≤ 10)
    (b : (neighborsIn (augment G A) R y).card + (neighborsIn (augment G B) R y).card ≤ 10) :
    11 ≤ (neighborsIn (augment G B) R x).card + (neighborsIn (augment G B) R y).card := by
  have away : y ∈ dual (augment G B) R x := mem_dual.mpr
    ⟨j,xy.ne.symm,fun e => c.disjoint i j xy (e.resolve_right live)⟩
  have h := (c.flip.augmented_thin (k := 9) bad).second_bound i away cuts.eight
  by_contra! low
  have clear (w) (m : w ∈ R) (e : B.Adj x w) (f : B.Adj y w) : False := by
    have pos : 0 < (label (augment G B) R x y).card :=
      card_pos.mpr ⟨w,mem_label.mpr ⟨m,.inl e,.inl f⟩⟩
    omega
  have t := move_edge c clear
  have other : y ∈ dual (augment G (withoutPair A x y)) R x :=
    mem_dual.mpr ⟨j,xy.ne.symm,fun e => (e.resolve_right live).2 (.inl ⟨rfl,rfl⟩)⟩
  have := (t.augmented_thin (k := 9) bad).second_bound i other cuts.eight
  obtain ⟨l,r⟩ := drop_edge i j xy live
  omega

set_option maxHeartbeats 800000 in
theorem StarCutoffs.exceptional_tf (cuts : StarCutoffs V offset)
    (hk : G.CliqueFree 4) (col : ColorableOn G R)
    (bad : ¬ FreeIn G R 10) (n : 40+offset ≤ R.card)
    (s : T ⊆ R) (high : ∀ x ∈ T, 8 ≤ (liveLink G R x).card) :
    TriangleFreeOn G T := by
  have bound {C D} (c : GoodOn G R C D) {v} (m : v ∈ T) :
      (neighborsIn (augment G C) R v).card + (neighborsIn (augment G D) R v).card ≤ 10 := by
    rw [combined_degree c (s m)]
    have := high v m
    have := live_size G R v
    have := degree_cap (k := 9) hk bad v
    omega
  have fork {C D} (c : GoodOn G R C D) {v w r} (i : v ∈ T) (j : w ∈ T) (l : r ∈ T)
      (a : C.Adj v w) (b : C.Adj v r) (e : G.Adj w r) : False := by
    have d := (c.cover (s j) (s l) e).resolve_left (c.redFree (s i) (s j) (s l) a b)
    have := cuts.opposite_eleven c bad n (s i) (s j) a
      (fun f => f.2 ⟨r,c.red b,e⟩) (bound c i) (bound c j)
    have := cuts.opposite_eleven c bad n (s i) (s l) b
      (fun f => f.2 ⟨w,c.red a,e.symm⟩) (bound c i) (bound c l)
    have := cuts.opposite_eleven c.flip bad n (s j) (s l) d
      (fun f => f.2 ⟨v,(c.red a).symm,(c.red b).symm⟩) (bound c.flip j) (bound c.flip l)
    have := ((c.augmented_thin (k := 9) bad).away (s i)).excludes (cuts.nine _)
    have := dual_size (G := augment G C) (s i)
    have := bound c i
    have := bound c j
    have := bound c l
    omega
  obtain ⟨A,B,c⟩ := col
  intro v w r i j l a b d
  rcases c.cover (s i) (s j) a with ab|ab <;>
    rcases c.cover (s i) (s l) b with ac|ac <;>
    rcases c.cover (s j) (s l) d with bc|bc <;>
    first | exact fork c i j l ab ac d | exact fork c.flip i j l ab ac d |
      exact fork c j i l ab.symm bc b | exact fork c.flip j i l ab.symm bc b |
      exact fork c l i j ac.symm bc.symm a | exact fork c.flip l i j ac.symm bc.symm a

theorem opposite_eleven (c : GoodOn G R A B) (bad : ¬ FreeIn G R 10) (n : 41 ≤ R.card)
    (i : x ∈ R) (j : y ∈ R) (xy : A.Adj x y) (live : ¬ Lone G x y)
    (a : (neighborsIn (augment G A) R x).card + (neighborsIn (augment G B) R x).card ≤ 10)
    (b : (neighborsIn (augment G A) R y).card + (neighborsIn (augment G B) R y).card ≤ 10) :
    11 ≤ (neighborsIn (augment G B) R x).card + (neighborsIn (augment G B) R y).card :=
  StarCutoffs.opposite_eleven .counting c bad n i j xy live a b

theorem exceptional_tf (hk : G.CliqueFree 4) (col : ColorableOn G R)
    (bad : ¬ FreeIn G R 10) (n : 41 ≤ R.card)
    (s : T ⊆ R) (high : ∀ x ∈ T, 8 ≤ (liveLink G R x).card) :
    TriangleFreeOn G T :=
  StarCutoffs.exceptional_tf .counting hk col bad n s high

end Erdos151.ActiveCuts
