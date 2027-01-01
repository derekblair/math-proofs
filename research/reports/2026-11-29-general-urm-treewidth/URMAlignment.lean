import URMInduced

namespace URMForestLift.Reduction.Piece
open Order Order.PartialIso

/-- Extend the map of pinned rational values, including repetitions, to
all hidden values. Seed the countable-order construction with the pins. -/
theorem align {T : Type} [Fintype T] (r t : T → ℚ)
    (h : ∀ i j, r i ≤ r j ↔ t i ≤ t j) :
    ∃ f : ℚ ↪o ℚ, ∀ i, f (r i) = t i := by
  classical
  let pins : PartialIso ℚ ℚ := ⟨Finset.univ.image (fun i => (r i,t i)), by
    intro p hp q hq
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hq
    change cmp (r i) (r j) = cmp (t i) (t j)
    rcases lt_trichotomy (r i) (r j) with l|e|g
    · exact ((cmp_eq_lt_iff _ _).mpr l).trans
        ((cmp_eq_lt_iff _ _).mpr (lt_of_not_ge (mt (h j i).mpr l.not_ge))).symm
    · have eq := le_antisymm ((h i j).mp e.le) ((h j i).mp e.ge)
      simp [e,eq]
    · exact ((cmp_eq_gt_iff _ _).mpr g).trans
        ((cmp_eq_gt_iff _ _).mpr (lt_of_not_ge (mt (h i j).mpr g.not_ge))).symm⟩
  let J := idealOfCofinals pins (definedAtLeft ℚ)
  let F (x : ℚ) := funOfIdeal x J (cofinal_meets_idealOfCofinals pins (definedAtLeft ℚ) x)
  have mono : StrictMono (fun x => (F x).val) := by
    intro x y
    obtain ⟨a,ha,hx⟩ := (F x).property
    obtain ⟨b,hb,hy⟩ := (F y).property
    obtain ⟨c,_,ac,bc⟩ := J.directed a ha b hb
    exact (lt_iff_lt_of_cmp_eq_cmp (c.property _ (ac hx) _ (bc hy))).mp
  refine ⟨OrderEmbedding.ofStrictMono _ mono, fun i => ?_⟩
  obtain ⟨a,ha,hx⟩ := (F (r i)).property
  obtain ⟨c,_,ac,pc⟩ := J.directed a ha pins (mem_idealOfCofinals _ _)
  have pin : (r i,t i) ∈ pins.val := Finset.mem_image_of_mem _ (Finset.mem_univ i)
  exact (cmp_eq_eq_iff _ _).mp ((c.property _ (ac hx) _ (pc pin)).symm.trans (cmp_self_eq_eq _))

def move (f : ℚ ↪o ℚ) (w : ℚ ×ₗ Bool) : ℚ ×ₗ Bool :=
  toLex (f (ofLex w).1,(ofLex w).2)

theorem move_strict (f : ℚ ↪o ℚ) : StrictMono (move f) := by
  intro x y h
  rw [Prod.Lex.lt_iff] at h
  exact Prod.Lex.toLex_lt_toLex.mpr
    (h.imp (fun z => f.strictMono z) (fun z => ⟨congrArg f z.1,z.2⟩))

theorem move_score {I V : Type} (p : I → V × V) (m : I → Bool) (r : V → ℚ)
    (f : ℚ ↪o ℚ) :
    (scored p m (f ∘ r)).weight = move f ∘ (scored p m r).weight := by
  funext i
  simp [scored,move, f.monotone.map_min]

end URMForestLift.Reduction.Piece
#print axioms URMForestLift.Reduction.Piece.align
#print axioms URMForestLift.Reduction.Piece.move_strict
#print axioms URMForestLift.Reduction.Piece.move_score
