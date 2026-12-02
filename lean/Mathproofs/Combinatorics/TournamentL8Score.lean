import Mathproofs.Combinatorics.TournamentL8Embedding

/-! Exact score reduction for the final order-18 eight-leaf row. -/

namespace Sumner.HallRepair

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (A : V → V → Prop) [DecidableRel A]

/-- Original skeleton labels, with the exact signed arc directions. -/
def l8Arcs : List (Fin 18 × Fin 18) :=
  [(0,1),(2,1),(3,2),(3,4),(5,4),(6,4),(7,4),(8,4),(0,9),
   (10,9),(10,11),(11,12),(13,12),(13,14),(13,15),(13,16),(13,17)]

def L8Numbered : Prop :=
  ∃ f : Fin 18 ↪ V, ∀ i j : Fin 18, (i,j) ∈ l8Arcs → A (f i) (f j)

/-- Job pairs are (order, certified capacity), in decreasing surplus order. -/
def l8Needs : List (Fin 18 × List (ℕ × ℕ) × List (ℕ × ℕ)) :=
  [(2,[(6,10)],[(11,19)]),
   (3,[],[(12,20),(5,8)]),
   (11,[(11,19)],[(6,10)]),
   (12,[(12,20),(5,8)],[])]

def queueNeed (jobs : List (ℕ × ℕ)) : ℕ :=
  match jobs with
  | [] => 0
  | (b,c) :: rest => max c (b + queueNeed rest)

/-- These four pairs are computed by the queue recursion, not supplied as
    additional embedding assumptions. -/
theorem l8_need_exact :
    l8Needs.map (fun row => (row.1, queueNeed row.2.1, queueNeed row.2.2)) =
      [(2,10,19),(3,0,20),(11,19,10),(12,20,0)] := by
  decide

/-- Local tournament scores in a host of order 34 sum to 33. -/
theorem l8_score_sum (T : Tournament A)
    (hV : (Finset.univ : Finset V).card = 34) (z : V) :
    (inPool A Finset.univ z).card + (outPool A Finset.univ z).card = 33 := by
  let U : Finset V := Finset.univ
  have hu : inPool A U z ∪ outPool A U z = U.erase z := by
    ext y
    simp only [inPool, outPool, Finset.mem_union, Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro (⟨hy,h⟩ | ⟨hy,h⟩)
      · exact ⟨fun e => T.irrefl z (e ▸ h),hy⟩
      · exact ⟨fun e => T.irrefl z (e ▸ h),hy⟩
    · rintro ⟨hne,hy⟩
      rcases T.complete hne with h | h
      · exact Or.inl ⟨hy,h⟩
      · exact Or.inr ⟨hy,h⟩
  have hd : Disjoint (inPool A U z) (outPool A U z) := by
    refine Finset.disjoint_left.mpr ?_
    intro y hi ho
    exact T.asymm (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp ho).2
  have hz : z ∈ U := Finset.mem_univ z
  calc
    _ = (inPool A U z ∪ outPool A U z).card :=
      (Finset.card_union_of_disjoint hd).symm
    _ = (U.erase z).card := by rw [hu]
    _ = 33 := by
      rw [Finset.card_erase_of_mem hz]
      change (Finset.univ : Finset V).card - 1 = 33
      rw [hV]

/-- Exactly the remaining scores when those four queue windows are excluded. -/
theorem l8_score_window (d o : ℕ) (hs : d + o = 33) :
    ((∀ row ∈ l8Needs, ¬ (queueNeed row.2.1 ≤ d ∧ queueNeed row.2.2 ≤ o))
      ↔ (15 ≤ d ∧ 15 ≤ o)) := by
  constructor
  · intro h
    have h₂ := h (2,[(6,10)],[(11,19)]) (by decide)
    have h₃ := h (3,[],[(12,20),(5,8)]) (by decide)
    have h₁₁ := h (11,[(11,19)],[(6,10)]) (by decide)
    have h₁₂ := h (12,[(12,20),(5,8)],[]) (by decide)
    norm_num [queueNeed] at h₂ h₃ h₁₁ h₁₂
    omega
  · intro h row hr hfit
    simp [l8Needs] at hr
    rcases hr with h₂ | h₃ | h₁₁ | h₁₂
    all_goals
      subst row
      norm_num [queueNeed] at hfit
      omega

/-- Abstract two-job queue on one side. A job spends its actual order.
    The certificate interface yields its used seats inside every admissible
    pool, without conflating capacity with number of seats removed. -/
theorem l8_disjoint_queue_two (U : Finset V) (b₁ c₁ b₂ c₂ : ℕ)
    (h : queueNeed [(b₁,c₁),(b₂,c₂)] ≤ U.card)
    (h₁ : ∀ P : Finset V, c₁ ≤ P.card → ∃ R ⊆ P, R.card = b₁)
    (h₂ : ∀ P : Finset V, c₂ ≤ P.card → ∃ R ⊆ P, R.card = b₂) :
    ∃ R₁ R₂ : Finset V, R₁ ⊆ U ∧ R₂ ⊆ U ∧ R₁.card = b₁ ∧
      R₂.card = b₂ ∧ Disjoint R₁ R₂ := by
  let q := queueNeed [(b₂,c₂)]
  have hh : max c₁ (b₁ + q) ≤ U.card := h
  have hc₁ : c₁ ≤ U.card := (le_max_left _ _).trans hh
  obtain ⟨R₁,hR₁,hcR₁⟩ := h₁ U hc₁
  have hc₂ : c₂ ≤ (U \ R₁).card := by
    rw [Finset.card_sdiff_of_subset hR₁, hcR₁]
    have hsum := (le_max_right c₁ (b₁ + q)).trans hh
    have hq : c₂ ≤ q := le_max_left _ _
    omega
  obtain ⟨R₂,hR₂,hcR₂⟩ := h₂ (U \ R₁) hc₂
  refine ⟨R₁,R₂,hR₁,?_,hcR₁,hcR₂,Finset.disjoint_left.mpr ?_⟩
  · intro y hy
    exact (Finset.mem_sdiff.mp (hR₂ hy)).1
  · intro y hy₁ hy₂
    exact (Finset.mem_sdiff.mp (hR₂ hy₂)).2 hy₁

/-- Glue the previously kernel-verified semidegree branch to the four
    explicit score windows. The high-imbalance branch remains a premise:
    this result does not prove the proper pinned embedding capacities. -/
theorem l8_score_reduce {Goal : Prop} (T : Tournament A)
    (hV : (Finset.univ : Finset V).card = 34)
    (regular : L8Placement A → Goal)
    (imbalanced : ∀ z : V, ∀ row ∈ l8Needs,
      queueNeed row.2.1 ≤ (inPool A Finset.univ z).card →
      queueNeed row.2.2 ≤ (outPool A Finset.univ z).card → Goal) :
    Goal := by
  classical
  by_contra hn
  have good (z : V) : 15 ≤ (inPool A Finset.univ z).card ∧
      15 ≤ (outPool A Finset.univ z).card := by
    apply (l8_score_window _ _ (l8_score_sum A T hV z)).mp
    intro row hr hfit
    exact hn (imbalanced z row hr hfit.1 hfit.2)
  obtain ⟨P⟩ := exists_L8_placement A T hV (fun z => (good z).1) (fun z => (good z).2)
  exact hn (regular P)

/-- Number the grouped witness by the original skeleton labels. -/
theorem L8Placement.toNumbered (C : L8Placement A) : L8Numbered A := by
  classical
  let ei := (Finset.equivFinOfCardEq C.incoming_card).symm
  let eo := (Finset.equivFinOfCardEq C.outgoing_card).symm
  let i5 := ei 0
  let i6 := ei 1
  let i7 := ei 2
  let i8 := ei 3
  let o14 := eo 0
  let o15 := eo 1
  let o16 := eo 2
  let o17 := eo 3
  let f : Fin 18 → V :=
    ![C.torso.v3, C.torso.v2, C.torso.v1, C.torso.v0, C.inward, i5.val, i6.val, i7.val, i8.val, C.torso.v4, C.torso.v5, C.torso.v6, C.torso.v7, C.outward, o14.val, o15.val, o16.val, o17.val]
  let B := insert C.inward (insert C.outward C.torso.seats)
  have hOutNot : C.outward ∉ C.torso.seats := C.outward_fresh
  have hInNot : C.inward ∉ insert C.outward C.torso.seats := by
    simp [Finset.mem_insert, C.hubs_ne, C.inward_fresh]
  have cB : B.card = 10 := by
    change (insert C.inward (insert C.outward C.torso.seats)).card = 10
    rw [Finset.card_insert_of_notMem hInNot, Finset.card_insert_of_notMem hOutNot]
    change C.torso.seats.card + 1 + 1 = 10
    rw [show C.torso.seats.card = 8 from C.torso.distinct]
  have hBi : Disjoint B C.incomingLeaves := by
    refine Finset.disjoint_left.mpr ?_
    intro z hz hi
    obtain ⟨hr,hx,hy,_⟩ := C.in_clear z hi
    simpa [B, Finset.mem_insert, hr, hx, hy] using hz
  have hBo : Disjoint B C.outgoingLeaves := by
    refine Finset.disjoint_left.mpr ?_
    intro z hz ho
    obtain ⟨hr,hx,hy,_⟩ := C.out_clear z ho
    simpa [B, Finset.mem_insert, hr, hx, hy] using hz
  have hUo : Disjoint (B ∪ C.incomingLeaves) C.outgoingLeaves := by
    refine Finset.disjoint_left.mpr ?_
    intro z hz ho
    rcases Finset.mem_union.mp hz with hb | hi
    · exact Finset.disjoint_left.mp hBo hb ho
    · exact Finset.disjoint_left.mp C.leaves_disjoint hi ho
  have hc : ((B ∪ C.incomingLeaves) ∪ C.outgoingLeaves).card = 18 := by
    rw [Finset.card_union_of_disjoint hUo, Finset.card_union_of_disjoint hBi,
      cB, C.incoming_card, C.outgoing_card]
  let I := (Finset.univ : Finset (Fin 18)).image f
  have in_image (j : Fin 18) : f j ∈ I :=
    Finset.mem_image.mpr ⟨j,Finset.mem_univ j,rfl⟩
  have hsub : (B ∪ C.incomingLeaves) ∪ C.outgoingLeaves ⊆ I := by
    intro z hz
    rcases Finset.mem_union.mp hz with hz | hzo
    · rcases Finset.mem_union.mp hz with hzb | hzi
      · have h : z = C.inward ∨ z = C.outward ∨ z = C.torso.v7 ∨
            z = C.torso.v6 ∨ z = C.torso.v5 ∨ z = C.torso.v4 ∨
            z = C.torso.v3 ∨ z = C.torso.v2 ∨ z = C.torso.v1 ∨ z = C.torso.v0 := by
          simpa [B, L8Torso.seats, Finset.mem_insert, Finset.mem_singleton] using hzb
        rcases h with h | h | h | h | h | h | h | h | h | h
        all_goals subst z
        · exact in_image 4
        · exact in_image 13
        · exact in_image 12
        · exact in_image 11
        · exact in_image 10
        · exact in_image 9
        · exact in_image 0
        · exact in_image 1
        · exact in_image 2
        · exact in_image 3
      · let p : ↥C.incomingLeaves := ⟨z,hzi⟩
        obtain ⟨k,hk⟩ := ei.surjective p
        fin_cases k
        · have he : i5.val = z := congrArg Subtype.val hk
          exact he ▸ in_image 5
        · have he : i6.val = z := congrArg Subtype.val hk
          exact he ▸ in_image 6
        · have he : i7.val = z := congrArg Subtype.val hk
          exact he ▸ in_image 7
        · have he : i8.val = z := congrArg Subtype.val hk
          exact he ▸ in_image 8
    · let p : ↥C.outgoingLeaves := ⟨z,hzo⟩
      obtain ⟨k,hk⟩ := eo.surjective p
      fin_cases k
      · have he : o14.val = z := congrArg Subtype.val hk
        exact he ▸ in_image 14
      · have he : o15.val = z := congrArg Subtype.val hk
        exact he ▸ in_image 15
      · have he : o16.val = z := congrArg Subtype.val hk
        exact he ▸ in_image 16
      · have he : o17.val = z := congrArg Subtype.val hk
        exact he ▸ in_image 17
  have hlo : 18 ≤ I.card := by simpa only [hc] using Finset.card_le_card hsub
  have hhi : I.card ≤ 18 := by
    dsimp [I]
    simpa using (Finset.card_image_le (f := f) (s := (Finset.univ : Finset (Fin 18))))
  have hcard : I.card = (Finset.univ : Finset (Fin 18)).card := by rw [Finset.card_univ, Fintype.card_fin]; omega
  have hinj : Function.Injective f := by
    have hi := Finset.card_image_iff.mp hcard
    intro x y h
    exact hi (Finset.mem_univ x) (Finset.mem_univ y) h
  refine ⟨⟨f,hinj⟩,?_⟩
  intro i j h
  have he := h
  simp only [l8Arcs, List.mem_cons, Prod.mk.injEq] at he
  change A (f i) (f j)
  rcases he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | hnil
  · exact C.torso.e32
  · exact C.torso.e12
  · exact C.torso.e01
  · exact C.inward_arc
  · exact (C.in_clear _ (i5.property)).2.2.2
  · exact (C.in_clear _ (i6.property)).2.2.2
  · exact (C.in_clear _ (i7.property)).2.2.2
  · exact (C.in_clear _ (i8.property)).2.2.2
  · exact C.torso.e34
  · exact C.torso.e54
  · exact C.torso.e56
  · exact C.torso.e67
  · exact C.outward_arc
  · exact (C.out_clear _ (o14.property)).2.2.2
  · exact (C.out_clear _ (o15.property)).2.2.2
  · exact (C.out_clear _ (o16.property)).2.2.2
  · exact (C.out_clear _ (o17.property)).2.2.2
  · exact False.elim (by simpa using hnil)


/-- Kernel-ready statement separating the verified Hall side from the
    four still-external proper rooted-queue embedding certificates. -/
theorem l8_numbered_of_queue_certificates (T : Tournament A)
    (hV : (Finset.univ : Finset V).card = 34)
    (cert : ∀ z : V, ∀ row ∈ l8Needs,
      queueNeed row.2.1 ≤ (inPool A Finset.univ z).card →
      queueNeed row.2.2 ≤ (outPool A Finset.univ z).card → L8Numbered A) :
    L8Numbered A :=
  l8_score_reduce A T hV (fun C => L8Placement.toNumbered A C) cert

#print axioms Sumner.HallRepair.l8_need_exact
#print axioms Sumner.HallRepair.l8_score_sum
#print axioms Sumner.HallRepair.l8_score_window
#print axioms Sumner.HallRepair.l8_disjoint_queue_two
#print axioms Sumner.HallRepair.l8_score_reduce

#print axioms Sumner.HallRepair.L8Placement.toNumbered
#print axioms Sumner.HallRepair.l8_numbered_of_queue_certificates

end Sumner.HallRepair
