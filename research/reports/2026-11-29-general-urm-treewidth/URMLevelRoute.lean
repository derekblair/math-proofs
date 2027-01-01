import URMLevelOrder

namespace URMForestLift.Reduction.Cut.Census
open Finset URMSignedRank.Fiber
variable {α β : Type} [LinearOrder α] [LinearOrder β]

def colour (A B : Finset α) (x : α) :=
  if x ∈ A then (if x ∈ B then Move.tie else Move.left) else Move.right

def route (A B : Finset α) := (asc (A ∪ B)).map (colour A B)

theorem route_image (A B : Finset α) {f : α → β} (hf : StrictMono f) :
    route (A.image f) (B.image f) = route A B := by
  simp only [route,← image_union,asc_image _ hf,List.map_map,Function.comp_def,colour,
    mem_emb A hf,mem_emb B hf]
  rfl

theorem route_sets {A B C D : Finset α} (u : A ∪ B = C ∪ D)
    (e : route A B = route C D) : A = C ∧ B = D := by
  unfold route at e
  rw [← u] at e
  have both (x : α) : (x ∈ A ↔ x ∈ C) ∧ (x ∈ B ↔ x ∈ D) := by
    by_cases hx : x ∈ A ∪ B
    · have eq := maps_eq e x (by simpa [asc] using hx)
      have a := mem_union.mp hx
      rw [u] at hx
      have b := mem_union.mp hx
      by_cases ha : x ∈ A <;> by_cases hb : x ∈ B <;>
        by_cases hc : x ∈ C <;> by_cases hd : x ∈ D <;>
        simp [colour,ha,hb,hc,hd] at a b eq ⊢
    · have ha : x ∉ A := fun h => hx (mem_union_left _ h)
      have hb : x ∉ B := fun h => hx (mem_union_right _ h)
      rw [u] at hx
      have hc : x ∉ C := fun h => hx (mem_union_left _ h)
      have hd : x ∉ D := fun h => hx (mem_union_right _ h)
      simp [ha,hb,hc,hd]
  exact ⟨Finset.ext fun i => (both i).1,Finset.ext fun i => (both i).2⟩

/-- The directions alone recover the two value sets up to a *single*
change of scale. This also deals with equal private levels. -/
theorem route_align {A B C D : Finset ℚ} (e : route A B = route C D) :
    ∃ f : ℚ ↪o ℚ, A.image f = C ∧ B.image f = D := by
  have size : (A ∪ B).card = (C ∪ D).card := by
    simpa [route,asc] using congrArg List.length e
  obtain ⟨f,hf⟩ := align_set _ _ size
  rw [image_union] at hf
  exact ⟨f,route_sets hf ((route_image A B f.strictMono).trans e)⟩

theorem route_code {L R : Finset ℕ} {A B : Finset ℚ} (h : pattern L R = route A B) :
    ∃ f : ℚ ↪o ℚ, L.image (scale f) = A ∧ R.image (scale f) = B := by
  have eq : route (L.image (scale unitScale)) (R.image (scale unitScale)) = route A B :=
    (route_image L R (scale_mono unitScale)).trans h
  obtain ⟨f,l,r⟩ := route_align eq
  rw [image_image] at l r
  exact ⟨f,l,r⟩

theorem below (A : Finset ℚ) : ∃ x : ℚ, ∀ y ∈ A, x < y := by
  by_cases h : A.Nonempty
  · obtain ⟨x,hx⟩ := exists_lt (A.min' h)
    exact ⟨x,fun y hy => hx.trans_le (min'_le _ _ hy)⟩
  · exact ⟨0,fun y hy => (h ⟨y,hy⟩).elim⟩

theorem prepend {A B : Finset ℚ} {x : ℚ} (lt : ∀ y ∈ A ∪ B, x < y) :
    route (insert x A) B = .left :: route A B ∧
    route A (insert x B) = .right :: route A B ∧
    route (insert x A) (insert x B) = .tie :: route A B := by
  have ha : x ∉ A := fun h => lt_irrefl _ (lt x (mem_union_left _ h))
  have hb : x ∉ B := fun h => lt_irrefl _ (lt x (mem_union_right _ h))
  have old : x ∉ asc (A ∪ B) := by simp [asc,ha,hb]
  have head : asc (insert x (A ∪ B)) = x :: asc (A ∪ B) := by
    symm
    apply asc_eq
    · exact List.pairwise_cons.mpr ⟨fun y hy => (lt y (by simpa [asc] using hy)).le,
        Finset.pairwise_sort _ _⟩
    · exact List.nodup_cons.mpr ⟨old,Finset.sort_nodup _ _⟩
    · simp [asc]
  have a : insert x A ∪ B = insert x (A ∪ B) := by ext; simp [or_assoc]
  have b : A ∪ insert x B = insert x (A ∪ B) := by ext; simp [or_assoc,or_left_comm]
  have c : insert x A ∪ insert x B = insert x (A ∪ B) := by ext; simp only [mem_union,mem_insert]; tauto
  have tail (y) (hy : y ∈ asc (A ∪ B)) : y ≠ x := fun eq => old (eq ▸ hy)
  simp only [route,a,b,c,head,List.map_cons,List.cons.injEq]
  refine ⟨⟨by simp [colour,hb],?_⟩,⟨by simp [colour,ha],?_⟩,⟨by simp [colour],?_⟩⟩
  all_goals
    apply List.map_congr_left
    intro y hy
    simp [colour,tail y hy]

theorem build_route (w : Chain Bool Bool) :
    ∃ A B : Finset ℚ, route A B = w.map direction ∧
      A.card = (restrictL w).length ∧ B.card = (restrictR w).length := by
  induction w with
  | nil => exact ⟨∅,∅,by simp [route,asc,restrictL,restrictR]⟩
  | cons m w ih =>
    obtain ⟨A,B,e,l,r⟩ := ih
    obtain ⟨x,lt⟩ := below (A ∪ B)
    have ha : x ∉ A := fun h => lt_irrefl _ (lt x (mem_union_left _ h))
    have hb : x ∉ B := fun h => lt_irrefl _ (lt x (mem_union_right _ h))
    obtain ⟨a,b,c⟩ := prepend (A := A) (B := B) lt
    cases m with
    | left i => exact ⟨insert x A,B,by simp [a,e,l,r,direction,restrictL,restrictR,ha]⟩
    | right j => exact ⟨A,insert x B,by simp [b,e,l,r,direction,restrictL,restrictR,hb]⟩
    | tie i j => exact ⟨insert x A,insert x B,
        by simp [c,e,l,r,direction,restrictL,restrictR,ha,hb]⟩

end URMForestLift.Reduction.Cut.Census
#print axioms URMForestLift.Reduction.Cut.Census.route_image
#print axioms URMForestLift.Reduction.Cut.Census.route_sets
#print axioms URMForestLift.Reduction.Cut.Census.route_align
#print axioms URMForestLift.Reduction.Cut.Census.route_code
#print axioms URMForestLift.Reduction.Cut.Census.below
#print axioms URMForestLift.Reduction.Cut.Census.prepend
#print axioms URMForestLift.Reduction.Cut.Census.build_route
