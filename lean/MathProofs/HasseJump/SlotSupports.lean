import MathProofs.HasseJump.SlotLocal
import MathProofs.HasseJump.SlotSorting

/-! # Computing the supports of a local request

The palette test inspects only the output. A passing paint may still
have one extra input colour. Leaves ignore both child frames and unary
nodes ignore the right frame, so bounds for those lists are unnecessary.
-/
namespace HasseJump.Clique.Slots.Syntax.Compiler
open HasseTreedepth Param Extrema Finset
open scoped Classical
noncomputable section

def support (a : Node) (l r : Frame) := outputSet a.2 l.2.toFinset r.2.toFinset
def leftPins (a : Node) (l : Frame) := ports l.2.toFinset (if a.2.1 = 2 then false else a.1)
def rightPins (r : Frame) := ports r.2.toFinset true
def targetPins (a : Node) (l r : Frame) := ports (support a l r) a.1

private def coloursOf (a : Node) (l r : Frame) : List ℕ :=
  if a.2.1 = 0 then [] else if a.2.1 = 1 then [a.2.2.1] else
  if a.2.1 = 2 then l.2 ++ r.2 else
  if a.2.1 = 3 then l.2.map (Term.recode a.2.2.1 a.2.2.2) else l.2

private theorem coloursOf_set (a : Node) (l r : Frame) :
    (coloursOf a l r).toFinset = support a l r := by
  unfold coloursOf support outputSet
  split_ifs
  · simp
  · simp
  · ext x
    simp only [List.mem_toFinset,List.mem_append,mem_union]
  · ext x
    simp only [List.mem_toFinset,List.mem_map,mem_image]
  · rfl

private theorem port_list (xs : List ℕ) (b : Bool) :
    (xs.map (Prod.mk b) ×ˢ [false,true]).toFinset = ports xs.toFinset b := by
  apply Finset.ext
  rintro ⟨i,d⟩
  have both : d ∈ [false,true] := by cases d <;> simp
  simp only [ports,List.mem_toFinset,List.mem_product,both,and_true,List.mem_map,
    mem_product,mem_univ,mem_image]

private theorem joined (X Y : Pins) : (tokens X ++ tokens Y).toFinset = X ∪ Y := by
  have p (Z : Pins) : (tokens Z).Perm Z.toList := List.mergeSort_perm _ _
  ext i
  simp only [List.mem_toFinset,List.mem_append,(p X).mem_iff,(p Y).mem_iff,mem_toList,mem_union]

section Costs
variable {M : CostModel} {α : Type} [Code α] {A : α → Node} {L R : α → Frame}

private theorem pts_coloursOf (a : PTS M A) (l : PTS M L) (r : PTS M R) :
    PTS M fun q => coloursOf (A q) (L q) (R q) := by
  have tag := a.snd'.fst'
  have i := a.snd'.snd'.fst'
  have j := a.snd'.snd'.snd'
  have paint : PTS M fun q => (L q).2.map (Term.recode (A q).2.2.1 (A q).2.2.2) :=
    PTS.map₂ (F := fun q => Term.recode (A q).2.2.1 (A q).2.2.2) l.snd'
      (PTS.ite (c := fun q : α × ℕ => q.2 = (A q.1).2.2.1)
        (PTS.snd.beq (pts_up i)) (pts_up j) PTS.snd)
  exact PTS.ite (c := fun q => (A q).2.1 = 0) (tag.beq (PTS.const 0)) (PTS.const [])
    (PTS.ite (c := fun q => (A q).2.1 = 1) (tag.beq (PTS.const 1))
      (PTS.cons' i (PTS.const []))
      (PTS.ite (c := fun q => (A q).2.1 = 2) (tag.beq (PTS.const 2))
        (PTS.append' l.snd' r.snd')
        (PTS.ite (c := fun q => (A q).2.1 = 3) (tag.beq (PTS.const 3)) paint l.snd')))

theorem pts_support (a : PTS M A) (l : PTS M L) (r : PTS M R) :
    PTS M fun q => listing (support (A q) (L q) (R q)) :=
  ((pts_coloursOf a l r).comp pts_listing).of_eq fun q =>
    congrArg listing (coloursOf_set (A q) (L q) (R q)).symm

theorem pts_palette {K : α → ℕ} (k : PTS M K) (a : PTS M A) (l : PTS M L) (r : PTS M R) :
    PTS M fun q => decide (support (A q) (L q) (R q) ⊆ range (K q)) := by
  have ok := pts_allB (F := fun p : α × ℕ => decide (p.2 < K p.1))
    (pts_support a l r) (PTS.lt' PTS.snd (pts_up k))
  refine ok.of_eq fun q => Bool.eq_iff_iff.mpr ?_
  have mem (x : ℕ) (s : Finset ℕ) : x ∈ listing s ↔ x ∈ s := by
    rw [← List.mem_toFinset,listing_set]
  rw [decide_eq_true_eq,List.all_eq_true]
  exact ⟨fun h x hx => decide_eq_true (mem_range.mp (h ((mem x _).mp hx))),
    fun h x hx => mem_range.mpr (of_decide_eq_true (h x ((mem x _).mpr hx)))⟩

private theorem pts_ports {S : α → List ℕ} {B : α → Bool} (xs : PTS M S) (b : PTS M B) :
    PTS M fun q => tokens (ports (S q).toFinset (B q)) := by
  have cols : PTS M fun q => (S q).map (Prod.mk (B q)) :=
    PTS.map₂ (F := fun q => Prod.mk (B q)) xs ((pts_up b).pair PTS.snd)
  refine ((PTS.product' cols (PTS.const [false,true])).comp pts_tokens).of_eq fun q => ?_
  exact congrArg tokens (port_list (S q) (B q)).symm

theorem pts_leftPins (a : PTS M A) (l : PTS M L) :
    PTS M fun q => tokens (leftPins (A q) (L q)) :=
  pts_ports l.snd' (PTS.ite (c := fun q => (A q).2.1 = 2)
    (a.snd'.fst'.beq (PTS.const 2)) (PTS.const false) a.fst')

theorem pts_rightPins (r : PTS M R) : PTS M fun q => tokens (rightPins (R q)) :=
  pts_ports r.snd' (PTS.const true)

theorem pts_targetPins (a : PTS M A) (l : PTS M L) (r : PTS M R) :
    PTS M fun q => tokens (targetPins (A q) (L q) (R q)) := by
  refine (pts_ports (pts_support a l r) a.fst').of_eq fun q => ?_
  exact congrArg (fun s => tokens (ports s (A q).1)) (listing_set (support (A q) (L q) (R q))).symm

theorem pts_union {X Y : α → Pins} (x : PTS M fun q => tokens (X q))
    (y : PTS M fun q => tokens (Y q)) :
    PTS M fun q => tokens (X q ∪ Y q) :=
  ((PTS.append' x y).comp pts_tokens).of_eq fun q =>
    congrArg tokens (joined (X q) (Y q)).symm

end Costs

private theorem pin_count (s : Finset ℕ) (b : Bool) : (ports s b).card ≤ 2*s.card := by
  rw [ports,card_product,card_univ,Fintype.card_bool,Nat.mul_comm]
  exact Nat.mul_le_mul_left 2 card_image_le

private theorem paint_count {s : Finset ℕ} {i j k : ℕ}
    (h : s.image (Term.recode i j) ⊆ range k) : s.card ≤ 2*k := by
  by_cases live : s.Nonempty
  · obtain ⟨x,hx⟩ := live
    have pos := mem_range.mp (h (mem_image_of_mem (Term.recode i j) hx))
    have sub : s ⊆ insert i (range k) := by
      intro y hy
      by_cases e : y = i
      · exact mem_insert.mpr (Or.inl e)
      · have ok := h (mem_image_of_mem (Term.recode i j) hy)
        rw [Term.recode,ite_eq_right e] at ok
        exact mem_insert_of_mem ok
    have le := (card_le_card sub).trans (card_insert_le _ _)
    rw [card_range] at le
    omega
  · rw [not_nonempty_iff_eq_empty.mp live,card_empty]
    exact Nat.zero_le _

/-- A passing request only enumerates words of lengths at most four
times the palette bound, even if the argument frames are arbitrary. -/
theorem supports_small {k : ℕ} {a : Node} {l r : Frame} (h : support a l r ⊆ range k) :
    (targetPins a l r).card ≤ 4*k ∧
    (2 ≤ a.2.1 → (leftPins a l).card ≤ 4*k) ∧
    (a.2.1 = 2 → (rightPins r).card ≤ 4*k ∧ (leftPins a l ∪ rightPins r).card ≤ 4*k) := by
  have bound {s : Finset ℕ} (u : s ⊆ range k) : s.card ≤ k :=
    (card_le_card u).trans (card_range k).le
  have fork (e : a.2.1 = 2) : (leftPins a l).card ≤ 2*k ∧ (rightPins r).card ≤ 2*k := by
    have sub : l.2.toFinset ∪ r.2.toFinset ⊆ range k := by
      simpa [support,outputSet,e] using h
    have u : l.2.toFinset ⊆ range k := fun _ m => sub (mem_union.mpr (.inl m))
    have v : r.2.toFinset ⊆ range k := fun _ m => sub (mem_union.mpr (.inr m))
    unfold leftPins rightPins
    exact ⟨(pin_count _ _).trans (Nat.mul_le_mul_left 2 (bound u)),
      (pin_count _ _).trans (Nat.mul_le_mul_left 2 (bound v))⟩
  refine ⟨(pin_count (support a l r) a.1).trans (by have := bound h; omega),?_,?_⟩
  · intro nonleaf
    by_cases e : a.2.1 = 2
    · exact (fork e).1.trans (by omega)
    have nz : a.2.1 ≠ 0 := by omega
    have ne : a.2.1 ≠ 1 := by omega
    have le : l.2.toFinset.card ≤ 2*k := by
      by_cases paint : a.2.1 = 3
      · apply paint_count (i := a.2.2.1) (j := a.2.2.2)
        simpa [support,outputSet,paint] using h
      · have sub : l.2.toFinset ⊆ range k := by
          simpa [support,outputSet,nz,ne,e,paint] using h
        exact (bound sub).trans (by omega)
    unfold leftPins
    exact (pin_count l.2.toFinset _).trans (by omega)
  · intro e
    obtain ⟨u,v⟩ := fork e
    exact ⟨v.trans (by omega),(card_union_le (leftPins a l) (rightPins r)).trans (by omega)⟩

end
end HasseJump.Clique.Slots.Syntax.Compiler
