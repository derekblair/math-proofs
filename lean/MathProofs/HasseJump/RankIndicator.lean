import MathProofs.HasseJump.RankBlocks
import MathProofs.HasseJump.SignedDecisions

/-! # The signed vertex-order indicator and arbitrary selection statistics -/
namespace HasseJump.Sheets
open Finset URMTreewidth SignedBags Relation
open scoped Classical

abbrev Arcs (V : Type) := V → V → Bool

variable {V : Type} [DecidableEq V] [Fintype V] {E S : Arcs V}

/-- In a disjoint union of directed paths the vertices without an
outgoing arc are representatives, including the isolated vertices. -/
theorem blocks_add_arcs [DecidableEq (Block S)] (ho : OutOk S) (hi : InOk S)
    (d : V → ℕ) (inc : ∀ x y, S x y → d x < d y) :
    (univ.image (blockOf S)).card + cardRel S = Fintype.card V := by
  let U := univ \ tailsOf S
  have sink {x : V} (hx : x ∈ U) {y : V} (p : ReflTransGen (fun a b => S a b = true) x y) :
      x = y := by
    rcases p.cases_head with e|⟨z,h,_⟩
    · exact e
    · exact ((mem_sdiff.mp hx).2 (mem_tailsOf.mpr ⟨z,h⟩)).elim
  have inj : Set.InjOn (blockOf S) ↑U := by
    intro x hx y hy e
    rcases block_comparable ho hi e with p|p
    · exact sink hx p
    · exact (sink hy p).symm
  have eq : univ.image (blockOf S) = U.image (blockOf S) := by
    apply Subset.antisymm _ (image_subset_image (subset_univ _))
    intro i h
    obtain ⟨x,_,rfl⟩ := mem_image.mp h
    let A := univ.filter fun y => blockOf S y = blockOf S x
    obtain ⟨y,hy,m⟩ := exists_max_image A d ⟨x,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
    have e := (mem_filter.mp hy).2
    refine mem_image.mpr ⟨y,mem_sdiff.mpr ⟨mem_univ _,?_⟩,e⟩
    intro t
    obtain ⟨z,hz⟩ := mem_tailsOf.mp t
    have yz : blockOf S y = blockOf S z := Quot.sound hz
    exact (m z (mem_filter.mpr ⟨mem_univ _,yz.symm.trans e⟩)).not_gt (inc y z hz)
  rw [eq,card_image_of_injOn inj,cardRel_eq_card_tailsOf S ho,
    show U = univ \ tailsOf S from rfl,card_sdiff_of_subset (subset_univ _),card_univ,
    Nat.sub_add_cancel (card_le_univ _)]

/-- A rank assignment leaves no choice about which covers are required. -/
def tied (E : Arcs V) (f : V → ℕ) : Arcs V :=
  fun x y => E x y && decide (f x = f y)

omit [DecidableEq V] [Fintype V] in
theorem tied_eq {f : V → ℕ} (h : Real E S f) : tied E f = S := by
  funext x y
  apply Bool.eq_iff_iff.mpr
  simp only [tied,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨e,u⟩
    cases a : S x y with
    | true => rfl
    | false => exact (((h.2.2.2 x y e).2 a).ne u).elim
  · intro a
    exact ⟨h.1 x y a,(h.2.2.2 x y (h.1 x y a)).1 a⟩

theorem indicator (d : V → ℕ) (inc : ∀ x y, E x y → d x < d y) (S : Arcs V) :
    integral univ (fun f => if Real E S f then polarity (cardRel S) else 0) =
      if Feasible E S then polarity (Fintype.card V) else 0 := by
  by_cases h : Feasible E S
  · have sub := h.1
    let : Finite (Block S) := Finite.of_surjective (blockOf S) Quot.exists_rep
    obtain ⟨g,hg⟩ := (dag_iff_rank _).mp ((labels_iff_block_dag sub).mp h.2.2.2)
    have eq := block_integral (blockOf S) (blockEdge E S) g hg univ
    have c := blocks_add_arcs h.2.1 h.2.2.1 d (fun x y a => inc x y (sub x y a))
    rw [ite_eq_left h,← c,polarity_add,← eq]
    unfold integral
    rw [sum_mul]
    apply sum_congr rfl
    intro w _
    dsimp only
    by_cases l : LabelOk E S (rank w)
    · rw [ite_eq_left (show Real E S (rank w) from ⟨sub,h.2.1,h.2.2.1,l⟩),
        ite_eq_left ((respects_iff sub _).mpr l),mul_one]
    · simp only [ite_eq_right (show ¬ Real E S (rank w) from fun t => l t.2.2.2),
        ite_eq_right (mt (respects_iff sub (rank w)).mp l),mul_zero,zero_mul]
  · rw [ite_eq_right h,integral]
    apply sum_eq_zero
    intro w _
    have bad : ¬ Real E S (rank w) := fun a => h ⟨a.1,a.2.1,a.2.2.1,_,a.2.2.2⟩
    simp only [ite_eq_right bad,mul_zero]

noncomputable def observe (E : Arcs V) (F : Arcs V → ℤ) (f : V → ℕ) : ℤ :=
  let T := tied E f
  if Real E T f then polarity (cardRel T) * F T else 0

theorem observe_sum (E : Arcs V) (F : Arcs V → ℤ) (f : V → ℕ) :
    observe E F f =
      ∑ S : Arcs V, (if Real E S f then polarity (cardRel S) else 0) * F S := by
  rw [sum_eq_single_of_mem (tied E f) (mem_univ _)]
  · simp only [observe,ite_mul,zero_mul]
  · intro S _ ne
    rw [ite_eq_right (show ¬ Real E S f from fun h => ne (tied_eq h).symm),zero_mul]

/-- Includes all observables, in particular a weight level with a prefix
of prescribed decisions. No residual multiplicity from rank witnesses. -/
theorem statistics (d : V → ℕ) (inc : ∀ x y, E x y → d x < d y) (F : Arcs V → ℤ) :
    polarity (Fintype.card V) * integral univ (observe E F) =
      ∑ S ∈ univ.filter (Feasible E), F S := by
  have expand : integral univ (observe E F) =
      ∑ S : Arcs V, integral univ (fun f =>
        if Real E S f then polarity (cardRel S) else 0) * F S := by
    unfold integral
    simp_rw [observe_sum,mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro S _
    rw [sum_mul]
    exact sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm
  rw [expand,mul_sum,sum_filter]
  apply sum_congr rfl
  intro S _
  rw [indicator d inc S,← mul_assoc]
  by_cases h : Feasible E S
  · rw [ite_eq_left h,ite_eq_left h,polarity_sq,one_mul]
  · rw [ite_eq_right h,ite_eq_right h,mul_zero,zero_mul]

end HasseJump.Sheets
