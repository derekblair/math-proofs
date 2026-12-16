import MathProofs.PolyspacePoset.Cancellation

/-! Eliminate one component at a time, including the contributions of
all not-yet-eliminated components in the multiplier. -/
namespace PolyspacePoset.Volume
open Finset
variable {α : Type} [DecidableEq α] [PartialOrder α] [DecidableLT α]
  {P H : Finset α} {v w : List α}

theorem accepts_congr (h : ∀ x ∈ H, v.idxOf x = w.idxOf x)
    (c : Component α) (e : ∀ x ∈ members c, v.idxOf x = w.idxOf x) :
    acceptsUnit v H c ↔ acceptsUnit w H c := by
  cases c with
  | single a => exact between_congr h (e a (by simp [members])) _
  | pair a b =>
    have x := e a (by simp [members])
    have y := e b (by simp [members])
    simp only [acceptsUnit,between_congr h x,between_congr h y,x,y]

theorem eliminate (cs : List (Component α)) (ok : ∀ c ∈ cs, SoundUnit c)
    (n : (cs.flatMap members).Nodup) (sub : (cs.flatMap members).toFinset ⊆ P)
    (d : Disjoint H (cs.flatMap members).toFinset)
    (F : List α → ℚ) (zero : ∀ v, ¬respects v H → F v = 0)
    (fixed : Unchanged (cs.flatMap members).toFinset F) :
    (∑ v ∈ arrangements P, F v * (cs.map (contribution H v)).prod) =
      2^cs.length * ∑ v ∈ arrangements P, F v * flag (∀ c ∈ cs, acceptsUnit v H c) := by
  induction cs generalizing F with
  | nil =>
    simp only [List.map_nil,List.prod_nil,List.length_nil,pow_zero,one_mul,mul_one]
    exact sum_congr rfl fun v _ => by rw [flag_yes (by simp),mul_one]
  | cons c cs ih =>
    rw [List.flatMap_cons] at n
    rw [List.flatMap_cons,List.toFinset_append] at sub d fixed
    obtain ⟨_,nd,apart⟩ := block_split n
    have l := disjoint_union_right.mp d
    have u := union_subset_iff.mp sub
    let G := fun v => F v * (cs.map (contribution H v)).prod
    let J := fun v => F v * flag (acceptsUnit v H c)
    have fg : Unchanged (members c).toFinset G := by
      intro a ha b hb v
      unfold G
      rw [fixed a (mem_union_left _ ha) b (mem_union_left _ hb)]
      have eq : cs.map (contribution H (exchangeAt a b v)) = cs.map (contribution H v) := by
        apply List.map_congr_left
        intro t ht
        exact contribution_congr (unaffected l.1 ha hb v) t (fun x hx =>
          unaffected apart.symm ha hb v x
            (List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨t,ht,hx⟩)))
      rw [eq]
    have fj : Unchanged (cs.flatMap members).toFinset J := by
      intro a ha b hb v
      unfold J
      rw [fixed a (mem_union_right _ ha) b (mem_union_right _ hb),
        accepts_congr (unaffected l.2 ha hb v) c
          (fun x hx => unaffected apart ha hb v x (List.mem_toFinset.mpr hx))]
    have start := replace_one G (fun v h => by simp [G,zero v h]) c
      (ok c (List.mem_cons_self ..)) u.1 l.1 fg
    have tail := ih (fun t ht => ok t (List.mem_cons_of_mem _ ht)) nd u.2 l.2 J
      (fun v h => by simp [J,zero v h]) fj
    calc
      _ = ∑ v ∈ arrangements P, G v * contribution H v c := by
        exact sum_congr rfl fun v _ => by simp only [G,List.map_cons,List.prod_cons]; ring
      _ = _ := start
      _ = 2 * ∑ v ∈ arrangements P, J v * (cs.map (contribution H v)).prod := by
        rw [mul_sum]
        exact sum_congr rfl fun v _ => by unfold G J; ring
      _ = _ := by
        rw [tail,List.length_cons,pow_succ',mul_assoc]
        simp only [List.forall_mem_cons,flag_and,J,mul_assoc]

omit [DecidableLT α] in
theorem core_fixed {S : Finset α} (d : Disjoint H S) : Unchanged S (fun v => flag (respects v H)) := by
  intro a ha b hb v
  have h := unaffected d ha hb v
  have k : respects (exchangeAt a b v) H ↔ respects v H :=
    ⟨fun m i hi j hj e => by rw [← h _ hi,← h _ hj]; exact m i hi j hj e,
     fun m i hi j hj e => by rw [h _ hi,h _ hj]; exact m i hi j hj e⟩
  exact congrArg flag (propext k)

end PolyspacePoset.Volume
