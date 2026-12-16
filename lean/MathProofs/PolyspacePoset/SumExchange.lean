import MathProofs.PolyspacePoset.Projection

/-! Sum the incidence identity, keeping repeated signed forms. -/
namespace PolyspacePoset.Volume
open Finset
variable {α : Type} [DecidableEq α] [PartialOrder α] [DecidableLT α]

omit [DecidableLT α] in
theorem exchange {H P : Finset α} {ys : List α} (hy : ys.Nodup)
    (d : Disjoint H ys.toFinset) (sub : H ∪ ys.toFinset ⊆ P) (ts : List (Form α))
    (good : ∀ t ∈ ts, Supported H t ∧ ys.length = t.factors.length) :
    (P.card.factorial:ℚ) * pathSum (families H ts) =
    ∑ v ∈ arrangements P, flag (respects v H) * (ts.map (incidence v ys)).sum := by
  induction ts with
  | nil => simp [pathSum,families]
  | cons t ts ih =>
    have k := good t (List.mem_cons_self ..)
    have a := incidence_family k.1 hy d k.2 sub
    have b := ih (fun u h => good u (List.mem_cons_of_mem t h))
    have e : pathSum (families H (t::ts)) = pathSum (family H t) + pathSum (families H ts) := by
      simp [families,pathSum]
    rw [e,mul_add,a,b,← sum_add_distrib]
    apply sum_congr rfl
    intro v hv
    rw [unique_projection hv (subset_union_left.trans sub),List.map_cons,List.sum_cons,mul_add]

theorem volume_expansion {H P : Finset α} {cs : List (Component α)}
    (hn : (cs.flatMap members).Nodup) (d : Disjoint H (cs.flatMap members).toFinset)
    (sub : H ∪ (cs.flatMap members).toFinset ⊆ P) :
    (P.card.factorial:ℚ) * pathSum (families H (generate H cs initial)) =
    ∑ v ∈ arrangements P, flag (respects v H) * (cs.map (contribution H v)).prod := by
  have g : Supported H initial := by constructor <;> simp [initial]
  rw [exchange hn d sub _ (fun t ht => ⟨(generate_spec g ht).1,by
    rw [(generate_spec g ht).2,← mass_eq]; simp [mass,initial]⟩)]
  apply sum_congr rfl
  intro v _
  have k := expand_incidence H v cs (ys := []) (t := initial) rfl
  have e : incidence v [] initial = 1 := by simp [incidence,initial,flag,meets]
  rw [List.nil_append,e,one_mul] at k
  rw [k]

end PolyspacePoset.Volume
