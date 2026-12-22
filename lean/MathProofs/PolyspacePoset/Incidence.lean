import MathProofs.PolyspacePoset.FullTests

/-! Exchange the sum of rational paths for a sum of signed incidences
of full permutations. The auxiliary labels are consumed in factor order. -/
namespace PolyspacePoset.Volume
open Finset
variable {α : Type} [DecidableEq α]

noncomputable def incidence (v ys : List α) (t : Form α) :=
  (t.coeff:ℚ) * flag (meets v (ys.zip t.factors)) *
    flag (∀ g ∈ t.tests, separates v g = g.want)

theorem incidence_mul (v zs : List α) {ys : List α} {t : Form α} (l : ys.length = t.factors.length)
    (u : Form α) : incidence v (ys ++ zs) (product t u) = incidence v ys t * incidence v zs u := by
  have ma (ps qs : List (α × Endpoint α)) :
      meets v (ps ++ qs) ↔ meets v ps ∧ meets v qs := by simp only [meets,List.forall_mem_append]
  simp only [incidence,product,List.zip_append l,ma,List.forall_mem_append,flag_and,Int.cast_mul]
  ring

def signedMass (p : ℤ × List ℕ) := (p.1:ℚ) * (p.2.map fun d : ℕ => (d:ℚ)⁻¹).prod

theorem incidence_word {P : Finset α} {ys w : List α} {t : Form α} (ok : Supported w.toFinset t)
    (hn : w.Nodup) (hy : ys.Nodup) (d : Disjoint w.toFinset ys.toFinset)
    (l : ys.length = t.factors.length) (s : w.toFinset ∪ ys.toFinset ⊆ P) :
    (P.card.factorial:ℚ) * signedMass (signedWord t w) =
      ∑ v ∈ arrangements P, flag (Ordered v w) * incidence v ys t := by
  let a : ℚ := if enabled t && passes t ∅ w then t.coeff else 0
  have k := deadlines_average (t := t) hy d l (mem_arrangements.mpr ⟨hn,rfl⟩) s
  have e : signedMass (signedWord t w) = a * reciprocal t ∅ w := by
    cases e : enabled t <;> cases k : passes t ∅ w <;> simp [signedMass,signedWord,a,reciprocal,e,k]
  rw [e,mul_left_comm,← k,mul_sum]
  refine sum_congr rfl fun v _ => ?_
  by_cases o : Ordered v w
  · rw [flag_yes o,one_mul]
    have eq : a = (t.coeff:ℚ) * flag (t.factors.all nonzero = true ∧
        ∀ g ∈ t.tests, separates v g = g.want) := by
      rw [← gate_position o ok]
      by_cases test : (enabled t && passes t ∅ w) = true
      · simp [a,test,flag_yes]
      · simp [a,test,flag_no]
    rw [eq,flag_and,incidence,← position_tests o ok d l,flag_and]
    ring
  · rw [flag_no o,flag_no (fun h => o (race_order hn h)),mul_zero,zero_mul]

variable [PartialOrder α]

theorem incidence_family {H P : Finset α} {ys : List α} {t : Form α} (ok : Supported H t)
    (hy : ys.Nodup) (d : Disjoint H ys.toFinset)
    (l : ys.length = t.factors.length) (s : H ∪ ys.toFinset ⊆ P) :
    (P.card.factorial:ℚ) * pathSum (family H t) =
      ∑ v ∈ arrangements P, (∑ w ∈ extensions H, flag (Ordered v w)) * incidence v ys t := by
  change _ * ((family H t).map signedMass).sum = _
  rw [family,List.map_map,← List.sum_toFinset _ (nodup_toList _),toList_toFinset,mul_sum]
  simp only [sum_mul]
  rw [sum_comm (s := arrangements P)]
  apply sum_congr rfl
  intro w hw
  obtain ⟨n,e,_⟩ := mem_extensions.mp hw
  subst H
  exact incidence_word ok n hy d l s

variable [DecidableLT α]

noncomputable def contribution (H : Finset α) (v : List α) (c : Component α) :=
  ((alternatives H c).map (incidence v (members c))).sum

theorem expand_incidence (H : Finset α) (v : List α) (cs : List (Component α))
    {ys : List α} {t : Form α} (l : ys.length = t.factors.length) :
    ((generate H cs t).map (incidence v (ys ++ cs.flatMap members))).sum =
      incidence v ys t * (cs.map (contribution H v)).prod := by
  induction cs generalizing t ys with
  | nil => simp [generate]
  | cons c cs ih =>
    rw [generate,sum_flat,List.flatMap_cons,← List.append_assoc,List.map_cons,List.prod_cons]
    have eq (u) (hu : u ∈ alternatives H c) :
        ((generate H cs (product t u)).map
          (incidence v ((ys ++ members c) ++ cs.flatMap members))).sum =
          incidence v ys t * incidence v (members c) u * (cs.map (contribution H v)).prod := by
      have sz : (members c).length = labels c := by cases c <;> rfl
      rw [ih (by simp only [List.length_append,l,sz,product,(alternative_spec hu).2]),
        incidence_mul _ _ l]
    rw [List.map_congr_left eq,contribution,← mul_assoc]
    clear eq
    generalize alternatives H c = us
    induction us with
    | nil => simp
    | cons u us hu =>
      rw [List.map_cons,List.sum_cons,hu,List.map_cons,List.sum_cons]
      ring

end PolyspacePoset.Volume
