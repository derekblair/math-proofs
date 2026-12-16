import MathProofs.PolyspacePoset.SecondLinks

/-! Refined antichain mass for the two actual greedy matchings. -/
namespace PolyspacePoset.Volume
open Finset
variable {α : Type}

theorem unit_product (us : List (Component α)) :
    (us.map unitPrice).prod = (5/4 : ℚ)^mass us * (24/25)^pairs us := by
  induction us with
  | nil => simp [mass,pairs]
  | cons c cs ih =>
    unfold mass at *
    cases c <;> simp only [List.map_cons,List.prod_cons,ih,List.sum_cons,pairs,labels,
      pow_succ,pow_add,unitPrice,isPair] <;> norm_num <;> ring

theorem toll_product (cs : List (Group α)) :
    (cs.map toll).prod = ((cs.flatMap members).map unitPrice).prod *
      (35/36)^doubleLinks cs * correction^mixedLinks cs := by
  induction cs with
  | nil => simp [doubleLinks,mixedLinks]
  | cons c cs ih =>
    cases c with
    | single a =>
      simp only [List.map_cons,List.prod_cons,ih,toll,exceptional,priceGroup,
        List.flatMap_cons,members,List.cons_append,List.nil_append,doubleLinks,mixedLinks]
      norm_num
      ring
    | pair a b =>
      simp only [List.map_cons,List.prod_cons,ih,toll,exceptional,priceGroup,
        List.flatMap_cons,members,List.cons_append,List.nil_append,doubleLinks,mixedLinks]
      rcases Bool.eq_false_or_eq_true (isPair a && isPair b) with e | e <;> norm_num [e,pow_succ,correction,extra] <;> ring

theorem pairs_perm {us vs : List (Component α)} (h : us.Perm vs) : pairs us = pairs vs := by
  have a := (lengths us).1
  have b := (lengths vs).1
  rw [h.length_eq,(h.flatMap_right members).length_eq] at a
  omega

variable [DecidableEq α] [PartialOrder α] [DecidableLT α]

def groups (xs : List α) := partition (cross comparable) (units xs)
def bundles (xs : List α) := partition (cross (cross comparable)) (groups xs)

theorem group_valid (xs : List α) (g : Group α) (hg : g ∈ groups xs) : SoundGroup g := by
  have h := partition_spec (cross comparable) (units xs)
  refine ⟨h.edges g hg,?_⟩
  intro c hc
  have e := h.cover.mem_iff.mp (List.mem_flatMap.mpr ⟨g,hg,hc⟩)
  cases c with
  | single => trivial
  | pair => exact unit_order xs e

theorem group_cover (xs : List α) :
    ((groups xs).flatMap vertices).Perm xs := by
  unfold vertices
  rw [← List.flatMap_assoc]
  exact ((partition_spec (cross comparable) (units xs)).cover.flatMap_right members).trans
    (units_cover xs)

theorem ant_price {xs : List α} (hn : xs.Nodup) :
    2^xs.length * zeta xs.toFinset ≤
      priceA xs.length (pairs (units xs)) (doubleLinks (groups xs)) (mixedLinks (groups xs))
        (pairs (bundles xs)) := by
  have h := partition_spec (cross (cross comparable)) (groups xs)
  have perm := (h.cover.flatMap_right vertices).trans (group_cover xs)
  have k := second_charge (bundles xs) (fun g hg => group_valid xs g (h.cover.mem_iff.mp hg))
    h.edges (perm.nodup_iff.mpr hn)
  have e : (groups xs).flatMap members |>.Perm (units xs) :=
    (partition_spec (cross comparable) (units xs)).cover
  have cp : ((bundles xs).flatMap members).Perm (groups xs) := h.cover
  change (((bundles xs).flatMap members).flatMap vertices).Perm xs at perm
  have eq : (((bundles xs).flatMap members).flatMap vertices).toFinset = xs.toFinset := by
    ext a
    simp only [List.mem_toFinset,perm.mem_iff]
  rw [eq,(cp.map toll).prod_eq,toll_product,(e.map unitPrice).prod_eq,
    unit_product,mass_eq,(units_cover xs).length_eq] at k
  apply (mul_le_mul_of_nonneg_left k (by positivity : (0:ℚ) ≤ 2^xs.length)).trans
  unfold priceA
  rw [show (5/2:ℚ) = 2 * (5/4) by norm_num,mul_pow]
  exact le_of_eq (by ring)

theorem priced_outer {xs : List α} (hn : xs.Nodup) {d : ℕ} (hd : 2*d ≤ xs.length+1)
    {p : ℚ} (hp : 2^xs.length * zeta xs.toFinset ≤ p) :
    outerWork xs xs.toFinset d ≤ (2*overhead xs.length) * p := by
  have le : (4:ℚ)^d ≤ 2 * 2^xs.length := by
    rw [show (4:ℚ) = 2^2 by norm_num, ← pow_mul, ← pow_succ']
    exact pow_le_pow_right₀ (by norm_num) hd
  have oh := mul_le_mul (overhead_mono (show d ≤ xs.length by omega)) le
    (by positivity) (by unfold overhead; positivity)
  apply (outer_by_antichains hn (Subset.refl _) d).trans
  apply (mul_le_mul_of_nonneg_right oh (zeta_nn xs.toFinset)).trans
  rw [← mul_assoc,mul_comm (overhead _),mul_assoc (2*overhead _)]
  exact mul_le_mul_of_nonneg_left hp (by unfold overhead; positivity)

end PolyspacePoset.Volume
