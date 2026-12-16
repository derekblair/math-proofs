import MathProofs.PolyspacePoset.Nested
import MathProofs.PolyspacePoset.StreamCost

/-! Exact separation of promoted units from the residual units.
We price the two choices B and C by comparing the expansion count
times the unrestricted midpoint potential with the all-residual price. -/

namespace PolyspacePoset.Volume

variable {α : Type}

def hit : List (Component α) → List α
  | [] => []
  | .single _ :: cs => hit cs
  | .pair x y :: cs => x :: y :: hit cs

def others : List (Component α) → List α
  | [] => []
  | .single _ :: cs => others cs
  | .pair _ y :: cs => y :: others cs

theorem hit_perm (cs : List (Component α)) :
    (hit cs ++ remain cs).Perm (cs.flatMap members) := by
  induction cs with
  | nil => exact .nil
  | cons c cs ih =>
    cases c with
    | single x => exact List.perm_middle.trans (.cons x ih)
    | pair x y => exact .cons x (.cons y ih)

theorem first_perm (cs : List (Component α)) :
    (others cs ++ cs.map first).Perm (cs.flatMap members) := by
  induction cs with
  | nil => exact .nil
  | cons c cs ih =>
    cases c with
    | single x => exact List.perm_middle.trans (.cons x ih)
    | pair x y =>
      exact (.cons y (List.perm_middle.trans (.cons x ih)) : List.Perm _ _).trans (.swap ..)

def volumeBase (cs : List (Component α)) := ((cs.map ways).prod : ℚ)
def mass (cs : List (Component α)) := (cs.map labels).sum

theorem mass_eq (cs : List (Component α)) : mass cs = (cs.flatMap members).length := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    unfold mass at *
    cases c <;> simp only [List.map_cons,List.sum_cons,labels,List.flatMap_cons,members,
      List.length_append,List.length_cons,List.length_nil,ih]

theorem base_eq (cs : List (Component α)) : volumeBase cs = 2^mass cs * (3/2)^pairs cs := by
  induction cs with
  | nil => simp [volumeBase,mass,pairs]
  | cons c cs ih =>
    unfold volumeBase mass at *
    cases c <;> simp only [List.map_cons,List.prod_cons,Nat.cast_mul,List.sum_cons,ways,labels,pairs,pow_add,
      ih] <;> norm_num <;> ring

theorem base_perm {us vs : List (Component α)} (h : us.Perm vs) :
    volumeBase us = volumeBase vs := by
  unfold volumeBase
  rw [(h.map ways).prod_eq]

theorem base_append (us vs : List (Component α)) :
    volumeBase (us++vs) = volumeBase us * volumeBase vs := by simp [volumeBase]

theorem base_nonneg (us : List (Component α)) : 0 ≤ volumeBase us := by
  rw [base_eq]; positivity

theorem promotion (us : List (Component α)) :
    (4:ℚ)^mass us ≤ volumeBase us * (8/3)^us.length := by
  induction us with
  | nil => simp [mass,volumeBase]
  | cons u us ih =>
    have h : (4:ℚ)^labels u ≤ ways u * (8/3:ℚ) := by cases u <;> norm_num [labels,ways]
    calc
      _ = (4:ℚ)^labels u * 4^mass us := by simp [mass,pow_add]
      _ ≤ ways u * (8/3:ℚ) * (volumeBase us * (8/3)^us.length) :=
        mul_le_mul h ih (by positivity) (by positivity)
      _ = _ := by simp only [volumeBase,List.map_cons,List.prod_cons,Nat.cast_mul,List.length_cons,pow_succ]; ring

def isPair : Component α → Bool
  | .single _ => false
  | .pair _ _ => true

def doubleLinks : List (Component (Component α)) → ℕ
  | [] => 0
  | .single _ :: cs => doubleLinks cs
  | .pair u v :: cs => doubleLinks cs + if isPair u && isPair v then 1 else 0

def mixedLinks : List (Component (Component α)) → ℕ
  | [] => 0
  | .single _ :: cs => mixedLinks cs
  | .pair u v :: cs => mixedLinks cs + if isPair u && isPair v then 0 else 1

theorem links_count (cs : List (Component (Component α))) :
    doubleLinks cs + mixedLinks cs = pairs cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    cases c <;> simp only [doubleLinks,mixedLinks,pairs]
    · exact ih
    · split <;> omega

theorem first_promotion (cs : List (Component (Component α))) :
    (4:ℚ)^mass (hit cs) ≤ volumeBase (hit cs) *
      ((64/9)^doubleLinks cs * (16/3)^mixedLinks cs) := by
  induction cs with
  | nil => simp [hit,mass,volumeBase,doubleLinks,mixedLinks]
  | cons c cs ih =>
    cases c with
    | single u => exact ih
    | pair u v =>
      let x := if isPair u && isPair v then 1 else 0
      let y := if isPair u && isPair v then 0 else 1
      have h : (4:ℚ)^(labels u + labels v) ≤ (ways u : ℚ)*ways v *
          ((64/9)^x * (16/3)^y) := by
        cases u <;> cases v <;> norm_num [x,y,isPair,ways,labels]
      calc
        _ = (4:ℚ)^(labels u + labels v) * 4^mass (hit cs) := by
          simp [mass,hit,pow_add,mul_assoc]
        _ ≤ (ways u : ℚ)*ways v * ((64/9)^x * (16/3)^y) *
            (volumeBase (hit cs) * ((64/9)^doubleLinks cs * (16/3)^mixedLinks cs)) :=
          mul_le_mul h ih (by positivity) (by positivity)
        _ = _ := by
          simp only [hit,volumeBase,List.map_cons,List.prod_cons,Nat.cast_mul,doubleLinks,mixedLinks,pow_add,x,y]
          ring

variable [DecidableEq α]

def promotedC (gs : List (Component (Component (Component α)))) :=
  (hit gs).flatMap members ++ others (remain gs)

theorem choicesC (r : α → α → Bool) (us : List (Component α)) :
    let cs := partition (cross r) us
    let gs := partition (cross (cross r)) cs
    (promotedC gs ++ keepC r us).Perm us ∧
    (promotedC gs).length = doubleLinks cs + mixedLinks cs + 2*pairs gs := by
  intro cs gs
  have e : (promotedC gs ++ keepC r us).Perm us := by
    rw [promotedC,List.append_assoc]
    apply List.Perm.trans (List.Perm.append_left _ (first_perm (remain gs)))
    rw [← List.flatMap_append]
    exact (List.Perm.flatMap_right members
      ((hit_perm gs).trans (partition_spec (cross (cross r)) cs).cover)).trans
      (partition_spec (cross r) us).cover
  refine ⟨e,?_⟩
  have h := e.length_eq
  rw [List.length_append] at h
  have d : (keepC r us).length + (pairs cs + 2*pairs gs) = us.length := (moved r us).2
  rw [links_count]
  omega

theorem prices_BC (r : α → α → Bool) (us : List (Component α)) :
    let cs := partition (cross r) us
    let gs := partition (cross (cross r)) cs
    let x := doubleLinks cs
    let y := mixedLinks cs
    4^mass (hit cs) * volumeBase (keepB r us) ≤ priceB (mass us) (pairs us) x y ∧
    4^mass (promotedC gs) * volumeBase (keepC r us) ≤
      priceC (mass us) (pairs us) x y (pairs gs) := by
  intro cs gs x y
  obtain ⟨hc,len⟩ := choicesC r us
  have hb : (hit cs ++ keepB r us).Perm us :=
    (hit_perm cs).trans (partition_spec (cross r) us).cover
  constructor
  · apply (mul_le_mul_of_nonneg_right (first_promotion cs) (base_nonneg _)).trans
    rw [priceB,← base_eq,← base_perm hb,base_append]
    exact le_of_eq (by unfold x y; ring)
  · apply (mul_le_mul_of_nonneg_right (promotion (promotedC gs)) (base_nonneg _)).trans
    rw [priceC,← base_eq,← base_perm hc,base_append]
    change (promotedC gs).length = x + y + 2*pairs gs at len
    rw [len]
    exact le_of_eq (by ring)

end PolyspacePoset.Volume
