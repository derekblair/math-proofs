import MathProofs.PolyspacePoset.Cut
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A matching is used only in the cost proof. For either child, sum the
discount for each surviving edge over all ideals, using a product on all
subsets that vanishes on the forbidden edge orientation. -/

namespace PolyspacePoset

open Finset

variable {α : Type*} [DecidableEq α] [PartialOrder α]
variable {Q S T : Finset α} {M : List (α × α)}

def Matching (Q : Finset α) : List (α × α) → Prop
  | [] => True
  | (x,y) :: m => x ∈ Q ∧ y ∈ Q ∧ x < y ∧ Matching ((Q.erase x).erase y) m

def keep (S : Finset α) (M : List (α × α)) :=
  M.filter fun p => p.1 ∈ S ∧ p.2 ∈ S

theorem Matching.size (h : Matching Q M) : 2 * M.length ≤ Q.card := by
  induction M generalizing Q with
  | nil => simp
  | cons p m ih =>
    obtain ⟨x,y⟩ := p
    obtain ⟨hx,hy,hxy,hm⟩ := h
    have hy' := mem_erase.mpr ⟨(ne_of_lt hxy).symm,hy⟩
    have e := ih hm
    rw [card_erase_of_mem hy',card_erase_of_mem hx] at e
    have pos := card_pos.mpr (show (Q.erase x).Nonempty from ⟨y,hy'⟩)
    rw [card_erase_of_mem hx] at pos
    simp only [List.length_cons]
    omega

theorem Matching.keep_eq (h : Matching Q M) (he : ∀ x ∈ Q, x ∈ S ↔ x ∈ T) :
    keep S M = keep T M := by
  induction M generalizing Q with
  | nil => rfl
  | cons p m ih =>
    obtain ⟨x,y⟩ := p
    obtain ⟨hx,hy,_,hm⟩ := h
    have e := ih hm (fun z hz => he z (mem_erase.mp (mem_erase.mp hz).2).2)
    simp only [keep] at e
    simp only [keep,List.filter_cons,he x hx,he y hy,e]

theorem Matching.restrict (h : Matching Q M) (S : Finset α) : Matching S (keep S M) := by
  induction M generalizing Q S with
  | nil => exact trivial
  | cons p m ih =>
    obtain ⟨x,y⟩ := p
    obtain ⟨_,_,lt,hm⟩ := h
    by_cases both : x ∈ S ∧ y ∈ S
    · have eq : keep S m = keep ((S.erase x).erase y) m := by
        apply hm.keep_eq
        intro z hz
        simp only [mem_erase] at hz ⊢
        exact ⟨fun e => ⟨hz.1,hz.2.1,e⟩,fun e => e.2.2⟩
      have e : keep S ((x,y)::m) = (x,y)::keep S m := by
        simp [keep,both.1,both.2]
      rw [e,eq]
      exact ⟨both.1,both.2,lt,ih hm _⟩
    · have e : keep S ((x,y)::m) = keep S m := by
        simp only [keep,List.filter_cons,decide_eq_true_eq,ite_eq_right both]
      rw [e]
      exact ih hm S

def discount (M : List (α × α)) : ℚ := (2/3 : ℚ)^M.length

/-- The false side keeps both selected endpoints. The true side keeps both omitted ones. -/
def side (right : Bool) (Q L : Finset α) := if right then Q \ L else L

def edge (right : Bool) (x y : α) (L : Finset α) : ℚ :=
  if y ∈ L ∧ x ∉ L then 0 else
    if (if right then x ∉ L ∧ y ∉ L else x ∈ L ∧ y ∈ L) then 2/3 else 1

def weight (right : Bool) (L : Finset α) : List (α × α) → ℚ
  | [] => 1
  | (x,y) :: m => edge right x y L * weight right L m

omit [PartialOrder α] in
theorem weight_nonneg (b : Bool) (L : Finset α) (m : List (α × α)) :
    0 ≤ weight b L m := by
  induction m with
  | nil => simp [weight]
  | cons p m ih =>
    obtain ⟨x,y⟩ := p
    rw [weight]
    refine mul_nonneg ?_ ih
    unfold edge
    split_ifs <;> norm_num

theorem Matching.weight_eq (h : Matching Q M) (b : Bool)
    (he : ∀ x ∈ Q, x ∈ S ↔ x ∈ T) : weight b S M = weight b T M := by
  induction M generalizing Q with
  | nil => rfl
  | cons p m ih =>
    obtain ⟨x,y⟩ := p
    obtain ⟨hx,hy,_,hm⟩ := h
    have e := ih hm (fun z hz => he z (mem_erase.mp (mem_erase.mp hz).2).2)
    simp only [weight,e,edge,he x hx,he y hy]

theorem Matching.ideal_weight (h : Matching Q M) (b : Bool) {L : Finset α} {d : ℕ}
    (hl : Ideal S L d) (sub : Q ⊆ S) :
    weight b L M = discount (keep (side b S L) M) := by
  induction M generalizing Q with
  | nil => simp [weight,discount,keep]
  | cons p m ih =>
    obtain ⟨x,y⟩ := p
    obtain ⟨hx,hy,lt,hm⟩ := h
    have e := ih hm (fun _ hz => sub (mem_erase.mp (mem_erase.mp hz).2).2)
    have ok : ¬ (y ∈ L ∧ x ∉ L) := fun u => u.2 (hl.down y u.1 x (sub hx) lt)
    rw [weight,e]
    cases b <;> by_cases a : x ∈ L <;> by_cases c : y ∈ L <;>
      simp [edge,side,keep,discount,sub hx,sub hy,a,c,pow_succ,mul_comm] <;>
      grind

/-- The same edge polynomial supports the inner discounts (z = 1) and
the tilted outer sum (z = 4/3). The parameter w is the ratio to two
independent vertices. -/
theorem Matching.tilt (h : Matching Q M) (b : Bool) (z w : ℚ)
    (ratio : (1+z)^2 * w = if b then 2/3 + z + z^2 else 1 + z + 2/3*z^2) :
    (∑ L ∈ Q.powerset, z^L.card * weight b L M) = (1+z)^Q.card * w^M.length := by
  induction M generalizing Q with
  | nil =>
    simp only [weight,List.length_nil,pow_zero,mul_one]
    clear h
    induction Q using Finset.induction_on with
    | empty => simp
    | @insert x Q hx ih =>
      rw [sum_powerset_insert hx, card_insert_of_notMem hx,pow_succ',add_mul,one_mul,← ih,
        mul_sum]
      congr 1
      exact sum_congr rfl fun L hl => by
        rw [card_insert_of_notMem (notMem_mono (mem_powerset.mp hl) hx),pow_succ']
  | cons p m ih =>
    obtain ⟨x,y⟩ := p
    obtain ⟨hx,hy,lt,hm⟩ := h
    let U := (Q.erase x).erase y
    have xy := ne_of_lt lt
    have nx : x ∉ U := by simp [U]
    have ny : y ∉ U := by simp [U]
    have no : x ∉ insert y U := by simp [nx,xy]
    have e : insert x (insert y U) = Q := by
      rw [show insert y U = Q.erase x from insert_erase (mem_erase.mpr ⟨xy.symm,hy⟩),
        insert_erase hx]
    have localSum (L : Finset α) (hl : L ∈ U.powerset) :
        (z^L.card * weight b L ((x,y)::m) +
         z^(insert y L).card * weight b (insert y L) ((x,y)::m)) +
        (z^(insert x L).card * weight b (insert x L) ((x,y)::m) +
         z^(insert x (insert y L)).card * weight b (insert x (insert y L)) ((x,y)::m)) =
          ((1+z)^2 * w) * (z^L.card * weight b L m) := by
      have lx := notMem_mono (mem_powerset.mp hl) nx
      have ly := notMem_mono (mem_powerset.mp hl) ny
      have ax : weight b (insert x L) m = weight b L m :=
        hm.weight_eq b fun z hz => by simp [(mem_erase.mp (mem_erase.mp hz).2).1]
      have ay : weight b (insert y L) m = weight b L m :=
        hm.weight_eq b fun z hz => by simp [(mem_erase.mp hz).1]
      have axy : weight b (insert x (insert y L)) m = weight b L m :=
        hm.weight_eq b fun z hz => by
          simp [(mem_erase.mp hz).1,(mem_erase.mp (mem_erase.mp hz).2).1]
      have lxy : x ∉ insert y L := by simp [lx,xy]
      rw [ratio,card_insert_of_notMem lxy,card_insert_of_notMem lx,card_insert_of_notMem ly]
      cases b <;> simp [weight,edge,ax,ay,axy,lx,ly,xy,xy.symm,pow_succ] <;> ring
    rw [← e,card_insert_of_notMem no,card_insert_of_notMem ny,
      sum_powerset_insert no, sum_powerset_insert ny, sum_powerset_insert ny,
      ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib,
      sum_congr rfl localSum, ← mul_sum, ih hm]
    simp only [List.length_cons,pow_succ]
    ring

theorem Matching.partition (h : Matching Q M) (b : Bool) :
    (∑ L ∈ Q.powerset, weight b L M) = 2^Q.card * discount M := by
  have e := h.tilt b 1 (2/3) (by cases b <;> norm_num)
  norm_num [discount] at e ⊢
  exact e

variable [DecidableLT α]

theorem Matching.ideal_sum (h : Matching Q M) (b : Bool) (d : ℕ) :
    (∑ L ∈ ideals Q d, discount (keep (side b Q L) M)) ≤ 2^Q.card * discount M := by
  rw [← h.partition b]
  calc
    _ = ∑ L ∈ ideals Q d, weight b L M :=
      sum_congr rfl fun _ hl => (h.ideal_weight b (mem_ideals.mp hl) (Subset.refl _)).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg
      (fun _ hl => mem_powerset.mpr (mem_ideals.mp hl).sub) fun _ _ _ => weight_nonneg ..

end PolyspacePoset
