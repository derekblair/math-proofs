import MathProofs.HasseJump.RankTable
import MathProofs.HasseJump.Bound
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Dedup

/-! # Tabulating the signed measure on a finite score window -/
namespace HasseJump.Sheets
open Finset SignedBags SignedDecisions
open scoped Classical
noncomputable section

abbrev Row := State × ℤ
abbrev Data := List (Row × ℤ)

def keys (n : ℕ) (H : Finset ℤ) := (allStates n).toFinset ×ˢ H

/-- A fixed enumeration avoids making an arbitrary choice of a list for
the finite set. The scores are in increasing order within each state. -/
def keyList (n : ℕ) (H : Finset ℤ) : List Row :=
  ((allStates n).product (H.sort (· ≤ ·))).dedup

theorem keyList_set (n : ℕ) (H : Finset ℤ) :
    (keyList n H).toFinset = keys n H := by
  apply Finset.ext
  rintro ⟨s,z⟩
  have sorted : z ∈ H.sort (· ≤ ·) ↔ z ∈ H := by rw [Finset.mem_sort]
  unfold keyList keys
  rw [List.mem_toFinset,List.mem_dedup]
  constructor
  · intro h
    obtain ⟨hs,hz⟩ := List.mem_product.mp h
    exact Finset.mem_product.mpr ⟨List.mem_toFinset.mpr hs,sorted.mp hz⟩
  · intro h
    obtain ⟨hs,hz⟩ := Finset.mem_product.mp h
    exact List.mem_product.mpr ⟨List.mem_toFinset.mp hs,sorted.mpr hz⟩

theorem keyList_nodup (n : ℕ) (H : Finset ℤ) : (keyList n H).Nodup :=
  List.nodup_dedup _

theorem keyList_length (n : ℕ) (H : Finset ℤ) :
    (keyList n H).length = (keys n H).card := by
  rw [← List.toFinset_card_of_nodup (keyList_nodup n H),keyList_set]

def point (r : Row) : Test := fun s z => if (s,z) = r then 1 else 0

def store (n : ℕ) (H : Finset ℤ) (T : SumTable) : Data :=
  (keyList n H).map fun r => (r,T (point r))

def read (t : Data) : SumTable :=
  fun k => (t.map fun r => r.2 * k r.1.1 r.1.2).sum

theorem store_length (n : ℕ) (H : Finset ℤ) (T : SumTable) :
    (store n H T).length ≤ n^n * 4^n * H.card := by
  rw [store,List.length_map,keyList_length,keys,card_product]
  exact Nat.mul_le_mul_right _ ((List.toFinset_card_le _).trans (length_allStates_le n))

theorem read_store (n : ℕ) (H : Finset ℤ) (T : SumTable) (k : Test) :
    read (store n H T) k =
      ∑ r ∈ keys n H, T (point r) * k r.1 r.2 := by
  simp only [read,store,List.map_map,Function.comp_def]
  rw [← List.sum_toFinset _ (keyList_nodup n H),keyList_set]

variable {V : Type} [Fintype V] (w : Weight V) (H : Finset ℤ)

def Spans : Prop := ∀ T : Arcs V, OutOk T → score w T ∈ H

def sizes (n : ℕ) := (range (n+1)).image (fun x : ℕ => (x : ℤ))

theorem sizes_bound (n : ℕ) : (sizes n).card ≤ n+1 :=
  card_image_le.trans (le_of_eq (card_range _))

theorem unit_score (T : Arcs V) :
    score (fun _ => 1) T = (cardRel T : ℤ) := by simp [score,cardRel]

theorem sizes_span : Spans (fun _ : V × V => 1) (sizes (Fintype.card V)) := by
  classical
  intro T o
  rw [unit_score]
  refine mem_image.mpr ⟨cardRel T,mem_range.mpr (Nat.lt_succ_of_le ?_),rfl⟩
  rw [cardRel_eq_card_tailsOf T o]
  exact card_le_univ _

/-- With binary weights this window can be exponentially wide. -/
def window : Finset ℤ :=
  let M := ∑ e : V × V, |w e|
  (range (2*M.toNat+1)).image fun a : ℕ => (a : ℤ) - M

theorem window_span : Spans w (window w) := by
  intro T _
  let M := ∑ e : V × V, |w e|
  have h : |score w T| ≤ M := by
    unfold score
    exact (abs_sum_le_sum_abs _ _).trans
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => abs_nonneg _))
  obtain ⟨lo,hi⟩ := abs_le.mp h
  change score w T ∈ (range (2*M.toNat+1)).image fun a : ℕ => (a : ℤ) - M
  refine mem_image.mpr ⟨(score w T + M).toNat,mem_range.mpr ?_,?_⟩
  · omega
  · change ((score w T + M).toNat : ℤ) - M = score w T
    omega

variable [DecidableEq V] (p : Rule V) {b : List V}

theorem cell_expansion (span : Spans w H) (nd : b.Nodup)
    (E : Arcs V) (f : V → ℕ) (k : Test) :
    (∑ r ∈ keys b.length H, cell p w E b f (point r) * k r.1 r.2) =
      cell p w E b f k := by
  by_cases h : Legal p E f
  · let r := (stateOf (tied E f) b f,score w (tied E f))
    have m : r ∈ keys b.length H := mem_product.mpr
      ⟨List.mem_toFinset.mpr (stateOf_mem_allStates _ _ _ nd),span _ h.2.1⟩
    rw [sum_eq_single_of_mem r m]
    · simp [cell,h,point,r]
    · intro a _ ne
      have e : (stateOf (tied E f) b f,score w (tied E f)) ≠ a := Ne.symm ne
      simp [cell,h,point,e]
  · simp [cell,h]

theorem read_model (span : Spans w H) (nd : b.Nodup) (A : Finset V) (E : Arcs V) :
    read (store b.length H (model p w A b E)) = model p w A b E := by
  funext k
  rw [read_store]
  unfold model integral
  simp_rw [sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  rw [← cell_expansion w H p span nd E (rank a) k,mul_sum]
  exact sum_congr rfl fun _ _ => mul_assoc _ _ _

end
end HasseJump.Sheets
