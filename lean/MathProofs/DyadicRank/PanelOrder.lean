import MathProofs.DyadicRank.PanelDet
import MathProofs.DyadicRank.PanelVote

/-! Stable flag scans and sign by successive value swaps. -/
namespace DyadicRank.PanelDet
open Equiv Equiv.Perm PanelVote SevenProduct
variable {n m : ℕ}

def collect (s : Finset (Fin n)) : List (Fin n) → List (Fin n) × ℕ
  | [] => ([],0)
  | i::l =>
    let z := collect s l
    (if i ∈ s then i::z.1 else z.1,1+z.2)

theorem collect_spec (s : Finset (Fin n)) :
    collect s (List.finRange n) = (s.sort,n) := by
  have aux (l : List (Fin n)) :
      collect s l = (l.filter (· ∈ s),l.length) := by
    induction l with
    | nil => rfl
    | cons i l ih => by_cases h : i ∈ s <;> simp [collect,ih,h,Nat.add_comm]
  rw [aux,List.length_finRange]
  let l := (List.finRange n).filter (· ∈ s)
  have hl : l.toFinset = s := by ext; simp [l]
  have hs := (List.toFinset_sort (· ≤ ·) ((List.nodup_finRange n).filter
    (fun i => decide (i ∈ s)))).mpr
      (List.Pairwise.filter _ ((List.pairwise_lt_finRange n).imp (fun h => le_of_lt h)))
  rw [show l.toFinset = s from hl] at hs
  exact Prod.ext hs.symm rfl

theorem halves_spec (s : Finset (Fin (2^(m+1)))) (h : s.card = 2^m) :
    let f := shuffle s h
    let l := List.finRange (2^(m+1))
    collect s l = ((List.finRange (2^m)).map (fun i => f (halves m (.inl i))),2^(m+1)) ∧
    collect sᶜ l = ((List.finRange (2^m)).map (fun i => f (halves m (.inr i))),2^(m+1)) := by
  have hc : sᶜ.card = 2^m := by rw [Finset.card_compl,Fintype.card_fin,h,pow_succ]; omega
  have hr (i : Fin (2^m)) : shuffle s h (halves m (.inr i)) = sᶜ.orderEmbOfFin hc i := by
    simp only [shuffle,Equiv.trans_apply,Equiv.symm_apply_apply]
    rfl
  dsimp only
  rw [collect_spec,collect_spec]
  constructor
  · simp only [show ∀ i, halves m (.inl i) = left m i from fun _ => rfl,first,Finset.coe_orderIsoOfFin_apply,Finset.listMap_orderEmbOfFin_finRange]
  · simp only [hr,Finset.listMap_orderEmbOfFin_finRange]

/-- Count index equalities and parity updates. Sweep the whole image table
with two equality tests per entry, even for a trivial swap. -/
def parity : List (Fin n) → Perm (Fin n) → ℤˣ × ℕ
  | [],_ => (1,0)
  | i::l,f =>
    let z := parity l (swap i (f i) * f)
    (if i = f i then z.1 else -z.1,2*n+2+z.2)

theorem parity_spec (l : List (Fin n)) (f : Perm (Fin n))
    (hf : ∀ x, f x ≠ x → x ∈ l) :
    parity l f = (sign f,l.length*(2*n+2)) := by
  induction l generalizing f with
  | nil =>
    have e : f = 1 := Equiv.ext fun x => by
      exact Classical.byContradiction fun h => List.not_mem_nil (hf x h)
    simp [parity,e]
  | cons i l ih =>
    have h (x) (hx : (swap i (f i) * f) x ≠ x) : x ∈ l := by
      obtain ⟨a,b⟩ := ne_and_ne_of_swap_mul_apply_ne_self hx
      exact List.mem_of_ne_of_mem b (hf x a)
    rw [parity,ih _ h,Perm.sign_mul,List.length_cons,Nat.succ_mul l.length,Nat.add_comm (2*n+2)]
    dsimp only
    by_cases he : i = f i
    · rw [ite_eq_left he,← he,swap_self,← Perm.one_def,Perm.sign_one,one_mul]
    · rw [ite_eq_right he,sign_swap he,neg_one_mul,neg_neg]

theorem shuffle_sign (s : Finset (Fin (2^(m+1)))) (h : s.card = 2^m) :
    parity (List.finRange _) (shuffle s h) =
      (sign (shuffle s h),2^(m+1)*(2*2^(m+1)+2)) := by
  rw [parity_spec _ _ (by simp),List.length_finRange]

/-- Two flag reads per row and the permutation sweep at every internal
node, allowing both children even when a rank test would stop early. -/
def indexCost : ℕ → ℕ
  | 0 => 0
  | m+1 => 2*indexCost m + 2*2^(m+1) + 2^(m+1)*(2*2^(m+1)+2)

theorem indexCost_le (m : ℕ) : indexCost m ≤ 8*(2^m)^2 := by
  induction m with
  | zero => simp [indexCost]
  | succ m ih =>
    rw [indexCost,pow_succ]
    have h : 1 ≤ (2:ℕ)^m := Nat.succ_le_of_lt (by positivity)
    nlinarith [Nat.mul_le_mul_left (2^m) h]

theorem combined_le (b m : ℕ) :
    allCost b m + 2*indexCost m ≤
      (76*b+1332000)*48^(m/2)*SevenWords.price b + 16*(2^m)^2 := by
  have := allCost_le b m
  have := indexCost_le m
  omega

end DyadicRank.PanelDet
