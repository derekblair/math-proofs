import MathProofs.Erdos151.RamseyShortlist97
import MathProofs.Erdos151.RamseyWeighted97

/-! Price missed sevens on the maximal rows. A row whose price,
together with seven minimum charges, exceeds the total cannot
participate in an eight-row packing. No length or smaller tests
are needed for this restriction. -/
namespace Erdos151.ActiveCuts.RowMasks.CutSearch.Positive97
open Weight97

variable {g xs keep : List ℕ} {ps : Prices} {b d t : ℕ} {pool : List Pick}

private theorem same_bit {a x y : ℕ} {ts : List (ℕ × ℕ)} (m : (a,7) ∈ ts)
    (hx : a &&& x = 0) (hy : a &&& y = 0) :
    ∃ i, (signatureAt 7 x ts).testBit i = true ∧ (signatureAt 7 y ts).testBit i = true := by
  induction ts with
  | nil => exact (List.not_mem_nil m).elim
  | cons z ts ih =>
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨0,by simp [signatureAt,hx],
        by simp [signatureAt,hy]⟩
    obtain ⟨i,p,q⟩ := ih m
    exact ⟨i+1,by simp [signatureAt,Nat.testBit_or,Nat.testBit_shiftLeft,p],
      by simp [signatureAt,Nat.testBit_or,Nat.testBit_shiftLeft,q]⟩

theorem within_members (m : xs ∈ within d t pool) :
    xs.length = d ∧ ∀ x ∈ xs, ∃ z ∈ pool, z.bits = x := by
  induction d generalizing t pool xs with
  | zero =>
    obtain rfl := List.mem_singleton.mp m
    simp
  | succ d ih =>
    rw [within,List.mem_flatMap] at m
    obtain ⟨z,i,u⟩ := m
    split at u
    · obtain ⟨ys,j,rfl⟩ := List.mem_map.mp u
      obtain ⟨n,all⟩ := ih j
      refine ⟨by simp [n],?_⟩
      intro x k
      rcases List.mem_cons.mp k with rfl|l
      · exact ⟨z,i,rfl⟩
      obtain ⟨y,h,e⟩ := all x l
      exact ⟨y,(List.mem_filter.mp h).1,e⟩
    exact (List.not_mem_nil u).elim

private theorem once {a : ℕ} (test : (a,7) ∈ largest g 7)
    (m : xs ∈ within d t pool)
    (sig : ∀ z ∈ pool, z.hits = signatureAt 7 z.bits (largest g 7)) :
    (xs.filter fun x => a &&& x == 0).length ≤ 1 := by
  induction d generalizing t pool xs with
  | zero =>
    obtain rfl := List.mem_singleton.mp m
    simp
  | succ d ih =>
    rw [within,List.mem_flatMap] at m
    obtain ⟨z,i,u⟩ := m
    split at u
    · obtain ⟨ys,j,rfl⟩ := List.mem_map.mp u
      rw [List.filter_cons]
      split
      next hx =>
        suffices (ys.filter fun x => a &&& x == 0) = [] by simp [this]
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro x mem
        obtain ⟨k,hy⟩ := List.mem_filter.mp mem
        obtain ⟨y,l,rfl⟩ := (within_members j).2 x k
        obtain ⟨p,f⟩ := List.mem_filter.mp l
        have no := eq_of_beq (Bool.and_eq_true_iff.mp f).1
        obtain ⟨r,v,w⟩ := same_bit test (eq_of_beq hx) (eq_of_beq hy)
        rw [sig z i,sig y p] at no
        have := congrArg (fun n : ℕ => n.testBit r) no
        simp [Nat.testBit_and,v,w] at this
      exact ih j (fun y k => sig y (List.mem_filter.mp k).1)
    exact (List.not_mem_nil u).elim

def valid7 (g : List ℕ) (ps : Prices) : Bool :=
  ps.all fun z => decide (z.2.1 = 7 ∧ (z.1,7) ∈ largest g 7)

def restrict7 (g keep : List ℕ) (ps : Prices) (b : ℕ) : Bool :=
  (rows g).all fun z =>
    let p := price z.1 ps
    decide (b ≤ p ∧ (z.1 ∈ keep ∨ allowance 7 ps < 7*b+p))

theorem pair_price (m : xs ∈ Pairs g) (ok : valid7 g ps = true) :
    (xs.map fun x => price x ps).sum ≤ allowance 7 ps := by
  induction ps with
  | nil => simp [allowance,price]
  | cons z ps ih =>
    obtain ⟨a,s,w⟩ := z
    unfold valid7 at ok
    rw [List.all_cons,Bool.and_eq_true] at ok
    obtain ⟨e,i⟩ := of_decide_eq_true ok.1
    change s = 7 at e
    subst s
    have t := once i (show xs ∈ within 8 54 ((choices g true).map (charged g 7 true)) from m)
      (by intro y j; obtain ⟨_,_,rfl⟩ := List.mem_map.mp j; rfl)
    have collect (ys : List ℕ) :
        (ys.map fun x => price x ((a,7,w)::ps)).sum =
        (ys.filter fun x => a &&& x == 0).length*w + (ys.map fun x => price x ps).sum := by
      induction ys with
      | nil => simp
      | cons x ys h =>
        rw [List.map_cons,List.sum_cons,h,List.map_cons,List.sum_cons,price,List.filter_cons]
        split
        · rw [List.length_cons,Nat.succ_mul]
          omega
        omega
    rw [collect,allowance]
    exact Nat.add_le_add (Nat.mul_le_mul_right w t) (ih ok.2)

theorem within_shrink {out : List Pick} (m : xs ∈ within d t pool)
    (inc : ∀ z ∈ pool, z.bits ∈ xs → z ∈ out) : xs ∈ within d t out := by
  induction d generalizing t pool xs out with
  | zero => exact m
  | succ d ih =>
    rw [within,List.mem_flatMap] at m ⊢
    obtain ⟨z,i,u⟩ := m
    split at u
    next bound =>
      obtain ⟨ys,j,rfl⟩ := List.mem_map.mp u
      refine ⟨z,inc z i (List.mem_cons_self ..),?_⟩
      rw [ite_eq_left bound]
      refine List.mem_map.mpr ⟨ys,ih j ?_,rfl⟩
      intro y l k
      obtain ⟨p,q⟩ := List.mem_filter.mp l
      exact List.mem_filter.mpr ⟨inc y p (List.mem_cons_of_mem _ k),q⟩
    exact (List.not_mem_nil u).elim

theorem narrow7 (ok : valid7 g ps = true) (bound : restrict7 g keep ps b = true)
    (m : xs ∈ Pairs g) : xs ∈ shortPairs g keep := by
  have ub := pair_price m ok
  unfold Pairs at m
  obtain ⟨len,members⟩ := within_members m
  have low (x : ℕ) (i : x ∈ xs) : b ≤ price x ps ∧
      (x ∈ keep ∨ allowance 7 ps < 7*b + price x ps) := by
    obtain ⟨_,j,rfl⟩ := members x i
    obtain ⟨z,p,rfl⟩ := List.mem_map.mp j
    exact of_decide_eq_true (List.all_eq_true.mp bound z p)
  apply within_shrink m
  intro z j i
  obtain ⟨y,p,rfl⟩ := List.mem_map.mp j
  let x := (charged g 7 true y).bits
  have mem : x ∈ keep := by
    rcases (low x i).2 with a|gt
    · exact a
    have perm := List.perm_cons_erase i
    have le : ((xs.erase x).map fun _ => b).sum ≤
        ((xs.erase x).map fun a => price a ps).sum :=
      List.sum_le_sum (fun _ h => (low _ (List.mem_of_mem_erase h)).1)
    have con (us : List ℕ) : (us.map fun _ => b).sum = us.length*b := by
      induction us with
      | nil => simp
      | cons _ _ ih => rw [List.map_cons,List.sum_cons,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]
    rw [con,List.length_erase_of_mem i,len] at le
    rw [(perm.map (fun a => price a ps)).sum_eq,List.map_cons,List.sum_cons] at ub
    change price x ps + ((xs.erase x).map fun a => price a ps).sum ≤ _ at ub
    omega
  exact List.mem_map.mpr ⟨x,mem,rfl⟩

end Erdos151.ActiveCuts.RowMasks.CutSearch.Positive97
