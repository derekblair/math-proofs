import MathProofs.HasseJump.ExpressionCoreCombined
import MathProofs.HasseJump.RealizationCost

/-! # A reference order independent of the input numbering guarantee

Refine by all principal downsets. Every vertex comparable in the
forward direction has the same relative order in this list. If every
long pair of an optimum leaf order is such a pair, its displacement
is bounded in both directions.
-/

namespace HasseJump.Clique.Search.Cores
open HasseTreedepth Param Slots.Syntax
open Exterior (Fast)
open Profiles (width)

def column (p : Poset) (a x : ℕ) :=
  decide (a < p.code.N) && entry (rowsOf p.code.lt) x a

def extension (p : Poset) :=
  (natural p).foldl (Refinement.splitAtTest (column p)) (natural p)

theorem extension_time (M : CostModel) (d : Bool) : Fast M d (fun _ => True) extension := by
  have names : PTS M natural := PTS.range' (pts_posetCode.comp pts_N)
  have bit : PTS M fun q : Refinement.Args Poset => column q.1 q.2.1 q.2.2 :=
    (PTS.lt' PTS.snd.fst' ((PTS.fst.comp pts_posetCode).comp pts_N)).and'
      (pts_entry ((PTS.fst.comp pts_posetCode).comp pts_rowsOf) PTS.snd.snd' PTS.snd.fst')
  exact (Exterior.fast_input M d (fun _ => True)).post
    (Refinement.pts_sort (p := column) bit names names)

theorem extension_perm (p : Poset) : (extension p).Perm (List.range p.code.N) :=
  Refinement.perm (column p) (natural p) (natural p)

theorem extension_respects (p : Poset) (x y : Fin p.code.N) (h : p.code.rel x y) :
    (extension p).idxOf x.val < (extension p).idxOf y.val := by
  have mem (u : Fin p.code.N) : u.val ∈ extension p :=
    (extension_perm p).mem_iff.mpr (List.mem_range.mpr u.isLt)
  have lt (u : Fin p.code.N) := List.idxOf_lt_length_of_mem (mem u)
  have bit (a u : Fin p.code.N) : column p a.val u.val = true ↔ p.code.rel u a := by
    rw [column,Bool.and_eq_true,decide_eq_true_eq,entry,getD_rowsOf]
    exact and_iff_right a.isLt
  have mono (a : ℕ) (ha : column p a y.val = true) : column p a x.val = true := by
    have b : a < p.code.N := of_decide_eq_true (Bool.and_eq_true_iff.mp ha).1
    let z : Fin p.code.N := ⟨a,b⟩
    exact (bit z x).mpr (p.isPoset.trans x y z h ((bit z y).mp ha))
  rcases lt_trichotomy ((extension p).idxOf x.val) ((extension p).idxOf y.val) with a | a | a
  · exact a
  · have eq : x.val = y.val := by
      calc
        _ = (extension p)[(extension p).idxOf x.val]'(lt x) := (List.getElem_idxOf (lt x)).symm
        _ = (extension p)[(extension p).idxOf y.val]'(lt y) := by simp only [a]
        _ = _ := List.getElem_idxOf (lt y)
    have same : x = y := Fin.ext eq
    subst x
    exact (p.isPoset.irrefl y h).elim
  have sorted := Refinement.sorted (column p) (natural p) (natural p) (R := fun _ _ => True)
    (List.pairwise_iff_getElem.mpr fun _ _ _ _ _ => trivial)
  have before : Refinement.Before (column p) (fun _ _ => True) (natural p).reverse
      ((extension p)[(extension p).idxOf y.val]'(lt y))
      ((extension p)[(extension p).idxOf x.val]'(lt x)) :=
    List.pairwise_iff_getElem.mp sorted _ _ (lt y) (lt x) a
  rw [List.getElem_idxOf,List.getElem_idxOf] at before
  have eq := (Refinement.monotone before mono).2 y.val
    (List.mem_reverse.mpr (List.mem_range.mpr y.isLt))
  exact (p.isPoset.irrefl y ((bit y y).mp (eq.trans ((bit y x).mpr h)))).elim

private theorem prefix_count {xs ys : List ℕ} (nd : xs.Nodup) (i j : ℕ)
    (bound : i ≤ xs.length) (sub : ∀ x ∈ xs, xs.idxOf x < i → x ∈ ys ∧ ys.idxOf x < j) :
    i ≤ j := by
  have incl : (xs.take i).toFinset ⊆ (ys.take j).toFinset := by
    intro x h
    have m := List.mem_toFinset.mp h
    have all := List.mem_of_mem_take m
    obtain ⟨hy,lt⟩ := sub x all ((List.mem_take_iff_idxOf_lt all).mp m)
    exact List.mem_toFinset.mpr ((List.mem_take_iff_idxOf_lt hy).mpr lt)
  have size := (Finset.card_le_card incl).trans (List.toFinset_card_le _)
  rw [List.toFinset_card_of_nodup (show (xs.take i).Nodup from nd.take),List.length_take,List.length_take,
    min_eq_left bound] at size
  exact size.trans (min_le_left _ _)

theorem shift_of_long {xs ys : List ℕ} (perm : xs.Perm ys) (nd : xs.Nodup) (r : ℕ)
    (long : ∀ x ∈ ys, ∀ y ∈ ys, ys.idxOf x + r < ys.idxOf y → xs.idxOf x < xs.idxOf y) :
    Shift xs ys r r := by
  intro x hx
  have m := perm.mem_iff.mp hx
  constructor
  · have cut : ys.idxOf x - r ≤ xs.idxOf x := by
      apply prefix_count (ys := xs) (perm.nodup_iff.mp nd) _ _ (le_trans (Nat.sub_le _ _)
        (List.idxOf_le_length (a := x) (l := ys)))
      exact fun y hy earlier => ⟨perm.mem_iff.mpr hy,long y hy x m (by omega)⟩
    omega
  · apply Nat.le_of_succ_le_succ
    apply prefix_count (ys := ys) nd _ _ (List.idxOf_lt_length_of_mem hx)
    intro y hy earlier
    have my := perm.mem_iff.mp hy
    refine ⟨my,?_⟩
    by_contra! late
    exact (long x m y my late).not_ge (Nat.le_of_lt_succ earlier)

def Forward (p : Poset) (ys : List ℕ) (r : ℕ) :=
  ∀ x y : Fin p.code.N, ys.idxOf x.val + r < ys.idxOf y.val → p.code.rel x y

theorem forward_shift {p : Poset} {ys : List ℕ} {r : ℕ}
    (perm : ys.Perm (List.range p.code.N)) (h : Forward p ys r) :
    Shift (extension p) ys r r := by
  apply shift_of_long ((extension_perm p).trans perm.symm)
    ((extension_perm p).nodup_iff.mpr List.nodup_range)
  intro x hx y hy le
  let a : Fin p.code.N := ⟨x,List.mem_range.mp (perm.mem_iff.mp hx)⟩
  let b : Fin p.code.N := ⟨y,List.mem_range.mp (perm.mem_iff.mp hy)⟩
  exact extension_respects p a b (h a b le)

def ForwardFamily (d : Bool) (e : ℕ) (p : Poset) :=
  ∃ t : Term (Fin p.code.N) (Fin (width d p)), t.Presents d (Profiles.target d p) ∧
    ∃ r, Forward p (Coded.leaves (named t)) r ∧
      2^(r+r) ≤ 2^(width d p * width d p) * (p.code.N+1)^e

theorem forward_around {d : Bool} {e : ℕ} {p : Poset} (h : ForwardFamily d e p) :
    Around d e extension p (width d p) := by
  obtain ⟨t,pres,r,fwd,le⟩ := h
  have low := (Probe.Table.improved_bounds d p).1
  refine close_around d e extension p
    ⟨extension_perm p,t,pres,r,r,forward_shift (Exterior.leaf_perm pres) fwd,?_⟩
  exact (Nat.pow_le_pow_right (by decide : 0 < 2) (min_le_right _ _)).trans
    (le.trans (Nat.mul_le_mul_right _
      (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul low low))))

theorem forward_case {d : Bool} {e : ℕ} {p : Poset} (h : ForwardFamily d e p) :
    ExactCase d e extension p := .inr (.inl (forward_around h))

theorem forward_exact (M : CostModel) (d : Bool) (e : ℕ) :
    Exterior.Tapes M d (ForwardFamily d e) id ∧ Exterior.Orders M d (ForwardFamily d e) id := by
  obtain ⟨w,gen,ok⟩ := (family d e extension (extension_time M d)).1
  have all : Exterior.Tapes M d (ForwardFamily d e) id :=
    ⟨_,restrict_fast gen (fun _ h => forward_case h),fun p hp => ok p (forward_case hp)⟩
  exact ⟨all,all.orders⟩

end HasseJump.Clique.Search.Cores
