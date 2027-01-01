import MathProofs.DyadicRank.StoredChainGuard
import MathProofs.DyadicRank.StoredOrderGap

/-! One exceptional backward arc suffices. Ordered forward
rectangles remain constant one. The reverse is a restriction of
the outer product of two singleton indicators. -/
noncomputable section
namespace DyadicRank.StoredChain.Gap
open Finset Matrix
open Route (Input)
open Sparse (host)
open StoredOrder (natural)
variable {n : ℕ}

def hostList (n : ℕ) : Input n :=
  fun x => (univ.filter fun y => x < y ∨ x.val = 2 ∧ y.val = 0).toList

theorem arc (x y : Fin n) :
    y ∈ hostList n x ↔ x < y ∨ x.val = 2 ∧ y.val = 0 := by
  simp [hostList]

theorem loopless (x : Fin n) : x ∉ hostList n x := by
  rw [arc]
  omega

theorem rejects (hn : 3 ≤ n) : test (hostList n) = false := by
  let x : Fin n := ⟨0,by omega⟩
  let y : Fin n := ⟨2,by omega⟩
  have hx : y ∈ hostList n x := (arc x y).mpr (Or.inl (by
    change 0 < (2 : ℕ)
    decide))
  have hy : x ∈ hostList n y := (arc y x).mpr (Or.inr ⟨rfl,rfl⟩)
  cases h : test (hostList n) with
  | false => rfl
  | true => exact (loopless x (((test_iff _).mp h).2.1 x y x hx hy)).elim

theorem ordered_cuts {s t : Finset (Fin n)} (h : ∀ x ∈ s, ∀ y ∈ t, x < y) :
    (cut (host (hostList n)) s t).rank ≤ 1 ∧
      (cut (host (hostList n)) t s).rank ≤ 1 := by
  let A := host (hostList n)
  have hf : A.submatrix (fun i : s => i.val) (fun j : t => j.val) =
      vecMulVec (fun _ : s => (1 : ℚ)) (fun _ : t => (1 : ℚ)) := by
    ext i j
    simp [A,host,arc,vecMulVec_apply,h _ i.property _ j.property]
  have hb : A.submatrix (fun j : t => j.val) (fun i : s => i.val) =
      vecMulVec (fun j : t => if j.val.val = 2 then (1 : ℚ) else 0)
        (fun i : s => if i.val.val = 0 then (1 : ℚ) else 0) := by
    ext j i
    have hl := not_lt.mpr (h _ i.property _ j.property).le
    by_cases hj : j.val.val = 2 <;> by_cases hi : i.val.val = 0 <;>
      simp [A,host,arc,vecMulVec_apply,hl,hj,hi]
  rw [rank_cut,rank_cut,hf,hb]
  exact ⟨rank_vecMulVec_le _ _,rank_vecMulVec_le _ _⟩

theorem ordered_bound (d : ℕ) (vs : List (Fin n)) (hs : vs.Pairwise (· < ·)) :
    bounded (host (hostList n)) 1 d vs := by
  induction d generalizing vs with
  | zero => trivial
  | succ d ih =>
    have hu : (left vs ++ right vs).Pairwise (· < ·) := by rw [join]; exact hs
    obtain ⟨hl,hr,h⟩ := List.pairwise_append.mp hu
    have he := ordered_cuts (s := (left vs).toFinset) (t := (right vs).toFinset)
      (fun x hx y hy => h x (List.mem_toFinset.mp hx) y (List.mem_toFinset.mp hy))
    exact fun _ => ⟨he.1,he.2,ih _ hl,ih _ hr⟩

theorem rank_one (n : ℕ) :
    bounded (host (hostList n)) 1 (depth (natural n)) (natural n).vertices :=
  ordered_bound _ _ (List.pairwise_lt_finRange n)

end DyadicRank.StoredChain.Gap
