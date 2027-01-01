import MathProofs.DyadicRank.StoredCoverSize
import MathProofs.DyadicRank.StoredQuotGap

/-! For the increasing tournament every forward sibling rectangle
is constant one and every reverse rectangle is zero. -/
noncomputable section
namespace DyadicRank.StoredOrder
open Finset Matrix
open Route (Input)
open Sparse (host)
variable {n : ℕ}

def tournament (n : ℕ) : Input n := fun x => (univ.filter fun y => x < y).toList

def natural (n : ℕ) : Order (Fin n) :=
  ⟨List.finRange n,List.nodup_finRange n,Sieve.Pinned.Discovery.ids n⟩

theorem arc (x y : Fin n) : y ∈ tournament n x ↔ x < y := by
  simp [tournament]

theorem loopless (x : Fin n) : x ∉ tournament n x :=
  fun h => (lt_irrefl x) ((arc x x).mp h)

theorem ordered_cuts {s t : Finset (Fin n)} (h : ∀ x ∈ s, ∀ y ∈ t, x < y) :
    (cut (host (tournament n)) s t).rank ≤ 1 ∧
      (cut (host (tournament n)) t s).rank ≤ 1 := by
  let A := host (tournament n)
  have hf : A.submatrix (fun i : s => i.val) (fun j : t => j.val) =
      vecMulVec (fun _ : s => (1 : ℚ)) (fun _ : t => (1 : ℚ)) := by
    ext i j
    simp [A,host,arc,vecMulVec_apply,h _ i.property _ j.property]
  have hb : A.submatrix (fun j : t => j.val) (fun i : s => i.val) =
      vecMulVec (fun _ : t => (0 : ℚ)) (fun _ : s => (1 : ℚ)) := by
    ext j i
    simp [A,host,arc,vecMulVec_apply,not_lt.mpr (h _ i.property _ j.property).le]
  rw [rank_cut,rank_cut,hf,hb]
  exact ⟨rank_vecMulVec_le _ _,rank_vecMulVec_le _ _⟩

theorem ordered_bound (d : ℕ) (vs : List (Fin n)) (hs : vs.Pairwise (· < ·)) :
    bounded (host (tournament n)) 1 d vs := by
  induction d generalizing vs with
  | zero => trivial
  | succ d ih =>
    have hu : (left vs ++ right vs).Pairwise (· < ·) := by rw [join]; exact hs
    obtain ⟨hl,hr,h⟩ := List.pairwise_append.mp hu
    have he := ordered_cuts (s := (left vs).toFinset) (t := (right vs).toFinset)
      (fun x hx y hy => h x (List.mem_toFinset.mp hx) y (List.mem_toFinset.mp hy))
    exact fun _ => ⟨he.1,he.2,ih _ hl,ih _ hr⟩

theorem rank_one (n : ℕ) :
    bounded (host (tournament n)) 1 (depth (natural n)) (natural n).vertices :=
  ordered_bound _ _ (List.pairwise_lt_finRange n)

end DyadicRank.StoredOrder
