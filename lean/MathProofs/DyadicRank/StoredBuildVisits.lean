import MathProofs.DyadicRank.StoredBuildCache

/-! Reserve two complete adjacency scans per vertex, role and
coordinate per bank, even for a literal. The reserve counts failed
membership tests and one header as well as terms actually emitted. -/
noncomputable section
namespace DyadicRank.StoredBuild
open Finset
open Route (Input)
open StoredCut (span widths)
open MomentTwin (transpose transpose_length)
variable {n p D r q : ℕ} [Fact q.Prime]

def width (B : Lists n) (x : Fin n) := 1+(B.rows x).length+(B.cols x).length

theorem width_le (N : Input n) :
    (∑ x, width (prepare N).1 x) ≤ n+2*Arena.entries N := by
  have ha := transpose_length N
  have hb := transpose_length (transpose N).1
  unfold width
  rw [sum_add_distrib,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,Nat.nsmul_eq_mul,mul_one]
  change n+Arena.entries (transpose (transpose N).1).1+Arena.entries (transpose N).1 ≤ _
  omega

def visits (q : ℕ) [Fact q.Prime] (N : Input n) (B : Lists n) (p : ℕ) :
    ℕ → List (Fin n) → ℕ → ℕ
  | 0, _, _ => 0
  | d+1, vs, k =>
    let s := (left vs).toFinset
    let t := (right vs).toFinset
    let i := (StoredPivot.strip (ZMod q) N s t).length
    let j := (StoredPivot.strip (ZMod q) N t s).length
    visits q N B p d (left vs) (k+i) + visits q N B p d (right vs) (k+j) +
      2*(∑ x ∈ vs.toFinset, width B x)*(p*(span k i+span k j))

theorem visits_bound (N : Input n) (B : Lists n) (p d : ℕ) (vs : List (Fin n)) (k : ℕ)
    (hn : vs.Nodup) (ha : bounded (Sparse.host N) r d vs) (hk : k+(d+1)*r+1 ≤ D) :
    visits q N B p d vs k ≤ 4*d*(∑ x ∈ vs.toFinset, width B x)*(p*D) := by
  induction d generalizing vs k with
  | zero => exact Nat.zero_le _
  | succ d ih =>
    obtain ⟨hi,hj,hl,hr⟩ := Sparse.split_bounds ha
    obtain ⟨hnl,hnr,hd⟩ := shores hn
    have hx := (StoredPivot.strip_spec (q := q) N (left vs).toFinset (right vs).toFinset).1
    have hy := (StoredPivot.strip_spec (q := q) N (right vs).toFinset (left vs).toFinset).1
    obtain ⟨ha,hb,hc,he⟩ := widths (hx.trans hi) (hy.trans hj) hk
    have hu := ih _ _ hnl hl ha
    have hv := ih _ _ hnr hr hb
    have hw := Nat.mul_le_mul_left (2*(∑ x ∈ vs.toFinset, width B x))
      (Nat.mul_le_mul_left p (Nat.add_le_add hc he))
    rw [visits]
    refine (Nat.add_le_add (Nat.add_le_add hu hv) hw).trans_eq ?_
    rw [Hier.partition vs,sum_union hd]
    ring

end DyadicRank.StoredBuild
