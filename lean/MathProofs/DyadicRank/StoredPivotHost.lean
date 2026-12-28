import MathProofs.DyadicRank.StoredPivotBudget
import MathProofs.DyadicRank.StoredPivotField
import MathProofs.DyadicRank.Routing

/-! One pass per prime over both directed cuts of the host. Also
reserve a copy of each surviving coefficient and one probe per
reported entry of a selected binary row. -/
noncomputable section
namespace DyadicRank.StoredPivot
open Finset
open Sparse (arcs support mass host)
variable {n r q : ℕ} [Fact q.Prime]

def cutFee (q : ℕ) [Fact q.Prime] (N : Fin n → List (Fin n)) (s t : Finset (Fin n)) :=
  total (ZMod q) (support N s t) + (s.card+t.card)*(strip (ZMod q) N s t).length

def fees (q : ℕ) [Fact q.Prime] (N : Fin n → List (Fin n)) : ℕ → List (Fin n) → ℕ
  | 0, _ => 0
  | d+1, vs =>
    let l := left vs
    let u := right vs
    fees q N d l + fees q N d u + cutFee q N l.toFinset u.toFinset +
      cutFee q N u.toFinset l.toFinset

def probe (h : ℕ) := 6*(h+2)
def row (h : ℕ) := 16*(h+2)+8

theorem cut_bound (N : Fin n → List (Fin n)) (s t : Finset (Fin n))
    (hr : 1 ≤ r) (hk : StoredCut.rank N s t ≤ r) :
    let h := Nat.clog 2 n
    cutFee q N s t ≤ probe h*r*arcs N s t + row h*r^2*s.card + (s.card+t.card)*r := by
  intro h
  have hu := (modular_rank (q := q) N s t).trans hk
  have hm : mass (support N s t) univ = arcs N s t :=
    sum_attach s (fun i => ((N i).toFinset ∩ t).card)
  have ht := total_bound (ZMod q) _ hr hu
  rw [room,Fintype.card_coe,hm,card_univ,Fintype.card_coe] at ht
  have hs : Nat.clog 2 s.card ≤ h := Nat.clog_mono_right 2
    ((card_le_univ s).trans (Fintype.card_fin n).le)
  refine Nat.add_le_add (ht.trans ((Nat.add_le_add_right
    (Nat.mul_le_mul_right _ (Nat.add_le_add_right hs 2)) _).trans_eq ?_))
    (Nat.mul_le_mul_left _ ((strip_spec (q := q) N s t).1.trans hk))
  unfold probe row
  ring

theorem host_bound (N : Fin n → List (Fin n)) (d : ℕ) (vs : List (Fin n))
    (hr : 1 ≤ r) (hk : bounded (host N) r d vs) (hn : vs.Nodup) :
    let h := Nat.clog 2 n
    fees q N d vs ≤ probe h*r*arcs N vs.toFinset vs.toFinset +
      (row h*r^2+2*r)*vs.toFinset.card*d := by
  induction d generalizing vs with
  | zero => intro h; rw [fees]; exact Nat.zero_le _
  | succ d ih =>
    intro h
    obtain ⟨hx,hy,hl,hu⟩ := Sparse.split_bounds hk
    obtain ⟨nl,nu,hj⟩ := shores hn
    rw [fees]
    refine (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (ih _ hl nl) (ih _ hu nu))
      (cut_bound (q := q) N _ _ hr hx)) (cut_bound (q := q) N _ _ hr hy)).trans_eq ?_
    rw [← Sparse.partition vs,Sparse.arcs_split N hj,card_union_of_disjoint hj]
    ring

end DyadicRank.StoredPivot
