import GoodHomogeneousWindows
import SparseBudget

namespace NfaSparseWordSelection

open BufferedWindows AcceptingCrossingCharge GlobalGapWords
open scoped BigOperators

variable {Q Alphabet M : Type*}
    [Fintype Q] [DecidableEq Q] [Fintype Alphabet] [Monoid M] [Fintype M]

def windowFactor (Alphabet M : Type*) [Fintype Alphabet] [Fintype M] : ℕ :=
  blockSize M * Fintype.card (Key Alphabet M (blockSize M))

def ramsey (M : Type*) [Fintype M] (h : ℕ) : ℕ :=
  RamseyPairs.bound (Fintype.card M) h

omit [Fintype Alphabet] in
private theorem key_nonempty : Nonempty (Key Alphabet M (blockSize M)) :=
  ⟨(fun _ => none,1,1)⟩

theorem windowFactor_pos : 0 < windowFactor Alphabet M := by
  have := key_nonempty (Alphabet:=Alphabet) (M:=M)
  exact Nat.mul_pos blockSize_positive Fintype.card_pos

/-- The real input word has equal-type and gap-homogeneous buffered
windows, and no one accepting run can cross d of the chosen windows. -/
theorem from_sparse_word
    (A : Alphabet → Matrix Q Q ℕ) (hBool : ∀ a s t, A a s t≤1)
    (I F : Finset Q) (w : List Alphabet)
    (tag : List Alphabet → M) (tag_append : ∀ u v, tag (u++v)=tag u*tag v)
    (d h : ℕ) (hdr : d ≤ ramsey M h)
    (hn : (max (2*d) (ramsey M h)) * windowFactor Alphabet M ≤ w.length)
    (hsmall : score A I F w *
      ((Fintype.card Q-1).choose d * (ramsey M h).choose d * d.factorial) *
      (2*windowFactor Alphabet M)^d < w.length^d) :
    ∃ (t : Fin (w.length / blockSize M) → Mark tag w)
      (selected : Fin h ↪o Fin (w.length / blockSize M))
      (pool : Finset (Fin (w.length / blockSize M))) (V : M),
      (∀ i, selected i ∈ pool) ∧
      (∀ i j, i < j → (t i).right ≤ (t j).left) ∧
      (∀ i ∈ pool, ∀ j ∈ pool,
         slice w (t i).start (t i).stop = slice w (t j).start (t j).stop ∧
         tag (w.take (t i).start)=tag (w.take (t j).start) ∧
         tag (w.drop (t i).stop)=tag (w.drop (t j).stop)) ∧
      (∀ i j : Fin h, i < j →
         tag (slice w (t (selected i)).stop (t (selected j)).start)=V) ∧
      ∀ p : Accepted A I F w,
        ((Finset.univ.map selected.toEmbedding) ∩ crossed pool
          (fun i => ⟨(t i).start, Nat.lt_succ_of_le
            ((t i).nonempty.le.trans ((t i).right_lt.le.trans (t i).end_le))⟩)
          (fun i => ⟨(t i).stop, Nat.lt_succ_of_le
            ((t i).right_lt.le.trans (t i).end_le)⟩) p).card < d := by
  classical
  let B := blockSize M
  let K := Fintype.card (Key Alphabet M B)
  let W := windowFactor Alphabet M
  let r := ramsey M h
  let q := w.length/W
  have hw : W=B*K := rfl
  have hP : 0<W := windowFactor_pos
  have hK : 0<K := by
    let : Nonempty (Key Alphabet M B) := ⟨(fun _ => none,1,1)⟩
    exact Fintype.card_pos
  have hLarge : max (2*d) r ≤ q := (Nat.le_div_iff_mul_le hP).2 hn
  have hdq : 2*d≤q := (le_max_left _ _).trans hLarge
  have hrq : r≤q := (le_max_right _ _).trans hLarge
  obtain ⟨t, ht, _⟩ := many_disjoint_marks tag tag_append w
  have htWidth : ∀ i, (t i).stop-(t i).start ≤ B := by
    intro i
    have ha := (ht i).1.trans (t i).left_lt.le
    have hb := (t i).right_lt.le.trans (ht i).2
    rw [Nat.add_mul,Nat.one_mul] at hb
    omega
  have hqK : K*q≤w.length/B := by
    have hdiv : q=(w.length/B)/K := by dsimp [q]; rw [hw,Nat.div_div_eq_div_mul]
    rw [hdiv,Nat.mul_comm]
    exact Nat.div_mul_le_self _ _
  obtain ⟨pool,hq,hsame⟩ := equal_window_types tag w B (w.length/B) q t htWidth hqK
  have hord : ∀ i j, i<j → (t i).right≤(t j).left := by
    intro i j h
    exact (ht i).2.trans ((Nat.mul_le_mul_right B (show (i:ℕ)+1≤(j:ℕ) from h)).trans (ht j).1)
  have hsmall2 := NfaSparseBudget.sparse_implies_avoidance_budget
    (n:=w.length) (B:=W) (d:=d) (C:=(Fintype.card Q-1).choose d*r.choose d*d.factorial)
    (F:=score A I F w) hP ((Nat.le_div_iff_mul_le hP).1 hdq) hsmall
  have hbudget : score A I F w * (Fintype.card Q-1).choose d * r.choose d < pool.card.choose d := by
    rw [hq]
    apply Nat.lt_of_mul_lt_mul_left (a:=d.factorial)
    calc
      _ = score A I F w * ((Fintype.card Q-1).choose d*r.choose d*d.factorial) := by ac_rfl
      _ < (q+1-d)^d := hsmall2
      _ ≤ q.descFactorial d := q.pow_sub_le_descFactorial d
      _ = _ := Nat.descFactorial_eq_factorial_mul_choose _ _
  obtain ⟨sel,V,hsub,hcol,hcross⟩ := GoodHomogeneousWindows.select
    A hBool I F w tag _ h d t pool hord hdr (by change r ≤ pool.card; rwa [hq]) hbudget
  exact ⟨t,sel,pool,V,hsub,hord,hsame,hcol,hcross⟩

#print axioms from_sparse_word
end NfaSparseWordSelection
