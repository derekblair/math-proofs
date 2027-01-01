import MathProofs.DyadicRank.WordRank
import MathProofs.DyadicRank.SchurWords
import MathProofs.DyadicRank.Rank48

/-! Rank certificates in both directions. Neither change of basis has to
be trusted invertible. A rank deficit of two settles every cofactor. -/
namespace DyadicRank.RankCertificate
open SevenWords SevenProduct Matrix
variable {p n b : ℕ} [Fact p.Prime]

def mask (R : Type) [Zero R] [One R] (s : Finset (Fin n)) : Sq R n :=
  diagonal fun i => if i ∈ s then 1 else 0

theorem mask_rank (s : Finset (Fin n)) :
    (mask (ZMod p) s).rank = s.card := by
  simp [mask,rank_diagonal]

theorem complete (A : Sq (ZMod p) n) :
    ∃ (s : Finset (Fin n)) (L R U V : Sq (ZMod p) n),
      L * A * R = mask (ZMod p) s ∧ U * mask (ZMod p) s * V = A := by
  obtain ⟨L,R,e,hl,hr,h⟩ := exists_rank_normal_form A
  let s := Finset.univ.filter fun i => (e i).isLeft
  have hd : L * A * R = mask (ZMod p) s := by
    rw [h]
    ext i j
    simp only [mask,diagonal_apply,submatrix_apply,s,Finset.mem_filter,Finset.mem_univ,true_and,
      ← e.injective.eq_iff (a := i) (b := j)]
    cases e i <;> cases e j <;> simp [Matrix.one_apply]
  refine ⟨s,L,R,L⁻¹,R⁻¹,hd,?_⟩
  rw [← hd,← Matrix.mul_assoc,← Matrix.mul_assoc,
    nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hl),Matrix.one_mul,Matrix.mul_assoc,
    mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hr),Matrix.mul_one]

theorem sandwich (L A R : Sq (ZMod p) n) : (L*A*R).rank ≤ A.rank :=
  (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)

theorem sound (A : Sq (ZMod p) n) (s : Finset (Fin n)) (L R U V : Sq (ZMod p) n)
    (h : L*A*R = mask (ZMod p) s) (k : U*mask (ZMod p) s*V = A) :
    A.rank = s.card := by
  have hl := sandwich L A R
  have hu := sandwich U (mask (ZMod p) s) V
  rw [h,mask_rank] at hl
  rw [k,mask_rank] at hu
  exact le_antisymm hu hl

theorem deficit (A : Sq (ZMod p) n) (h : A.rank + 1 < n) :
    A.det = 0 ∧ A.adjugate = 0 := by
  have ha : A.det = 0 := by
    by_contra hn
    rw [rank_of_det_ne_zero hn,Fintype.card_fin] at h
    omega
  refine ⟨ha,?_⟩
  ext i j
  change A.adjugate i j = 0
  by_contra hn
  have hb : (bump A i j).det ≠ 0 := by
    rw [bump_row,det_updateRow_add,updateRow_eq_self,ha,zero_add,← adjugate_apply]
    exact hn
  exact h.ne (bump_rank A i j ha hb)

def check (b p : ℕ) (T : Rank48.Tables) (A : Sq ℕ n) (s : Finset (Fin n))
    (L R U V : Sq ℕ n) : Bool :=
  let f := @Rank48.square n b p T
  decide (f (f L A) R = mask ℕ s ∧ f (f U (mask ℕ s)) V = A)

theorem check_iff (hp : p ≤ 2^b) (hn : (16:ZMod p) ≠ 0)
    (A : Sq (ZMod p) n) (s : Finset (Fin n)) (L R U V : Sq (ZMod p) n) :
    check b p (Rank48.tables p) (words A) s (words L) (words R) (words U) (words V) = true ↔
      L*A*R = mask (ZMod p) s ∧ U*mask (ZMod p) s*V = A := by
  have hm : mask ℕ s = words (mask (ZMod p) s) := by
    ext i j
    simp [words,mask,diagonal_apply,ZMod.val_one'' (Fact.out : Nat.Prime p).ne_one,
      apply_ite ZMod.val]
  have hi : Function.Injective (words (p := p) (I := Fin n) (J := Fin n)) := by
    intro X Y he
    ext i j
    exact ZMod.val_injective p (congrArg (fun W => W i j) he)
  simp only [check,hm,Rank48.square_ok hp hn,decide_eq_true_eq,hi.eq_iff]

end DyadicRank.RankCertificate

namespace DyadicRank.RankCertificate
open SevenWords SevenProduct Matrix
variable {p n b : ℕ} [Fact p.Prime]

/-- A rejected certificate or small deficit falls back to word elimination. -/
noncomputable def inspect (b p : ℕ) (T : Rank48.Tables) (A : Sq ℕ n) (s : Finset (Fin n))
    (L R U V : Sq ℕ n) : ℕ × ℕ × Sq ℕ n :=
  if s.card + 1 < n ∧ check b p T A s L R U V = true then (0,s.card,0)
  else ((Bits.detW b p n A).1,(Bits.select b p A).1.card,(Bits.uniformAdjW b p A).1)

theorem inspect_ok (hp : p ≤ 2^b) (hn : (16:ZMod p) ≠ 0)
    (A : Sq (ZMod p) n) (s : Finset (Fin n)) (L R U V : Sq (ZMod p) n) :
    inspect b p (Rank48.tables p) (words A) s (words L) (words R) (words U) (words V) =
      (A.det.val,A.rank,words A.adjugate) := by
  rw [inspect]
  split
  next h =>
    obtain ⟨hl,hu⟩ := (check_iff hp hn A s L R U V).mp h.2
    have he := sound A s L R U V hl hu
    obtain ⟨hd,ha⟩ := deficit A (he.symm ▸ h.1)
    rw [hd,ha,he]
    have hz : words (0 : Sq (ZMod p) n) = 0 := by ext; simp [words]
    rw [hz,ZMod.val_zero]
  next =>
    exact Prod.ext (Bits.detW_spec b hp n A).1
      (Prod.ext (Bits.select_spec b hp A).2.1 (Bits.uniformAdjW_spec b 0 hp A).1)

end DyadicRank.RankCertificate
