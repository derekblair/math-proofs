import MathProofs.DyadicRank.ProfileCross
import MathProofs.DyadicRank.ProfileGuard
import MathProofs.DyadicRank.ProfileSymmetry

/-! Select one representative per proportionality class of middle
rows. One nonzero pivot reduces the test from n² to n minors per
ordered pair. Every test is over the integers, before screening. -/
noncomputable section
namespace DyadicRank.Cache.Slots.Deferred.Direct
open Sieve Finset
open Sieve.Pinned (Rows Role)
variable {n p M : ℕ}

def Cross (u v : Weight (Fin n)) : Prop := ∀ x y, u x * v y = u y * v x

theorem Cross.symm {u v : Weight (Fin n)} (h : Cross u v) : Cross v u := by
  intro x y
  rw [mul_comm (v x),mul_comm (v y),h y x]

theorem Cross.trans {u v z : Weight (Fin n)} (h : Cross u v) (g : Cross v z)
    (hv : ∃ a, v a ≠ 0) : Cross u z := by
  obtain ⟨a,ha⟩ := hv
  intro x y
  apply mul_left_cancel₀ ha
  calc
    v a * (u x * z y) = (u x * v a) * z y := by ring
    _ = u a * (v x * z y) := by rw [h x a,mul_assoc]
    _ = (u y * v a) * z x := by rw [g x y,h y a,mul_assoc]
    _ = v a * (u y * z x) := by ring

theorem cross_pivot {u v : Weight (Fin n)} {a : Fin n} (ha : u a ≠ 0) :
    (∀ x, u a * v x = u x * v a) ↔ Cross u v := by
  refine ⟨fun h x y => ?_,fun h => h a⟩
  apply mul_left_cancel₀ ha
  calc
    u a * (u x * v y) = u x * (u a * v y) := by ring
    _ = u y * (u a * v x) := by rw [h y,h x]; ring
    _ = u a * (u y * v x) := by ring

def weightBits (M : ℕ) := Nat.clog 2 (M+1)

private theorem weight_lt {u : Weight (Fin n)} (hu : small M u) (x : Fin n) :
    (u x).natAbs < 2^weightBits M := by
  have h := hu x
  rw [Int.abs_eq_natAbs] at h
  exact (Nat.lt_succ_of_le (Int.ofNat_le.mp h)).trans_le
    (Nat.le_pow_clog (by decide : 1 < 2) (M+1))

def rowTest (M : ℕ) (u v : Weight (Fin n)) : Bool × ℕ :=
  match univ.toList.find? (fun a => (probeWeight M (u a)).1) with
  | none => (true,0)
  | some a =>
    let t := fun x => crossTest (weightBits M) (u a) (v x) (u x) (v a)
    (decide (∀ x, (t x).1 = true),∑ x, (t x).2)

theorem rowTest_spec {u v : Weight (Fin n)} (hu : small M u) (hv : small M v) :
    ((rowTest M u v).1 = true ↔ Cross u v) ∧
      (rowTest M u v).2 ≤ n*crossColumns (weightBits M) := by
  have flag (a : Fin n) := probeWeight_eq (hu a)
  unfold rowTest
  split
  next he =>
    have hz (x : Fin n) : u x = 0 := by
      simpa [flag] using
        List.find?_eq_none.mp he x (mem_toList.mpr (mem_univ x))
    exact ⟨⟨fun _ x y => by rw [hz x,hz y,zero_mul,zero_mul],fun _ => rfl⟩,Nat.zero_le _⟩
  next a he =>
    have ha : u a ≠ 0 := by simpa only [flag,decide_eq_true_eq] using List.find?_some he
    have ht (x : Fin n) := crossTest_spec (weight_lt hu a) (weight_lt hv x)
      (weight_lt hu x) (weight_lt hv a)
    simp only [ht,decide_eq_true_eq,sum_const,card_univ,Fintype.card_fin,Nat.nsmul_eq_mul]
    exact ⟨cross_pivot ha,le_rfl⟩

def middleRow (w : Rows n p) (i : Fin p) := w (.inr i)

def testColumns (M : ℕ) (w : Rows n p) :=
  ∑ i, ∑ j, (rowTest M (middleRow w i) (middleRow w j)).2

def testLimit (n p M : ℕ) := p*(p*(n*crossColumns (weightBits M)))

theorem testColumns_le {w : Rows n p} (hw : ∀ j, small M (w j)) :
    testColumns M w ≤ testLimit n p M := by
  calc
    _ ≤ ∑ _i : Fin p, ∑ _j : Fin p, n*crossColumns (weightBits M) :=
      sum_le_sum fun i _ => sum_le_sum fun j _ =>
        (rowTest_spec (hw (.inr i)) (hw (.inr j))).2
    _ = _ := by simp only [testLimit,sum_const,card_univ,Fintype.card_fin,Nat.nsmul_eq_mul]

def matchesFor (M : ℕ) (w : Rows n p) (i : Fin p) :=
  insert i (univ.filter fun j => (rowTest M (middleRow w i) (middleRow w j)).1 = true)

private theorem matches_nonempty (M : ℕ) (w : Rows n p) (i : Fin p) :
    (matchesFor M w i).Nonempty := ⟨i,mem_insert_self _ _⟩

def leader (M : ℕ) (w : Rows n p) (i : Fin p) :=
  (matchesFor M w i).min' (matches_nonempty M w i)

theorem matchesFor_iff {w : Rows n p} (hw : ∀ j, small M (w j)) (i j : Fin p) :
    j ∈ matchesFor M w i ↔ Cross (middleRow w i) (middleRow w j) := by
  have ht := (rowTest_spec (hw (.inr i)) (hw (.inr j))).1
  simp only [matchesFor,mem_insert,mem_filter,mem_univ,true_and]
  refine ⟨?_,fun h => Or.inr (ht.mpr h)⟩
  rintro (rfl|h)
  · exact fun x y => mul_comm _ _
  · exact ht.mp h

theorem leader_cross {w : Rows n p} (hw : ∀ j, small M (w j)) (i : Fin p) :
    Cross (middleRow w i) (middleRow w (leader M w i)) :=
  (matchesFor_iff hw _ _).mp (min'_mem _ (matches_nonempty M w i))

/-- Reject zero rows first. Without that check the zero row would
match every other row and transitivity could fail. -/
theorem leader_eq {w : Rows n p} (hw : ∀ j, small M (w j))
    (hg : (profileGuard M w).1 = true) {i j : Fin p}
    (h : Cross (middleRow w i) (middleRow w j)) : leader M w i = leader M w j := by
  have hn := ((profileGuard_iff hw).mp hg).2
  have he : matchesFor M w i = matchesFor M w j := by
    ext a
    rw [matchesFor_iff hw,matchesFor_iff hw]
    exact ⟨fun g => h.symm.trans g (hn (.inr i)),fun g => h.trans g (hn (.inr j))⟩
  have same (s t : Finset (Fin p)) (hs : s.Nonempty) (ht : t.Nonempty) (e : s = t) :
      s.min' hs = t.min' ht := by subst t; rfl
  exact same _ _ (matches_nonempty M w i) (matches_nonempty M w j) he

end DyadicRank.Cache.Slots.Deferred.Direct
