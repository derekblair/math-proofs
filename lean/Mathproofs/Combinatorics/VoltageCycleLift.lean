import Mathlib

/-! A formal voltage lift of a simple based cycle. The lemmas only concern the
cycle's vertices and its directed gains, not a chosen representation of a graph. -/
namespace Mathproofs.VoltageCycleLift

variable {V G : Type*} [Group G]

def lifted {n : Nat} (base : Fin n → V) (phase : Fin n → G) (gain : G)
    (a : Fin (orderOf gain) × Fin n) : V × G :=
  (base a.2, gain ^ a.1.val * phase a.2)

theorem lifted_injective {n : Nat} (base : Fin n → V) (phase : Fin n → G)
    (gain : G) (hbase : Function.Injective base) :
    Function.Injective (lifted base phase gain) := by
  rintro ⟨r, i⟩ ⟨s, j⟩ h
  have hij : i = j := hbase (congrArg Prod.fst h)
  subst j
  have hp : gain ^ r.val = gain ^ s.val := mul_right_cancel (congrArg Prod.snd h)
  have hh : r.val % orderOf gain = s.val % orderOf gain := (pow_inj_mod).mp hp
  have hrs : r = s := Fin.ext (by simpa only [Nat.mod_eq_of_lt r.isLt, Nat.mod_eq_of_lt s.isLt] using hh)
  subst s
  rfl

def successor (m n : Nat) (hm : 0 < m) (hn : 0 < n) :
    Fin m × Fin n → Fin m × Fin n :=
  fun (r, i) =>
    if hi : i.val + 1 < n then
      (r, ⟨i.val + 1, hi⟩)
    else if hr : r.val + 1 < m then
      (⟨r.val + 1, hr⟩, ⟨0, hn⟩)
    else
      (⟨0, hm⟩, ⟨0, hn⟩)

def linearIndex {m n : Nat} (a : Fin m × Fin n) : Nat :=
  a.1.val * n + a.2.val

theorem index_successor {m n : Nat} (hm : 0 < m) (hn : 0 < n)
    (a : Fin m × Fin n) :
    linearIndex (successor m n hm hn a) =
      (linearIndex a + 1) % (m * n) := by
  rcases a with ⟨r,i⟩
  have hrbound := r.isLt
  have hibound := i.isLt
  have hblock : (r.val+1)*n ≤ m*n :=
    Nat.mul_le_mul_right n (by omega)
  by_cases hi : i.val+1 < n
  · have hh : r.val*n+i.val+1 < m*n := by
      rw [Nat.add_mul, Nat.one_mul] at hblock
      omega
    simp only [successor, dif_pos hi, linearIndex, Nat.mod_eq_of_lt hh] <;> omega
  · have hend : i.val+1 = n := by omega
    by_cases hr : r.val+1 < m
    · have hh : (r.val+1)*n < m*n := Nat.mul_lt_mul_of_pos_right hr hn
      have he : r.val*n+i.val+1 = (r.val+1)*n := by
        rw [Nat.add_mul, Nat.one_mul]
        omega
      simp only [successor, dif_neg hi, dif_pos hr, linearIndex, Nat.add_zero, he,
        Nat.mod_eq_of_lt hh]
    · have hlast : r.val+1 = m := by omega
      have hb : r.val*n+i.val+1 = (r.val+1)*n := by
        rw [Nat.add_mul, Nat.one_mul]
        omega
      have he : r.val*n+i.val+1 = m*n := hb.trans (congrArg (fun x : Nat => x*n) hlast)
      simp only [successor, dif_neg hi, dif_neg hr, linearIndex, Nat.zero_mul,
        Nat.add_zero, he, Nat.mod_self]

theorem successor_respects_gain {n : Nat} (hn : 0 < n)
    (base : Fin n → V) (phase : Fin n → G) (gain : G) (hm : 0 < orderOf gain)
    (voltage : V → V → G)
    (hnext : ∀ (i j : Fin n), j.val = i.val+1 →
      phase j = phase i * voltage (base i) (base j))
    (hwrap : ∀ (i : Fin n), i.val+1 = n →
      phase i * voltage (base i) (base ⟨0,hn⟩) = gain * phase ⟨0,hn⟩)
    (k : Fin (orderOf gain) × Fin n) :
    let a := lifted base phase gain k
    let b := lifted base phase gain (successor (orderOf gain) n hm hn k)
    b.2 = a.2 * voltage a.1 b.1 := by
  rcases k with ⟨r,i⟩
  have hrbound := r.isLt
  have hibound := i.isLt
  by_cases hi : i.val+1 < n
  · simp only [successor, dif_pos hi, lifted]
    rw [hnext i ⟨i.val+1,hi⟩ rfl, mul_assoc]
  · have hend : i.val+1 = n := by omega
    by_cases hr : r.val+1 < orderOf gain
    · simp only [successor, dif_neg hi, dif_pos hr, lifted]
      rw [mul_assoc, hwrap i hend, pow_succ, mul_assoc]
    · have hrend : r.val+1 = orderOf gain := by omega
      simp only [successor, dif_neg hi, dif_neg hr, lifted, pow_zero, one_mul]
      rw [mul_assoc, hwrap i hend, ← mul_assoc, ← pow_succ, hrend, pow_orderOf_eq_one, one_mul]

theorem length_dyadic {m n i j : Nat} (hm : m = 2^i) (hn : n = 2^j) :
    m*n = 2^(i+j) := by
  rw [hm, hn, pow_add]

#print axioms lifted_injective
#print axioms index_successor
#print axioms successor_respects_gain
#print axioms length_dyadic

end Mathproofs.VoltageCycleLift
