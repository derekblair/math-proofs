import MathProofs.FiveCycleRamsey.Radius
import Mathlib.Data.Nat.Sqrt
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Factorial.Basic

open Finset
open scoped BigOperators
namespace FiveCycleBound
noncomputable section
attribute [local instance] Classical.propDecidable

universe u
variable {V : Type u}

def colorGraph {k : ℕ} (c : V → V → Fin k) (sym : ∀ x y, c x y = c y x) (i : Fin k) :
    SimpleGraph V where
  Adj x y := x ≠ y ∧ c x y = i
  symm := ⟨fun x y h => ⟨h.1.symm, (sym y x).trans h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem edge_partition [Fintype V] {k : ℕ} (c : V → V → Fin k)
    (sym : ∀ x y, c x y = c y x) :
    ∑ i, (2 * (colorGraph c sym i).edgeFinset.card) =
      Fintype.card V * (Fintype.card V - 1) := by
  simp_rw [SimpleGraph.two_mul_card_edgeFinset]
  let S : Finset (V × V) := univ.filter fun p => p.1 ≠ p.2
  have hf (i : Fin k) : S.filter (fun p => c p.1 p.2 = i) =
      univ.filter (fun p : V × V => (colorGraph c sym i).Adj p.1 p.2) := by
    ext p
    simp only [S, mem_filter, mem_univ, true_and]
    rfl
  simp_rw [← hf]
  rw [← card_eq_sum_card_fiberwise (f := fun p => c p.1 p.2) (s := S)
    (t := (univ : Finset (Fin k))) (by intro _ _; simp)]
  have hS : S.card = ∑ x : V, ((univ : Finset V).filter fun y => x ≠ y).card := by
    rw [card_eq_sum_card_fiberwise (f := Prod.fst) (t := (univ : Finset V))
      (by intro _ _; simp)]
    apply sum_congr rfl
    intro x _
    let f : V ↪ V × V := ⟨fun y => (x, y), fun _ _ h => congrArg Prod.snd h⟩
    have hmap : ((univ : Finset V).filter fun y => x ≠ y).map f =
        S.filter (fun p => p.1 = x) := by
      ext ⟨a, b⟩
      simp only [mem_map, mem_filter, mem_univ, true_and, S]
      constructor
      · rintro ⟨y, hxy, hy⟩
        have hpair : (x, y) = (a, b) := hy
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
        exact ⟨hxy, rfl⟩
      · rintro ⟨hab, rfl⟩
        exact ⟨b, hab, rfl⟩
    rw [← hmap, card_map]
  rw [hS]
  have hfilt (x : V) : ((univ : Finset V).filter fun y => x ≠ y) = univ.erase x := by
    ext; simp [ne_comm]
  simp_rw [hfilt, card_erase_of_mem (mem_univ _)]
  simp

def AvoidsFive {k : ℕ} (c : V → V → Fin k) (sym : ∀ x y, c x y = c y x) : Prop :=
  ∀ i, C5Radius.FiveFree (colorGraph c sym i)

theorem indepNum_bound_of_fewer_colors [Fintype V] {k T : ℕ}
    (c : V → V → Fin (k + 2)) (sym : ∀ x y, c x y = c y x)
    (hf : AvoidsFive c sym) (i : Fin (k + 2))
    (hbound : ∀ (W : Type u) [Fintype W] (d : W → W → Fin (k + 1))
      (ds : ∀ x y, d x y = d y x), AvoidsFive d ds → Fintype.card W ≤ T) :
    (colorGraph c sym i).indepNum ≤ T := by
  classical
  obtain ⟨s, hs⟩ := (colorGraph c sym i).exists_isNIndepSet_indepNum
  have hn (x y : s) (h : x ≠ y) : c x.val y.val ≠ i := by
    intro he
    have hd : x.val ≠ y.val := fun eq => h (Subtype.ext eq)
    exact (hs.isIndepSet x.property y.property hd) ⟨hd, he⟩
  let red (x y : s) : Fin (k + 1) :=
    if h : x = y then 0 else Classical.choose (Fin.exists_succAbove_eq (hn x y h))
  have hred (x y : s) (h : x ≠ y) : i.succAbove (red x y) = c x.val y.val := by
    simp only [red, h, dite_false]
    exact Classical.choose_spec (Fin.exists_succAbove_eq (hn x y h))
  have hsym (x y : s) : red x y = red y x := by
    by_cases h : x = y
    · subst y; rfl
    · apply i.succAboveEmb.injective
      change i.succAbove (red x y) = i.succAbove (red y x)
      rw [hred x y h, hred y x (Ne.symm h), sym]
  have hnew : AvoidsFive red hsym := by
    intro j a b x y z ab bx xy yz za ax ay by' bz xz
    let lift {v w : s} (h : (colorGraph red hsym j).Adj v w) :
        (colorGraph c sym (i.succAbove j)).Adj v.val w.val :=
      ⟨fun he => h.1 (Subtype.ext he), (hred v w h.1).symm.trans (congrArg i.succAbove h.2)⟩
    exact hf _ a.val b.val x.val y.val z.val (lift ab) (lift bx) (lift xy)
      (lift yz) (lift za) (fun h => ax (Subtype.ext h)) (fun h => ay (Subtype.ext h))
      (fun h => by' (Subtype.ext h)) (fun h => bz (Subtype.ext h)) (fun h => xz (Subtype.ext h))
  have hcard := hbound s red hsym hnew
  rw [Fintype.card_coe, hs.card_eq] at hcard
  exact hcard

theorem aggregate [Fintype V] {k : ℕ} (c : V → V → Fin k)
    (sym : ∀ x y, c x y = c y x) {T : ℕ}
    (hIndep : ∀ i, (colorGraph c sym i).indepNum ≤ T)
    (hGraph : ∀ i, 5 * (colorGraph c sym i).edgeFinset.card ≤
      27 * (colorGraph c sym i).indepNum ^ 2 + 15 * (colorGraph c sym i).indepNum) :
    5 * (Fintype.card V * (Fintype.card V - 1)) ≤ k * (54 * T ^ 2 + 30 * T) := by
  rw [← edge_partition c sym, Finset.mul_sum]
  calc
    _ ≤ ∑ _i : Fin k, (54 * T ^ 2 + 30 * T) := by
      apply Finset.sum_le_sum
      intro i _
      have h := hGraph i
      have hd := hIndep i
      have hd2 : (colorGraph c sym i).indepNum ^ 2 ≤ T ^ 2 := Nat.pow_le_pow_left hd _
      omega
    _ = _ := by simp

def recurrence : ℕ → ℕ
  | 0 => 4
  | k + 1 => 1 + Nat.sqrt ((k + 2) * (54 * (recurrence k) ^ 2 + 30 * recurrence k) / 5)

theorem one_color [Fintype V] (c : V → V → Fin 1)
    (sym : ∀ x y, c x y = c y x) (hf : AvoidsFive c sym) :
    Fintype.card V ≤ 4 := by
  by_contra h
  have h5 : 5 ≤ Fintype.card V := by omega
  let f : Fin 5 ↪ V := (Fin.castLEEmb h5).trans (Fintype.equivFin V).symm.toEmbedding
  have e {i j : Fin 5} (hij : i ≠ j) : (colorGraph c sym 0).Adj (f i) (f j) :=
    ⟨f.injective.ne hij, Subsingleton.elim _ _⟩
  exact hf 0 (f 0) (f 1) (f 2) (f 3) (f 4)
    (e (by decide)) (e (by decide)) (e (by decide)) (e (by decide)) (e (by decide))
    (f.injective.ne (by decide)) (f.injective.ne (by decide))
    (f.injective.ne (by decide)) (f.injective.ne (by decide)) (f.injective.ne (by decide))

theorem recurrence_upper
    (hGraph : ∀ (W : Type u) [Fintype W] (G : SimpleGraph W) [DecidableRel G.Adj],
      C5Radius.FiveFree G → 5 * G.edgeFinset.card ≤ 27 * G.indepNum ^ 2 + 15 * G.indepNum)
    (k : ℕ) :
    ∀ (W : Type u) [Fintype W] (c : W → W → Fin (k + 1))
      (sym : ∀ x y, c x y = c y x), AvoidsFive c sym → Fintype.card W ≤ recurrence k := by
  induction k with
  | zero =>
    intro W _ c sym hf
    exact one_color c sym hf
  | succ k ih =>
    intro W _ c sym hf
    have hi (i : Fin (k + 2)) :
        (colorGraph c sym i).indepNum ≤ recurrence k :=
      indepNum_bound_of_fewer_colors c sym hf i ih
    have hm := aggregate c sym hi (fun i => hGraph W (colorGraph c sym i) (hf i))
    let n := Fintype.card W
    let t := (k + 2) * (54 * recurrence k ^ 2 + 30 * recurrence k)
    have hn : (n - 1) * (n - 1) ≤ t / 5 := by
      apply (Nat.le_div_iff_mul_le (by decide : (0 : ℕ) < 5)).2
      have hc : (n - 1) * (n - 1) ≤ n * (n - 1) := Nat.mul_le_mul_right _ (Nat.sub_le ..)
      have ht := Nat.mul_le_mul_left 5 hc
      change 5 * (n * (n - 1)) ≤ t at hm
      simpa [Nat.mul_comm _ 5] using ht.trans hm
    have hh := Nat.le_sqrt.mpr hn
    change n ≤ 1 + Nat.sqrt (t / 5)
    omega

theorem recurrence_pos (k : ℕ) : 1 ≤ recurrence k := by
  cases k <;> simp [recurrence]

theorem step_scaled (k a : ℕ) (hk : 2 ≤ k) (ha : 1 ≤ a) :
    5 * (Nat.sqrt (k * (54 * a ^ 2 + 30 * a) / 5) + 2) ^ 2 ≤ 54 * k * (a + 1) ^ 2 := by
  set t := k * (54 * a ^ 2 + 30 * a)
  set r := Nat.sqrt (t / 5)
  have hr0 : r * r ≤ t / 5 := Nat.sqrt_le _
  have hr : 5 * r ^ 2 ≤ t := by
    have h := Nat.mul_le_mul_left 5 hr0
    have ht : 5 * (t / 5) ≤ t := by
      rw [Nat.mul_comm]
      exact Nat.div_mul_le_self _ _
    simpa [pow_two] using h.trans ht
  have ha0 : 54 * a ^ 2 + 30 * a ≤ 90 * (a + 1) ^ 2 := by nlinarith
  have hs : t ≤ 5 * (3 * k * (a + 1)) ^ 2 := by
    calc
      t ≤ k * (90 * (a + 1) ^ 2) := Nat.mul_le_mul_left _ ha0
      _ = (k * 2) * (45 * (a + 1) ^ 2) := by ring
      _ ≤ (k * k) * (45 * (a + 1) ^ 2) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hk)
      _ = _ := by ring
  have hr1 : r ≤ 3 * k * (a + 1) := by
    by_contra h
    have hlt' : 3 * k * (a + 1) < r := Nat.lt_of_not_ge h
    have hlt := Nat.pow_lt_pow_left hlt' (by decide : 2 ≠ 0)
    exact (not_lt_of_ge (hr.trans hs)) (Nat.mul_lt_mul_of_pos_left hlt (by decide))
  have hka : k ≤ k * a := by simpa using Nat.mul_le_mul_left k ha
  have hk12 : 20 ≤ 12 * k := by omega
  calc
    5 * (r + 2) ^ 2 = 5 * r ^ 2 + 20 * r + 20 := by ring
    _ ≤ t + 20 * (3 * k * (a + 1)) + 20 :=
      Nat.add_le_add_right (Nat.add_le_add hr (Nat.mul_le_mul_left _ hr1)) _
    _ ≤ 54 * k * (a + 1) ^ 2 := by
      change k * (54 * a ^ 2 + 30 * a) + 20 * (3 * k * (a + 1)) + 20 ≤ 54 * k * (a + 1) ^ 2
      nlinarith

theorem recurrence_closed (k : ℕ) :
    5 ^ k * (recurrence k + 1) ^ 2 ≤ 25 * 54 ^ k * (k + 1).factorial := by
  induction k with
  | zero => simp [recurrence]
  | succ k ih =>
    have hstep := step_scaled (k + 2) (recurrence k) (by omega) (recurrence_pos k)
    have he : 5 * (recurrence (k + 1) + 1) ^ 2 ≤ 54 * (k + 2) * (recurrence k + 1) ^ 2 := by
      rw [show recurrence (k + 1) + 1 =
        Nat.sqrt ((k + 2) * (54 * (recurrence k) ^ 2 + 30 * recurrence k) / 5) + 2 from by
        rw [recurrence]; omega]
      exact hstep
    calc
      5 ^ (k + 1) * (recurrence (k + 1) + 1) ^ 2 =
          5 ^ k * (5 * (recurrence (k + 1) + 1) ^ 2) := by ring
      _ ≤ 5 ^ k * (54 * (k + 2) * (recurrence k + 1) ^ 2) := Nat.mul_le_mul_left _ he
      _ = (54 * (k + 2)) * (5 ^ k * (recurrence k + 1) ^ 2) := by ring
      _ ≤ (54 * (k + 2)) * (25 * 54 ^ k * (k + 1).factorial) := Nat.mul_le_mul_left _ ih
      _ = 25 * 54 ^ (k + 1) * (k + 2).factorial := by
        rw [show (k + 2).factorial = (k + 2) * (k + 1).factorial from Nat.factorial_succ (k + 1)]
        ring

theorem all_colors_closed [Fintype V]
    (hGraph : ∀ (W : Type u) [Fintype W] (G : SimpleGraph W) [DecidableRel G.Adj],
      C5Radius.FiveFree G → 5 * G.edgeFinset.card ≤ 27 * G.indepNum ^ 2 + 15 * G.indepNum)
    (k : ℕ) (c : V → V → Fin (k + 1)) (sym : ∀ x y, c x y = c y x)
    (hf : AvoidsFive c sym) :
    5 ^ k * (Fintype.card V + 1) ^ 2 ≤ 25 * 54 ^ k * (k + 1).factorial := by
  have hu := Nat.add_le_add_right (recurrence_upper hGraph k V c sym hf) 1
  have hp := Nat.pow_le_pow_left hu 2
  exact (Nat.mul_le_mul_left (5 ^ k) hp).trans (recurrence_closed k)

end
end FiveCycleBound
