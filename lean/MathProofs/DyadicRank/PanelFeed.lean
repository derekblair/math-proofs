import MathProofs.DyadicRank.PanelSlots
import MathProofs.DyadicRank.GramRadius
import MathProofs.DyadicRank.PanelDivisor

/-! Uniform feeds for the panel ballot, including the signed determinant. -/
noncomputable section
namespace DyadicRank.Bits
open Sparse
open scoped BigOperators
variable {I J : Type} [Fintype J] [DecidableEq I] [DecidableEq J]

theorem divisor_radius (R : I → Finset J) (s : Finset I) :
    |(gram R s).det| ≤ ((limit J ^ s.card : ℕ) : ℤ) := by
  let U := Pivot.rows (binary R) s
  have diag (i : s) : ∑ j, U i j * U i j ≤ (limit J : ℤ) := by
    have h := (le_abs_self (gram R s i i)).trans (gram_bound R s i i)
    simpa only [gram_eq, Matrix.mul_apply, Matrix.transpose_apply, U] using h
  rw [gram_eq, Nat.cast_pow]
  simpa only [Fintype.card_coe] using Gram.det_int_gram_le U (limit J) diag

/-- The determinant list pays only for the row-energy bits and the signed shift. -/
theorem divisor_prime_count (L s : ℕ) :
    (moduli 1 (L ^ s)).length ≤ Nat.clog 2 L * s + 2 := by
  rw [(moduli_spec 1 _ Nat.one_pos).1]
  apply Nat.clog_le_of_le_pow
  have h := Nat.pow_le_pow_left (Nat.le_pow_clog (by decide : 1 < 2) L) s
  rw [pow_add, pow_mul]
  have : 0 < ((2 : ℕ) ^ Nat.clog 2 L) ^ s := by positivity
  omega

/-- One Gram reduction and elimination per supplied prime, including singular images. -/
def divisorTrial (b k : ℕ) (R : I → Finset J) (s : Finset I) (p : ℕ) : ℕ × ℕ :=
  if hp : p.Prime then
    let t := gramDetWords b k p hp R s
    (t.1,(gramWords b k p hp R s).2 + t.2)
  else (0,0)

def divisorRun (R : I → Finset J) (s : Finset I) : ℤ × ℕ :=
  let b := wordWidth s.card (limit J)
  let k := Nat.clog 2 (limit J+1)
  let B := limit J ^ s.card
  let qs := moduli 1 B
  let t := divisorTrial b k R s
  let z := Radix.recover b (b*qs.length+1) B (fun p => (t p).1) qs
  (z.1,(qs.map fun p => (t p).2).sum + z.2)

def divisorBudget (J : Type) [Fintype J] (d : ℕ) :=
  let b := wordWidth d (limit J)
  let k := Nat.clog 2 (limit J+1)
  let l := (moduli 1 (limit J ^ d)).length
  l * (d*d*(4*(b+1)*k) + 3*d^3*perCube b k) + tableEntryColumns b l

theorem divisorRun_spec (R : I → Finset J) (s : Finset I) :
    (divisorRun R s).1 = (gram R s).det ∧ (divisorRun R s).2 ≤ divisorBudget J s.card := by
  let b := wordWidth s.card (limit J)
  let k := Nat.clog 2 (limit J+1)
  let B := limit J ^ s.card
  let qs := moduli 1 B
  let t := divisorTrial b k R s
  let u := fun p => ((gram R s).det : ZMod p)
  obtain ⟨_,co,hp,hs⟩ := moduli_spec 1 B Nat.one_pos
  have hcap : B ≤ Gram.cap s.card (limit J) :=
    Nat.le_mul_of_pos_left _ (Nat.factorial_pos _)
  have hb (p : ℕ) (h : p ∈ qs) : p ≤ 2^b := prime_fits_of _ _ _ _ hcap h
  have ht (p : ℕ) (h : p ∈ qs) : (t p).1 = (u p).val ∧
      (t p).2 ≤ s.card*s.card*(4*(b+1)*k) + 3*s.card^3*perCube b k := by
    have pr := (hp p h).1
    obtain ⟨he,hc⟩ := gramDetWords_spec b k pr (hb p h) R s (gram_lt R s)
    have hg := (gramWords_spec b k pr (hb p h) R s (gram_lt R s)).2
    simp only [t,divisorTrial,dite_eq_left pr,he,hg]
    exact ⟨congrArg ZMod.val (Int.cast_det _).symm, Nat.add_le_add le_rfl
      (hc.trans (detCost_le b k _))⟩
  have hk := (Radix.product_fits b qs hb).trans_lt
    (Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self _))
  have hr := Radix.recover_spec b _ B u (fun p => (t p).1) qs co
    (fun p h => ⟨(hp p h).1,hb p h,(ht p h).1⟩) hs hk
  have hd := divisor_radius R s
  rw [signedCRT_exact qs co (fun p h => (hp p h).1.ne_zero) B hs u _ hd
    (fun _ _ => rfl)] at hr
  unfold divisorRun
  dsimp only
  rw [hr]
  refine ⟨rfl,Nat.add_le_add ?_ le_rfl⟩
  change (qs.map fun p => (t p).2).sum ≤ qs.length * _
  suffices ∀ l : List ℕ, l ⊆ qs → (l.map fun p => (t p).2).sum ≤
      l.length * (s.card*s.card*(4*(b+1)*k) + 3*s.card^3*perCube b k) from
    this qs (List.Subset.refl _)
  intro l hl
  induction l with
  | nil => simp
  | cons p l ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,add_comm]
    exact Nat.add_le_add (ih (fun _ hm => hl (List.mem_cons_of_mem _ hm)))
      (ht p (hl List.mem_cons_self)).2

/-- The panel route keeps the row-energy count and generates its own primes. -/
theorem panel_prime_count (L d : ℕ) :
    (moduli 2 (L ^ d)).length ≤ Nat.clog 2 L * d + 2 := by
  rw [(moduli_spec 2 _ (by decide)).1,← (moduli_spec 1 _ Nat.one_pos).1]
  exact divisor_prime_count L d

def boardDivisor (R : I → Finset J) (s : Finset I) :=
  panelRun (limit J ^ s.card) (Nat.clog 2 (limit J+1)) R s

def boardBudget (J : Type) [Fintype J] (d : ℕ) :=
  panelBudget (limit J ^ d) (Nat.clog 2 (limit J+1)) d

theorem boardDivisor_spec (R : I → Finset J) (s : Finset I) :
    (boardDivisor R s).1 = (gram R s).det ∧ (boardDivisor R s).2 ≤ boardBudget J s.card :=
  panelRun_spec _ _ R s (divisor_radius R s) (gram_lt R s)

end DyadicRank.Bits

namespace DyadicRank.Cache.Slots
open Arena Route Sparse Hier
variable {n : ℕ} {h : Heap n} {p : ℕ} {N : Input n} {xs ys : List (Fin n)}

def chosenRun (α : ℕ) (h : Heap n) (p : ℕ) (xs : List (Fin n)) : Panel xs × ℕ :=
  let z := chosen h p xs
  let s := keys z.ids
  let g := Bits.boardDivisor (supports h p xs) s
  let b := spanBits n s.card
  let u := Bits.uniformTable α (supports h p xs) s
  (⟨z,bias b g.1,pack (rowOrder xs) (winnerOrder z) (fun i j => bias b (u.1 i j))⟩,u.2 + g.2)

theorem chosenRun_spec (α : ℕ) (t : Index h p (panel N xs ys).1) :
    let z := chosen h p xs
    let s := keys z.ids
    let b := Bits.wordWidth (s.card+1) (limit (Fin n))
    let k := Nat.clog 2 (limit (Fin n)+1)
    let qs := moduli 1 (radius (Fin n) s.card)
    (chosenRun α h p xs).1 = store h p xs ∧
    (chosenRun α h p xs).2 ≤ Bits.uniformBudget xs.toFinset.card s.card b k qs.length α +
      Bits.boardBudget (Fin n) s.card := by
  simp only [chosenRun,store,supports_eq t]
  generalize chosen h p xs = z
  let R := support N xs.toFinset ys.toFinset
  have hm := rectangleWords_eq t z
  obtain ⟨he,hc⟩ := Bits.uniformTable_spec α R (keys z.ids)
  obtain ⟨hv,hd⟩ := Bits.boardDivisor_spec R (keys z.ids)
  refine ⟨?_,by simpa only [Fintype.card_coe] using Nat.add_le_add hc hd⟩
  unfold R at he hv
  simp only [slotBoard,he,hm,hv]
  rfl

theorem chosenRun_read (α : ℕ) (t : Index h p (panel N xs ys).1) :
    let u := (chosenRun α h p xs).1
    let s := keys u.z.ids
    let R := support N xs.toFinset ys.toFinset
    BasisFor R Finset.univ s ∧ readInt u.divisor = (gram R s).det ∧
      readBoard xs u.z u.coeffs = table R s := by
  rw [(chosenRun_spec α t).1]
  exact store_spec t

end DyadicRank.Cache.Slots
