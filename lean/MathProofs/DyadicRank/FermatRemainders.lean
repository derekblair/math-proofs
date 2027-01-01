import MathProofs.DyadicRank.Reciprocal
import MathProofs.DyadicRank.FermatProducts

/-! The remainder trees of Sections 20 and 24 with implemented arithmetic.
The products come from a `Batch.Multiplier`, and the reduction at the root
and the descent from a `Batch.Divider`. The run returns the residues of
`Batch.remainders` within its charge at the rate of the division,
provided the rate of the products is no larger. The tree screen built on
the run is a `PrimeTable.Screening`, with or without the layout, traffic
and control of `TreeLayout`. With the recursion of `FermatRec` and
Newton division on it, every product and remainder of the screen is
implemented at the rate `Newton.rate Fermat.rate`, which is
`86400 S (⌈log₂ 36S⌉ + 2)^2 + 144 S` for total length `S`. Beyond the
marking allowance the screen and its layout stay within
`(8C+43)·Newton.rate Fermat.rate X` cells. The memory, shifts and control
of the two recursions are not charged. -/
namespace DyadicRank

namespace Batch
namespace ModTree
variable {M D : ℕ → ℕ}

/-- The descent with an implemented division: every node divides its
residue by the stored products of its two children. -/
def modRun (d : Divider D) : ModTree → ℕ → List ℕ × ℕ
  | none, _ => ([], 0)
  | leaf _, x => ([x], 0)
  | node l r, x =>
    let a := d.run x l.prod
    let b := d.run x r.prod
    let u := l.modRun d a.1
    let v := r.modRun d b.1
    (u.1 ++ v.1, a.2 + b.2 + (u.2 + v.2))

theorem modRun_spec (d : Divider D) (t : ModTree) (h : ∀ q ∈ t.toList, 0 < q) (x : ℕ) :
    (t.modRun d x).1 = t.down x ∧ (t.modRun d x).2 ≤ t.modCost D x := by
  induction t generalizing x with
  | none => exact ⟨rfl, le_rfl⟩
  | leaf q => exact ⟨rfl, le_rfl⟩
  | node l r hl hr =>
    simp only [toList, List.mem_append] at h
    have h₁ : ∀ q ∈ l.toList, 0 < q := fun q hq => h q (Or.inl hq)
    have h₂ : ∀ q ∈ r.toList, 0 < q := fun q hq => h q (Or.inr hq)
    obtain ⟨a₁, a₂⟩ := d.spec x l.prod (prod_pos l h₁)
    obtain ⟨b₁, b₂⟩ := d.spec x r.prod (prod_pos r h₂)
    obtain ⟨u₁, u₂⟩ := hl h₁ (x % l.prod)
    obtain ⟨v₁, v₂⟩ := hr h₂ (x % r.prod)
    simp only [modRun, down, modCost, a₁, b₁, u₁, v₁]
    exact ⟨trivial, by omega⟩

theorem mulCost_mono (hMD : ∀ N, M N ≤ D N) (t : ModTree) : t.mulCost M ≤ t.mulCost D := by
  induction t with
  | none => exact le_rfl
  | leaf q => exact le_rfl
  | node l r hl hr =>
    have := hMD (bits l.prod + bits r.prod)
    simp only [mulCost]
    omega

/-- The product tree by `m`, the reduction of `y` at the root and the
descent by `d`. -/
def run (m : Multiplier M) (d : Divider D) (t : ModTree) (y : ℕ) : List ℕ × ℕ :=
  let p := t.prodRun m
  let z := d.run y p.1
  let u := t.modRun d z.1
  (u.1, p.2 + z.2 + u.2)

theorem run_spec (hMD : ∀ N, M N ≤ D N) (m : Multiplier M) (d : Divider D) (t : ModTree)
    (h : ∀ q ∈ t.toList, 0 < q) (y : ℕ) :
    (t.run m d y).1 = t.residues y ∧ (t.run m d y).2 ≤ t.cost D y := by
  obtain ⟨p₁, p₂⟩ := prodRun_spec m t
  obtain ⟨z₁, z₂⟩ := d.spec y t.prod (prod_pos t h)
  obtain ⟨u₁, u₂⟩ := modRun_spec d t h (y % t.prod)
  have := mulCost_mono hMD t
  simp only [run, p₁, z₁, u₁, residues, cost]
  refine ⟨trivial, ?_⟩
  omega

end ModTree

/-- `remainders` with the products by `m` and the divisions by `d`. -/
def remaindersRun {M D : ℕ → ℕ} (m : Multiplier M) (d : Divider D) (l : List ℕ) (y : ℕ) :=
  (balanced l).run m d y

theorem remaindersRun_spec {M D : ℕ → ℕ} (hMD : ∀ N, M N ≤ D N) (m : Multiplier M)
    (d : Divider D) (l : List ℕ) (h : ∀ q ∈ l, 0 < q) (y : ℕ) :
    (remaindersRun m d l y).1 = (remainders D l y).1 ∧
      (remaindersRun m d l y).2 ≤ (remainders D l y).2 :=
  ModTree.run_spec hMD m d (balanced l) (by rw [balanced_toList]; exact h) y

end Batch

namespace PrimeTable
open Batch
variable {μ δ : ℕ → ℕ}

/-- The tree screen run by `m` and `d`, charged like `batch`. -/
def batchRun (m : Multiplier μ) (d : Divider δ) (D k : ℕ) :=
  let N := limitFor D k
  let z := enumerate N
  let t := remaindersRun m d z.1 D
  ((survivors z.1 t.1).take k, z.2 + t.2 + (z.1.map bits).sum)

/-- The tree screen run by `m` and `d`, with the layout, traffic and
control of `laid`. -/
def laidRun (m : Multiplier μ) (d : Divider δ) (D k : ℕ) :=
  let N := limitFor D k
  let z := enumerate N
  let t := remaindersRun m d z.1 D
  let T := Batch.balanced z.1
  ((survivors z.1 t.1).take k,
    z.2 + (t.2 + ((T.accessLog D).sum + address z.1 * (T.accessLog D).length) +
      (2 * T.nodes + 1)) + (z.1.map bits).sum)

theorem table_pos (D k : ℕ) : ∀ q ∈ (enumerate (limitFor D k)).1, 0 < q := by
  rw [(enumerate_eq _).1]
  exact fun q hq => (scan_pos _ q hq).1

theorem batchRun_le (hμδ : ∀ N, μ N ≤ δ N) (m : Multiplier μ) (d : Divider δ) (D k : ℕ) :
    (batchRun m d D k).1 = (batch δ D k).1 ∧ (batchRun m d D k).2 ≤ (batch δ D k).2 := by
  obtain ⟨h₁, h₂⟩ := remaindersRun_spec hμδ m d _ (table_pos D k) D
  simp only [batchRun, batch, h₁]
  refine ⟨trivial, ?_⟩
  omega

theorem laidRun_le (hμδ : ∀ N, μ N ≤ δ N) (m : Multiplier μ) (d : Divider δ) (D k : ℕ) :
    (laidRun m d D k).1 = (laid δ D k).1 ∧ (laidRun m d D k).2 ≤ (laid δ D k).2 := by
  obtain ⟨h₁, h₂⟩ := remaindersRun_spec hμδ m d _ (table_pos D k) D
  simp only [laidRun, laid, laidCost, h₁]
  refine ⟨trivial, ?_⟩
  have : (remaindersRun m d (enumerate (limitFor D k)).1 D).2 ≤
      (Batch.balanced (enumerate (limitFor D k)).1).cost δ D := h₂
  omega

/-- The tree screen with implemented products and divisions. -/
def batchTree (m : Multiplier μ) (d : Divider δ) (hμδ : ∀ N, μ N ≤ δ N) (hδ : Rate δ) :
    Screening :=
  ⟨batchRun m d, batchColumns δ, fun D k => by
    obtain ⟨h₁, h₂⟩ := batchRun_le hμδ m d D k
    obtain ⟨h₃, h₄⟩ := batch_spec hδ D k
    exact ⟨h₁.trans h₃, h₂.trans h₄⟩⟩

/-- The tree screen with implemented products and divisions, charged with
its layout, traffic and control. -/
def laidTreeRun (m : Multiplier μ) (d : Divider δ) (hμδ : ∀ N, μ N ≤ δ N) (hδ : Rate δ) :
    Screening :=
  ⟨laidRun m d, laidColumns δ, fun D k => by
    obtain ⟨h₁, h₂⟩ := laidRun_le hμδ m d D k
    obtain ⟨h₃, h₄⟩ := laid_spec hδ D k
    exact ⟨h₁.trans h₃, h₂.trans h₄⟩⟩

/-- For a rate `μ` at least `X (⌈log₂ X⌉ + 1)`, the screen with its layout
stays within `(8C+43) μ(X)` beyond the marking allowance, as in `laid_quasi`. -/
theorem laid_rate (hμ : Rate μ) (hq : ∀ X, X * (Nat.clog 2 X + 1) ≤ μ X) (D N : ℕ) :
    let X := bits D + 2 * tableBits N
    laidColumns μ D N ≤ (8 * Nat.clog 2 (N+1) + 43) * μ X := by
  intro X
  have hT : 1 ≤ tableBits N := by unfold tableBits; omega
  have hN : N + 1 ≤ tableBits N := by
    unfold tableBits
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · decide
    · have h₁ : 1 ≤ bits N := by
        by_contra h₀
        have := lt_two_pow N
        rw [show bits N = 0 by omega] at this
        omega
      have := Nat.mul_le_mul_left (N+1) h₁
      omega
  have m₁ : μ (bits D + tableBits N) ≤ μ X := hμ.mono (by omega)
  have m₂ : μ (2 * tableBits N) ≤ μ X := hμ.mono (by omega)
  have hX := hq X
  show μ (bits D + tableBits N) + 3 * Nat.clog 2 (N+1) * μ (2 * tableBits N) + tableBits N +
      (bits D + (5 * Nat.clog 2 (N+1) + 4) * tableBits N +
        16 * (N+1) * bits ((Nat.clog 2 (N+1) + 1) * tableBits N) + 4 * (N+1)) ≤
    (8 * Nat.clog 2 (N+1) + 43) * μ (bits D + 2 * tableBits N)
  have m₃ := Nat.mul_le_mul_left (3 * Nat.clog 2 (N+1)) m₂
  have hc : Nat.clog 2 (N+1) ≤ N + 1 := Nat.clog_le_of_le_pow (Nat.lt_two_pow_self).le
  generalize Nat.clog 2 (N+1) = c at m₃ hc ⊢
  generalize hXd : bits D + 2 * tableBits N = X' at m₁ m₂ m₃ hX ⊢
  have hXX : X = X' := hXd
  subst hXX
  generalize tableBits N = T at hT hN hXd m₁ m₂ m₃ ⊢
  have hle : X ≤ X * (Nat.clog 2 X + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have hbits : bits X ≤ Nat.clog 2 X + 1 := by
    apply bits_le
    have h₁ := Nat.le_pow_clog (show 1 < 2 by decide) X
    have h₂ : 1 ≤ 2 ^ Nat.clog 2 X := Nat.one_le_two_pow
    rw [pow_succ]
    omega
  have ha : bits ((c + 1) * T) ≤ 2 * (Nat.clog 2 X + 1) := by
    have h₁ : (c + 1) * T ≤ X * X := Nat.mul_le_mul (by omega) (by omega)
    exact (bits_mono h₁).trans ((bits_mul X X).trans (by omega))
  have h₁ : bits D + (5 * c + 4) * T ≤ (5 * c + 5) * (X * (Nat.clog 2 X + 1)) := by
    have : bits D + (5 * c + 4) * T ≤ (5 * c + 5) * X := by
      rw [← hXd]
      nlinarith [Nat.zero_le (c * bits D), Nat.zero_le (c * T)]
    exact this.trans (Nat.mul_le_mul_left _ hle)
  have h₂ : 16 * (N+1) * bits ((c + 1) * T) ≤ 32 * (X * (Nat.clog 2 X + 1)) := by
    calc 16 * (N+1) * bits ((c + 1) * T) ≤ 16 * X * (2 * (Nat.clog 2 X + 1)) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) ha
      _ = 32 * (X * (Nat.clog 2 X + 1)) := by ring
  have h₃ : 4 * (N+1) ≤ 4 * (X * (Nat.clog 2 X + 1)) :=
    Nat.mul_le_mul_left _ ((show N + 1 ≤ X by omega).trans hle)
  have hTX : T ≤ μ X := (show T ≤ X by omega).trans (hle.trans hX)
  have e : (8 * c + 43) * μ X = 3 * c * μ X + (5 * c + 5) * μ X + 32 * μ X + 4 * μ X + 2 * μ X := by
    ring
  have k₁ := Nat.mul_le_mul_left (5 * c + 5) hX
  have k₂ := Nat.mul_le_mul_left 32 hX
  have k₃ := Nat.mul_le_mul_left 4 hX
  rw [e]
  omega

end PrimeTable

end DyadicRank

namespace DyadicRank

/-- Newton division on the recursion of `FermatRec`. -/
def Fermat.divider : Batch.Divider (Newton.rate Fermat.rate) :=
  Newton.divider Fermat.multiplier Fermat.rate_spec

theorem Fermat.quasi_le (X : ℕ) : X * (Nat.clog 2 X + 1) ≤ Newton.rate Fermat.rate X := by
  unfold Newton.rate Fermat.rate
  have h₁ : Nat.clog 2 X ≤ Nat.clog 2 (36 * X) := Nat.clog_mono_right 2 (by omega)
  have h₂ : Nat.clog 2 X + 1 ≤ (Nat.clog 2 (36 * X) + 2)^2 := by nlinarith
  have h₃ : X * (Nat.clog 2 X + 1) ≤ 2400 * (36 * X) * (Nat.clog 2 (36 * X) + 2)^2 := by
    calc X * (Nat.clog 2 X + 1) ≤ X * (Nat.clog 2 (36 * X) + 2)^2 := Nat.mul_le_mul_left X h₂
      _ ≤ 2400 * (36 * X) * (Nat.clog 2 (36 * X) + 2)^2 :=
        Nat.mul_le_mul_right _ (by omega)
  omega

/-- The residues of `y` modulo every list entry by the product tree and the
divisions of `FermatRec` and `Reciprocal`, at the rate `Newton.rate Fermat.rate`. -/
theorem Batch.remainders_fermat (l : List ℕ) (h : ∀ q ∈ l, 0 < q) (y : ℕ) :
    let D := Newton.rate Fermat.rate
    (Batch.remaindersRun Fermat.multiplier Fermat.divider l y).1 = l.map (y % ·) ∧
    (Batch.remaindersRun Fermat.multiplier Fermat.divider l y).2 ≤
      D (Batch.bits y + ((l.map Batch.bits).sum + 1)) +
        3 * Nat.clog 2 l.length * D (2 * ((l.map Batch.bits).sum + 1)) := by
  obtain ⟨h₁, h₂⟩ := Batch.remaindersRun_spec (Newton.le_rate Fermat.rate_spec)
    Fermat.multiplier Fermat.divider l h y
  obtain ⟨h₃, h₄⟩ := Batch.remainders_spec (Newton.rate_spec Fermat.rate_spec) l h y
  exact ⟨h₁.trans h₃, h₂.trans h₄⟩

/-- The tree screen with its layout, run by the recursion of `FermatRec` and
Newton division on it. -/
def PrimeTable.fermatTree : PrimeTable.Screening :=
  PrimeTable.laidTreeRun Fermat.multiplier Fermat.divider (Newton.le_rate Fermat.rate_spec)
    (Newton.rate_spec Fermat.rate_spec)

/-- The implemented screen returns the sorted primes avoiding `D`. Beyond
the marking allowance its products, divisions, traffic, addresses and
control stay within `(8C+43) D(X)` cells with `D = Newton.rate Fermat.rate`. -/
theorem PrimeTable.fermat_spec (D k : ℕ) :
    let N := PrimeTable.limitFor D k
    let X := Batch.bits D + 2 * PrimeTable.tableBits N
    (PrimeTable.fermatTree.run D k).1 = primes D k ∧
    (PrimeTable.fermatTree.run D k).2 ≤ PrimeTable.searchColumns N +
      (8 * Nat.clog 2 (N+1) + 43) * Newton.rate Fermat.rate X := by
  intro N X
  obtain ⟨h₁, h₂⟩ := PrimeTable.fermatTree.spec D k
  exact ⟨h₁, h₂.trans (Nat.add_le_add_left (PrimeTable.laid_rate
    (Newton.rate_spec Fermat.rate_spec) Fermat.quasi_le D N) _)⟩

end DyadicRank
