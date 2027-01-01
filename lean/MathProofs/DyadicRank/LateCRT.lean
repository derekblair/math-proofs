import MathProofs.DyadicRank.SieveField

/-! One reconstruction per final signed answer. All leaves share the
same prime and the same integer host factors. A single word width covers
every selected prime, including primes dividing the normalization factor. -/
noncomputable section
namespace DyadicRank.WordSieve
open Sieve
variable {n : ℕ} {a : Arena.Image n} {N : Route.Input n} {o : Order (Fin n)}

def rounds (n M p : ℕ) := Hier.primeCountBound n M (2+p)
def bound (n M p : ℕ) := (n*M)^(2+p)
def bits (n M p : ℕ) :=
  Nat.clog 2 (searchLimit (rounds n M p + Route.height n * Sparse.perRow (Fin n) * n))

def primesFor (a : Arena.Image n) (o : Order (Fin n)) (M p : ℕ) :=
  moduli (Arena.avoid a o) (bound n M p)

theorem rounds_le (n M p : ℕ) : Nat.clog 2 (2*bound n M p+1) ≤ rounds n M p := by
  apply Nat.clog_le_of_le_pow
  have he : bound n M p ≤ 2^((Nat.clog 2 n + Nat.clog 2 M)*(2+p)) := by
    rw [bound,pow_mul,pow_add (2:ℕ) (Nat.clog 2 n) (Nat.clog 2 M)]
    exact Nat.pow_le_pow_left (Nat.mul_le_mul (Nat.le_pow_clog (by decide : 1 < 2) _)
      (Nat.le_pow_clog (by decide : 1 < 2) _)) _
  rw [rounds,Hier.primeCountBound,pow_add]
  have hp : 0 < 2^((Nat.clog 2 n + Nat.clog 2 M)*(2+p)) := by positivity
  omega

theorem length_le (a : Arena.Image n) (o : Order (Fin n)) (M p : ℕ) :
    (primesFor a o M p).length ≤ rounds n M p := by
  rw [primesFor,(moduli_spec _ _ (Arena.avoid_pos a o)).1]
  exact rounds_le _ _ _

theorem bits_le (e : Arena.Ready o N a) (M p q : ℕ) (hq : q ∈ primesFor a o M p) :
    Nat.clog 2 q ≤ bits n M p := by
  have hd : Nat.clog 2 (Arena.avoid a o) ≤ Route.height n * Sparse.perRow (Fin n) * n := by
    rw [Arena.avoid,Arena.exclusions_eq _ _ _ e.tree,max_eq_right (Sparse.common_pos _ _ _)]
    simpa only [Arena.length_eq,Arena.depth_eq] using Sparse.common_bits N (depth o) o.vertices
  have ht := Nat.succ_le_succ (Nat.add_le_add (rounds_le n M p) hd)
  have hl := prime_bound (Arena.avoid a o) (Nat.clog 2 (2*bound n M p+1)) q hq
  exact Nat.clog_mono_right 2 (hl.trans (Nat.mul_le_mul (Nat.mul_le_mul_left 8 ht)
    (Nat.succ_le_succ (Nat.clog_mono_right 2 ht))))

/-- Extend to arbitrary primes for the CRT interface. On every actual
call the maximum in this definition is just the common width. -/
def trial (a : Arena.Image n) (o : Order (Fin n)) (R M : ℕ)
    (u v : Weight (Fin n)) {p : ℕ} (w : Fin p → Weight (Fin n)) (q : ℕ) : ℕ × ℕ :=
  if h : q.Prime then
    letI : Fact q.Prime := ⟨h⟩
    evaluate a o (max (bits n M p) (Nat.clog 2 q)) q R M u v w
  else (0,0)

theorem trial_spec (e : Arena.Ready o N a) (R M : ℕ)
    (u v : Weight (Fin n)) {p : ℕ} (w : Fin p → Weight (Fin n))
    (hu : small M u) (hv : small M v) (hw : ∀ i, small M (w i))
    (q : ℕ) (hq : q.Prime) (hg : q.Coprime (Arena.avoid a o)) :
    trial a o R M u v w q = ((target N u v w : ZMod q).val,
      columns (max (bits n M p) (Nat.clog 2 q)) n M p) := by
  rw [trial,dite_eq_left hq]
  let : Fact q.Prime := ⟨hq⟩
  exact evaluate_spec e _ ((Nat.le_pow_clog (by decide : 1 < 2) _).trans
    (Nat.pow_le_pow_right (by decide) (le_max_right _ _))) hg R M u v w hu hv hw

def answer (a : Arena.Image n) (o : Order (Fin n)) (R M : ℕ)
    (u v : Weight (Fin n)) {p : ℕ} (w : Fin p → Weight (Fin n)) : ℤ :=
  reconstruct _ (Arena.avoid_pos a o) (bound n M p)
    (fun q => ((trial a o R M u v w q).1 : ZMod q))

theorem answer_eq (e : Arena.Ready o N a) (hn : ∀ x, x ∉ N x) (R M : ℕ)
    (u v : Weight (Fin n)) {p : ℕ} (w : Fin p → Weight (Fin n)) (hm : 1 ≤ M)
    (hu : small M u) (hv : small M v) (hw : ∀ i, small M (w i)) :
    answer a o R M u v w = labeled o N R M u v w := by
  rw [← target_eq o N R M u v w hm hu hv hw]
  have he := radius o N hn M u v w hm hu hv hw
  rw [Fintype.card_fin] at he
  apply reconstruct_exact _ _ _ _ _ he
  intro q hq hg
  let : Fact q.Prime := ⟨hq⟩
  simp only [trial_spec e R M u v w hu hv hw q hq hg,ZMod.natCast_zmod_val]

def charged (a : Arena.Image n) (o : Order (Fin n)) (R M : ℕ)
    (u v : Weight (Fin n)) {p : ℕ} (w : Fin p → Weight (Fin n)) :=
  ((primesFor a o M p).map fun q => (trial a o R M u v w q).2).sum

theorem charged_eq (e : Arena.Ready o N a) (R M : ℕ)
    (u v : Weight (Fin n)) {p : ℕ} (w : Fin p → Weight (Fin n))
    (hu : small M u) (hv : small M v) (hw : ∀ i, small M (w i)) :
    charged a o R M u v w = (primesFor a o M p).length * columns (bits n M p) n M p := by
  have he : ((primesFor a o M p).map fun q => (trial a o R M u v w q).2) =
      (primesFor a o M p).map (fun _ => columns (bits n M p) n M p) := by
    apply List.map_congr_left
    intro q hq
    obtain ⟨hp,hg⟩ := (moduli_spec _ _ (Arena.avoid_pos a o)).2.2.1 q hq
    rw [trial_spec e R M u v w hu hv hw q hp hg,max_eq_left (bits_le e _ _ _ hq)]
  rw [charged,he,List.map_const',List.sum_replicate,smul_eq_mul]

end DyadicRank.WordSieve
