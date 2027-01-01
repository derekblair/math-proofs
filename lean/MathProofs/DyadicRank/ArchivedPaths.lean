import MathProofs.DyadicRank.Archive

/-! Signed parallel paths of arbitrary lengths on the same archive.
The generated primes are consumed without testing primality again.
The counter here is for generation, screening and reconstruction. -/
noncomputable section
namespace DyadicRank.Cache
open Arena Route Hier WordSieve
variable {n : ℕ} {N : Input n} {o : Order (Fin n)} {v : Image n}

def pathOracle (a : Archive o) (diag : Bool) (R : ℕ)
    (ks : List (Weights (Fin n))) (u z : Fin n → ℤ) : Radix.Oracle := fun q hp =>
  letI : Fact q.Prime := ⟨hp⟩
  let t := fieldStore a (ZMod q)
  ((count R diag (ks.map (liftPath (ZMod q))) (fun i => (u i : ZMod q))
    (fun i => (z i : ZMod q)) (depth o) o.vertices (stored o t)).val,0)

def values (v : Image n) (o : Order (Fin n)) (diag : Bool) (R : ℕ)
    (ks : List (Weights (Fin n))) (u z : Fin n → ℤ) (q : ℕ) : ZMod q :=
  if hp : q.Prime then
    letI : Fact q.Prime := ⟨hp⟩
    residue v o diag q R ks u z
  else 0

theorem pathOracle_eq (e : Ready o N v) (diag : Bool) (R : ℕ)
    (ks : List (Weights (Fin n))) (u z : Fin n → ℤ) (q : ℕ) (hp : q.Prime) :
    pathOracle (freeze o v) diag R ks u z q hp = ((values v o diag R ks u z q).val,0) := by
  let : Fact q.Prime := ⟨hp⟩
  simp only [pathOracle,fieldStore_eq e,values,dite_eq_left hp,residue]

def paths (σ : PrimeTable.Screening) (a : Archive o) (diag : Bool) (R M : ℕ)
    (ks : List (Weights (Fin n))) (u z : Fin n → ℤ) :=
  let p := (ks.map List.length).sum
  Radix.generate σ _ (positive a) (WordSieve.bits n M p) (wide n M p)
    (bound n M p) (pathOracle a diag R ks u z)

def setupColumns (σ : PrimeTable.Screening) (n D M p : ℕ) :=
  Radix.requests (bound n M p) * Radix.fee (WordSieve.bits n M p) (wide n M p) +
    wide n M p + (σ.run D (Radix.requests (bound n M p))).2

theorem paths_eq (σ : PrimeTable.Screening) (e : Ready o N v) (diag : Bool) (R M : ℕ)
    (ks : List (Weights (Fin n))) (u z : Fin n → ℤ) :
    paths σ (freeze o v) diag R M ks u z =
      (Arena.evaluate v o diag R M ks u z,setupColumns σ n (Arena.avoid v o) M
        (ks.map List.length).sum) := by
  let p := (ks.map List.length).sum
  let ps := primesFor v o M p
  let y := values v o diag R ks u z
  have hh := moduli_spec _ (bound n M p) (avoid_pos v o)
  have he (q : ℕ) (hq : q ∈ ps) : q.Prime ∧ q ≤ 2^WordSieve.bits n M p ∧ (y q).val = (y q).val :=
    ⟨(hh.2.2.1 q hq).1,(Nat.le_pow_clog (by decide) _).trans
      (Nat.pow_le_pow_right (by decide) (bits_le e M p q hq)),rfl⟩
  have hr := Radix.recover_spec (WordSieve.bits n M p) (wide n M p) (bound n M p) y
    (fun q => (y q).val) ps hh.2.1 he hh.2.2.2 (fits e M p)
  rw [paths,Radix.generate_eq σ _ _ _ _ _ _ (fun q => ((y q).val,0))
    (pathOracle_eq e diag R ks u z),divisor_spec e,Radix.output_eq]
  have hl : ps.length = Radix.requests (bound n M p) := hh.1
  simp only [Arena.evaluate,Fintype.card_fin]
  change ((Radix.recover _ _ _ _ ps).1,
    (ps.map (fun _ => (0:ℕ))).sum + (Radix.recover _ _ _ _ ps).2 + _) = _
  rw [hr,hl]
  simp only [List.map_const',List.sum_replicate,smul_zero,zero_add]
  rfl

theorem parallel (σ : PrimeTable.Screening) (o : Order (Fin n)) (N : Input n) (R M : ℕ)
    (ks : List (Weights (Fin n))) (u z : Fin n → ℤ)
    (hu : ∀ i, |u i| ≤ (M:ℤ)) (hz : ∀ i, |z i| ≤ (M:ℤ))
    (hk : ∀ ws ∈ ks, ∀ f ∈ ws, ∀ i, |f i| ≤ (M:ℤ)) :
    (paths σ (Cache.build o N) true R M ks u z).1 = Hier.total N ks u z := by
  rw [Cache.build,paths_eq σ (compiled o N).1,Arena.evaluate_eq (compiled o N).1,
      exactOn_eq _ _ _ _ _ _ _ _ hu hz hk,masked_true]

end DyadicRank.Cache
