import MathProofs.DyadicRank.PanelArchive

/-! Common screening and reconstruction for both panel oracles. -/
noncomputable section
namespace DyadicRank.Cache.Slots
open Arena Route Hier Sieve
variable {n p : ℕ} {N : Input n} {o : Order (Fin n)} {v : Image n}

def boards (α : ℕ) (o : Order (Fin n)) (v : Image n) :=
  capture α v.mem (depth o) o.vertices v.root

def screened (σ : PrimeTable.Screening) (o : Order (Fin n)) (M p : ℕ)
    (f : Tree (depth o) o.vertices) (u : Radix.Oracle) :=
  Radix.generate σ (max 1 (divisors (depth o) o.vertices f))
    (Nat.lt_of_succ_le (le_max_left _ _)) (WordSieve.bits n M p)
    (WordSieve.wide n M p) (WordSieve.bound n M p) u

open WordSieve in
theorem screened_width (α : ℕ) (e : Ready o N v) (M p q : ℕ)
    (hq : q ∈ moduli (divisors (depth o) o.vertices (boards α o v)) (bound n M p)) :
    Nat.clog 2 q ≤ WordSieve.bits n M p := by
  let D := divisors (depth o) o.vertices (boards α o v)
  have hD : Nat.clog 2 D ≤ Route.height n * Sparse.perRow (Fin n) * n := by
    simpa only [Arena.length_eq,Arena.depth_eq] using! (capture_bounds α e.tree).2
  have ht := Nat.succ_le_succ (Nat.add_le_add (rounds_le n M p) hD)
  have h := prime_bound D (Nat.clog 2 (2*bound n M p+1)) q hq
  exact Nat.clog_mono_right 2 (h.trans (Nat.mul_le_mul (Nat.mul_le_mul_left 8 ht)
    (Nat.succ_le_succ (Nat.clog_mono_right 2 ht))))

open WordSieve in
theorem screened_priced (σ : PrimeTable.Screening) (α : ℕ) (e : Ready o N v)
    (M p : ℕ) (u : Radix.Oracle) (z : ℤ) (c : ℕ → ℕ) (hz : |z| ≤ (bound n M p : ℤ))
    (hu : ∀ q (hp : Nat.Prime q), q.Coprime (divisors (depth o) o.vertices (boards α o v)) →
      Nat.clog 2 q ≤ WordSieve.bits n M p → u q hp = ((z : ZMod q).val,c q)) :
    let D := divisors (depth o) o.vertices (boards α o v)
    screened σ o M p (boards α o v) u =
      (z,((moduli D (bound n M p)).map c).sum + setupColumns σ n D M p) := by
  let D := divisors (depth o) o.vertices (boards α o v)
  have hd := (capture_bounds α e.tree).1
  let B := bound n M p
  let b := WordSieve.bits n M p
  let qs := moduli D B
  obtain ⟨hl,_,hp,_⟩ := moduli_spec D B hd
  have hw (q : ℕ) (hq : q ∈ qs) : Nat.clog 2 q ≤ b := screened_width α e M p q hq
  have hq (q : ℕ) (h : q ∈ qs) : q ≤ 2^b :=
    (Nat.le_pow_clog (by decide) _).trans (Nat.pow_le_pow_right (by decide) (hw q h))
  have hk : qs.prod < 2^wide n M p := by
    have hh : qs.length ≤ rounds n M p := hl.trans_le (rounds_le n M p)
    have ht := (Radix.product_fits _ _ hq).trans (Nat.pow_le_pow_right (by decide : 0 < 2)
      (Nat.mul_le_mul_left _ hh))
    change qs.prod < 2^(b * rounds n M p + 1)
    rw [pow_succ]
    have : 0 < 2^(b * rounds n M p) := by positivity
    omega
  have hr := Radix.generate_priced σ D B b (wide n M p) c hd u z hz hq hk
    (fun q h hpr => hu q hpr (hp q h).2 (hw q h))
  have he : max 1 D = D := max_eq_right hd
  dsimp only [b,B,D] at hr he
  simp only [screened,he,hr,setupColumns,Nat.add_assoc]

open WordSieve in
theorem screened_spec (σ : PrimeTable.Screening) (α : ℕ) (e : Ready o N v)
    (M p : ℕ) (u : Radix.Oracle) (z : ℤ) (c : ℕ) (hz : |z| ≤ (bound n M p : ℤ))
    (hu : ∀ q (hp : Nat.Prime q), q.Coprime (divisors (depth o) o.vertices (boards α o v)) →
      Nat.clog 2 q ≤ WordSieve.bits n M p → u q hp = ((z : ZMod q).val,c)) :
    let D := divisors (depth o) o.vertices (boards α o v)
    screened σ o M p (boards α o v) u =
      (z,Radix.requests (bound n M p)*c + setupColumns σ n D M p) := by
  have hd : 0 < divisors (depth o) o.vertices (boards α o v) := (capture_bounds α e.tree).1
  simpa only [List.map_const',List.sum_replicate,smul_eq_mul,(moduli_spec _ (bound n M p) hd).1,
    Radix.requests] using screened_priced σ α e M p u z (fun _ => c) hz hu

open WordSieve in
theorem screened_le (σ : PrimeTable.Screening) (α : ℕ) (e : Ready o N v)
    (M p : ℕ) (u : Radix.Oracle) (z : ℤ) (c : ℕ) (hz : |z| ≤ (bound n M p : ℤ))
    (hu : ∀ q (hp : Nat.Prime q), q.Coprime (divisors (depth o) o.vertices (boards α o v)) →
      Nat.clog 2 q ≤ WordSieve.bits n M p →
      (u q hp).1 = (z : ZMod q).val ∧ (u q hp).2 ≤ c) :
    let D := divisors (depth o) o.vertices (boards α o v)
    let t := screened σ o M p (boards α o v) u
    t.1 = z ∧ t.2 ≤ Radix.requests (bound n M p)*c + setupColumns σ n D M p := by
  let D := divisors (depth o) o.vertices (boards α o v)
  let qs := moduli D (bound n M p)
  have hd : 0 < D := (capture_bounds α e.tree).1
  let cost := fun q : ℕ => if h : q.Prime then min (u q h).2 c else 0
  have hc : (qs.map cost).sum ≤ (qs.map (fun _ => c)).sum := by
    apply List.sum_le_sum
    intro q _
    dsimp only [cost]
    split
    · exact min_le_right _ _
    · exact Nat.zero_le _
  rw [List.map_const',List.sum_replicate,smul_eq_mul] at hc
  have hl : qs.length = Radix.requests (bound n M p) := (moduli_spec _ _ hd).1
  rw [hl] at hc
  dsimp only
  rw [screened_priced σ α e M p u z cost hz]
  · exact ⟨rfl,Nat.add_le_add_right hc _⟩
  intro q hp hg hw
  obtain ⟨hv,ht⟩ := hu q hp hg hw
  exact Prod.ext hv (by simp only [cost,dite_eq_left hp,min_eq_left ht])

def panelPaths (σ : PrimeTable.Screening) (α : ℕ) (o : Order (Fin n)) (v : Image n)
    (diag : Bool) (M : ℕ) (ks : List (Weights (Fin n))) (u z : Fin n → ℤ) :=
  let f := boards α o v
  screened σ o M (ks.map List.length).sum f (oracle o v f diag ks u z)

theorem panelPaths_spec (σ : PrimeTable.Screening) (α : ℕ) (e : Ready o N v)
    (diag : Bool) (M : ℕ) (ks : List (Weights (Fin n))) (u z : Fin n → ℤ)
    (hu : ∀ i, |u i| ≤ (M:ℤ)) (hz : ∀ i, |z i| ≤ (M:ℤ))
    (hk : ∀ ws ∈ ks, ∀ f ∈ ws, ∀ i, |f i| ≤ (M:ℤ)) :
    panelPaths σ α o v diag M ks u z =
      (masked diag N ks u z,setupColumns σ n (divisors (depth o) o.vertices (boards α o v))
        M (ks.map List.length).sum) := by
  have hb := masked_bound diag N ks u z M hu hz hk
  rw [Fintype.card_fin] at hb
  unfold panelPaths
  rw [screened_spec σ α e _ _ _ _ 0 hb, Nat.mul_zero, Nat.zero_add]
  intro q hp hg _
  let : Fact q.Prime := ⟨hp⟩
  have ht := count_cast (ZMod q) diag o N _ (capture_holds α e e.tree hg) 0 ks u z
  simp only [oracle,boards]
  split
  · rw [ht]
  next hn => rw [GridMoments.visit_eq (Nat.le_pow_clog (by decide) _) hn,ht]

end DyadicRank.Cache.Slots
