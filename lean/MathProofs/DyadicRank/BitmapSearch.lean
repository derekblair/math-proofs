import MathProofs.DyadicRank.PoolClaim

/-! First fit in a bank with an occupancy bit per slot. The cursor
reads each tested bit once. A rejected end rules out every later base,
even when the full sum carries out of the port. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap
open Arena (Word narrow narrow_ok)
open Cache.Slots.Deferred (advance advance_spec before before_spec)
variable {D : ℕ}

def Hole (a : Array Bool) (k b : ℕ) : Prop :=
  b+k ≤ a.size ∧ ∀ j, b ≤ j → j < b+k → a[j]? = some false

structure Probe (D : ℕ) where
  ok : Bool
  base : Word D
  reads : ℕ

def scan (a : Array Bool) (k : Word D) : ℕ → Word D → Word D → Probe D
  | 0, b, _ => ⟨false,b,0⟩
  | fuel+1, b, i =>
    let r := Pool.bump b k (narrow D a.size)
    if r.1 then
      if (before i r.2.1).1 then
        let j := (advance D i.val 1).1
        let t := scan a k fuel (if a[i.val]? = some false then b else j) j
        {t with reads := t.reads+1}
      else ⟨true,b,0⟩
    else ⟨false,b,0⟩

def search (a : Array Bool) (k : Word D) :=
  scan a k (a.size+1) (narrow D 0) (narrow D 0)

structure Report (a : Array Bool) (k i : ℕ) (r : Probe D) : Prop where
  bound : i+r.reads ≤ a.size
  hit : r.ok = true → Hole a k r.base.val ∧ i+r.reads = r.base.val+k
  least : ∀ j, Hole a k j → r.ok = true ∧ r.base.val ≤ j

private structure Trail (a : Array Bool) (k b i : ℕ) : Prop where
  lo : b ≤ i
  hi : i ≤ b+k
  clear : ∀ j, b ≤ j → j < i → a[j]? = some false
  pending : ∀ j, Hole a k j → b ≤ j

private theorem step {a : Array Bool} {k : ℕ} {b i j : Word D}
    (h : Trail a k b.val i.val) (hi : i.val < b.val+k) (hj : j.val = i.val+1) :
    Trail a k (if a[i.val]? = some false then b else j).val j.val := by
  have hl := h.lo
  by_cases he : a[i.val]? = some false
  · rw [ite_eq_left he]
    refine ⟨by omega,by omega,?_,h.pending⟩
    intro t ht hu
    by_cases e : t = i.val
    · rw [e]; exact he
    exact h.clear t ht (by omega)
  · rw [ite_eq_right he]
    refine ⟨le_rfl,by omega,fun _ _ _ => by omega,?_⟩
    intro t ht
    have hp := h.pending t ht
    by_contra hn
    exact he (ht.2 i.val (by omega) (by omega))

private theorem back {a : Array Bool} {k i j : ℕ} {r : Probe D}
    (h : Report a k j r) (hj : j = i+1) :
    Report a k i {r with reads := r.reads+1} := by
  have e : i+(r.reads+1) = j+r.reads := by omega
  exact ⟨e.trans_le h.bound,fun hv => ⟨(h.hit hv).1,e.trans (h.hit hv).2⟩,h.least⟩

private theorem scan_spec (a : Array Bool) (k : Word D) (ha : a.size < 2^D)
    (fuel : ℕ) (b i : Word D) (h : Trail a k.val b.val i.val)
    (hi : i.val ≤ a.size) (hf : a.size < i.val+fuel) :
    Report a k.val i.val (scan a k fuel b i) := by
  induction fuel generalizing b i with
  | zero => omega
  | succ fuel ih =>
    obtain ⟨ht,he,_⟩ := Pool.bump_spec b k (narrow D a.size)
    rw [narrow_ok _ _ ha] at ht he
    simp only [scan,ht,before_spec,decide_eq_true_eq]
    by_cases hr : b.val+k.val ≤ a.size
    · rw [ite_eq_left hr,he hr]
      by_cases hc : i.val < b.val+k.val
      · rw [ite_eq_left hc]
        let j := (advance D i.val 1).1
        have hj : j.val = i.val+1 := (advance_spec (L := D) (x := i.val) (y := 1) (by omega)).2
        exact back (ih _ j (step h hc hj) (by omega) (by omega)) hj
      · rw [ite_eq_right hc]
        have eq := le_antisymm h.hi (le_of_not_gt hc)
        rw [eq] at h
        exact ⟨hi,fun _ => ⟨⟨hr,h.clear⟩,eq⟩,fun t ht' => ⟨rfl,h.pending t ht'⟩⟩
    · rw [ite_eq_right hr]
      refine ⟨hi,by simp,?_⟩
      intro t ht'
      exact (hr ((Nat.add_le_add_right (h.pending t ht') _).trans ht'.1)).elim

theorem search_spec (a : Array Bool) (k : Word D) (ha : a.size < 2^D) :
    Report a k.val 0 (search a k) := by
  have hz : (narrow D 0).val = 0 := narrow_ok _ _ (by positivity)
  have h : Trail a k.val 0 0 :=
    ⟨le_rfl,Nat.zero_le _,fun _ _ h => (Nat.not_lt_zero _ h).elim,fun _ _ => Nat.zero_le _⟩
  have hs := scan_spec a k ha (a.size+1) (narrow D 0) (narrow D 0)
    (by rw [hz]; exact h) (by omega) (by omega)
  rw [hz] at hs
  exact hs

theorem search_iff (a : Array Bool) (k : Word D) (ha : a.size < 2^D) :
    (search a k).ok = true ↔ ∃ b, Hole a k.val b := by
  have h := search_spec a k ha
  exact ⟨fun hv => ⟨_,(h.hit hv).1⟩,fun ⟨b,hb⟩ => (h.least b hb).1⟩

end DyadicRank.Sieve.Pinned.Discovery.Bitmap
