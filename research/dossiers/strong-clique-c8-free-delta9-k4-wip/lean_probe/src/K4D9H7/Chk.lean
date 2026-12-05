module

public import K4D9A.Defs
public import K4D10W.Defs
public import K4D9Q.Defs

/-!
K4D9H7.Chk — the (7,0) box-splitting checker at Δ = 9 (Architecture B, DESIGN_REST_NEON §6.3; native, Neon review pending).
For a labelled 7-vertex non-edge graph `g` (row masks, `K4D9Q.adjR`), `bF g` is the non-edge indicator (`bF g i i = 1`).
A tree `NT` splits the box `lo ≤ n ≤ hi` (after the exact propagation of `Σ n ≥ need`) and closes every leaf by an
infeasible box or by a witness `Wt` of `W70Closes` / one of the `Cl9A` closers holding at the lower bounds.
`abs_of_chk`: a checked tree for `g` contradicts `n ≤ capV`, `22 + |F| ≤ Σ n`, `W70Closes`, `Cl9A`.
-/

@[expose] public section
namespace K4D9H7
open K4D9A K4D10W KGen

def bF (g : List Nat) (i j : Fin 7) : ℕ := if i = j then 1 else if K4D9Q.adjR g i.val j.val then 1 else 0

def sum7 (l : List Nat) : Nat := l.getD 0 0 + l.getD 1 0 + l.getD 2 0 + l.getD 3 0 + l.getD 4 0 + l.getD 5 0 + l.getD 6 0

/-- `22 + |F|` -/
def needF (g : List Nat) : Nat := 22 + (bF g 0 1 + bF g 0 2 + bF g 0 3 + bF g 0 4 + bF g 0 5 + bF g 0 6 + bF g 1 2 +
  bF g 1 3 + bF g 1 4 + bF g 1 5 + bF g 1 6 + bF g 2 3 + bF g 2 4 + bF g 2 5 + bF g 2 6 + bF g 3 4 + bF g 3 5 + bF g 3 6 +
  bF g 4 5 + bF g 4 6 + bF g 5 6)

def capL (g : List Nat) : List Nat := (List.finRange 7).map (capV (bF g))

/-- exact lower-bound propagation of `nd ≤ Σ n` inside the box `n ≤ hi` -/
def prop (nd : Nat) (lo hi : List Nat) : List Nat :=
  (List.range 7).map fun i => max (lo.getD i 0) (nd - (sum7 hi - hi.getD i 0))

def nxt {L : Nat} (i : Fin L) : Fin L := ⟨(i.val + 1) % L, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.2)⟩

/-- position `e` of a cycle of length `L` -/
def fm {L : Nat} (h : 0 < L) (e : Nat) : Fin L := ⟨e % L, Nat.mod_lt _ h⟩

inductive Wt where
  | cyc (cl : List (Fin 7)) (el : List Nat)
  | k13p (u0 x y z v : Fin 7) (rx ry rz : Nat)
  | p3w (v a c d : Fin 7) (ra rc rd : Nat)
  | p50 (v x y p1 p2 p3 : Fin 7)
  | p51e (v x y p q : Fin 7) (r : Nat)
  | p51m (v x y p q : Fin 7) (r : Nat)
  | p52 (v x y p : Fin 7) (r1 r2 : Nat)
  | p54 (v x y p1 p2 p3 q1 q2 : Fin 7)
  | p4e (v1 v2 a1 a2 q1 q2 : Fin 7)

/-- the witness holds for `b` at the lower bounds `m` -/
def WOK (b : Fin 7 → Fin 7 → ℕ) (m : Fin 7 → ℕ) : Wt → Prop
  | .cyc cl el => ∃ h : 0 < cl.length, 3 ≤ cl.length ∧ cl.Nodup ∧ (el.map (fm h)).Nodup ∧
      cl.length + (el.map (fm h)).length = 8 ∧
      (∀ i : Fin cl.length, i ∈ el.map (fm h) ↔ b (cl.get i) (cl.get (nxt i)) = 1) ∧
      ∀ t : Fin (el.map (fm h)).length, t.val + 3 ≤ m (cl.get ((el.map (fm h)).get t)) ∧
        t.val + 3 ≤ m (cl.get (nxt ((el.map (fm h)).get t)))
  | .k13p u0 x y z v rx ry rz => [v, u0, x, y, z].Nodup ∧ b u0 x = 0 ∧ b u0 y = 0 ∧ b u0 z = 0 ∧ b v x = 1 ∧ b v y = 1 ∧
      b v z = 1 ∧ rx + 2 ≤ m x ∧ rx + 2 ≤ m v ∧ ry + 2 ≤ m y ∧ ry + 2 ≤ m v ∧ rz + 2 ≤ m z ∧ rz + 2 ≤ m v ∧ 3 ≤ rx ∧
      3 ≤ ry ∧ 3 ≤ rz ∧ capV b v < rx + ry + rz
  | .p3w v a c d ra rc rd => [v, a, c, d].Nodup ∧ b v a = 1 ∧ b v c = 1 ∧ b v d = 1 ∧ ra + 2 ≤ m a ∧ ra + 2 ≤ m v ∧
      rc + 2 ≤ m c ∧ rc + 2 ≤ m v ∧ rd + 2 ≤ m d ∧ rd + 2 ≤ m v ∧ 4 ≤ ra ∧ 3 ≤ rc ∧ 3 ≤ rd ∧ (4 ≤ rc ∨ 4 ≤ rd) ∧
      capV b v < ra + rc ∧ capV b v < ra + rd
  | .p50 v x y p1 p2 p3 => [v, x, p1, p2, p3, y].Nodup ∧ b v x = 1 ∧ b v y = 1 ∧ b x p1 = 0 ∧ b p1 p2 = 0 ∧ b p2 p3 = 0 ∧
      b p3 y = 0 ∧ 3 ≤ m v ∧ 3 ≤ m x ∧ 3 ≤ m y
  | .p51e v x y p q r => [v, x, p, q, y].Nodup ∧ b v x = 1 ∧ b v y = 1 ∧ b x p = 1 ∧ b p q = 0 ∧ b q y = 0 ∧
      r + 2 ≤ m x ∧ r + 2 ≤ m p ∧ 4 ≤ r ∧ 3 ≤ m v ∧ 3 ≤ m x ∧ 3 ≤ m y
  | .p51m v x y p q r => [v, x, p, q, y].Nodup ∧ b v x = 1 ∧ b v y = 1 ∧ b x p = 0 ∧ b p q = 1 ∧ b q y = 0 ∧
      r + 2 ≤ m p ∧ r + 2 ≤ m q ∧ 4 ≤ r ∧ 3 ≤ m v ∧ 3 ≤ m x ∧ 3 ≤ m y
  | .p52 v x y p r1 r2 => [v, x, p, y].Nodup ∧ b v x = 1 ∧ b v y = 1 ∧ b x p = 1 ∧ b p y = 1 ∧ r1 + 2 ≤ m x ∧
      r1 + 2 ≤ m p ∧ r2 + 2 ≤ m p ∧ r2 + 2 ≤ m y ∧ 4 ≤ r1 ∧ 5 ≤ r2 ∧ 3 ≤ m v ∧ 3 ≤ m x ∧ 3 ≤ m y
  | .p54 v x y p1 p2 p3 q1 q2 => [v, x, p1, p2, p3, y].Nodup ∧ [v, x, q1, q2, y].Nodup ∧ b v x = 1 ∧ b v y = 1 ∧
      b x p1 = 0 ∧ b p1 p2 = 0 ∧ b p2 p3 = 0 ∧ b p3 y = 0 ∧ b x q1 = 0 ∧ b q1 q2 = 0 ∧ b q2 y = 0 ∧ 2 ≤ m v ∧ 2 ≤ m x ∧
      3 ≤ m y
  | .p4e v1 v2 a1 a2 q1 q2 => [v1, v2, a1, q1, q2, a2].Nodup ∧ b v1 v2 = 0 ∧ b a1 a2 = 0 ∧ b v1 a1 = 1 ∧ b v2 a2 = 1 ∧
      b a1 q1 = 0 ∧ b q1 q2 = 0 ∧ b q2 a2 = 0 ∧ 3 ≤ m v1 ∧ 3 ≤ m v2 ∧ 3 ≤ m a1 ∧ 3 ≤ m a2 ∧
      (4 ≤ m v1 ∨ 4 ≤ m v2 ∨ 4 ≤ m a1 ∨ 4 ≤ m a2)

instance (b : Fin 7 → Fin 7 → ℕ) (m : Fin 7 → ℕ) (w : Wt) : Decidable (WOK b m w) := by
  cases w <;> unfold WOK <;> infer_instance

inductive NT where
  | infeas
  | split (u : Fin 7) (c : Nat) (l r : NT)
  | leaf (w : Wt)

def chk (g : List Nat) (nd : Nat) : List Nat → List Nat → NT → Bool
  | lo, hi, .infeas => decide (sum7 hi < nd) ||
      (List.finRange 7).any fun i => decide (hi.getD i.val 0 < (prop nd lo hi).getD i.val 0)
  | lo, hi, .split u c l r => chk g nd (prop nd lo hi) (hi.set u.val (c - 1)) l &&
      chk g nd ((prop nd lo hi).set u.val c) hi r
  | lo, hi, .leaf w => decide (WOK (bF g) (fun v => (prop nd lo hi).getD v.val 0) w)

/-! ### soundness -/

section
variable {b : Fin 7 → Fin 7 → ℕ} {n m : Fin 7 → ℕ}

theorem wok_sound (hC : W70Closes b n) (hA : Cl9A b n) (hm : ∀ i, m i ≤ n i) (w : Wt) (h : WOK b m w) : False := by
  cases w with
  | cyc cl el =>
    obtain ⟨hp, hL, hnd, hend, hlen, hmem, hth⟩ := h
    refine hC cl.length hL cl.get (List.nodup_iff_injective_get.mp hnd) _ hend hlen (fun i => hmem i) ?_
    intro t ht
    obtain ⟨h1, h2⟩ := hth ⟨t, ht⟩
    exact ⟨h1.trans (hm _), h2.trans (hm _)⟩
  | k13p u0 x y z v rx ry rz =>
    obtain ⟨hnd, e1, e2, e3, f1, f2, f3, a1, a2, a3, a4, a5, a6, r1, r2, r3, hc⟩ := h
    exact hA.k13p u0 x y z v hnd e1 e2 e3 f1 f2 f3 rx ry rz (a1.trans (hm _)) (a2.trans (hm _)) (a3.trans (hm _))
      (a4.trans (hm _)) (a5.trans (hm _)) (a6.trans (hm _)) r1 r2 r3 hc
  | p3w v a c d ra rc rd =>
    obtain ⟨hnd, f1, f2, f3, a1, a2, a3, a4, a5, a6, r1, r2, r3, r4, hc1, hc2⟩ := h
    exact hA.p3w v a c d hnd f1 f2 f3 ra rc rd (a1.trans (hm _)) (a2.trans (hm _)) (a3.trans (hm _))
      (a4.trans (hm _)) (a5.trans (hm _)) (a6.trans (hm _)) r1 r2 r3 r4 hc1 hc2
  | p50 v x y p1 p2 p3 =>
    obtain ⟨hnd, f1, f2, e1, e2, e3, e4, a1, a2, a3⟩ := h
    exact hA.p50 v x y p1 p2 p3 hnd f1 f2 e1 e2 e3 e4 (a1.trans (hm _)) (a2.trans (hm _)) (a3.trans (hm _))
  | p51e v x y p q r =>
    obtain ⟨hnd, f1, f2, f3, e1, e2, a1, a2, r4, a3, a4, a5⟩ := h
    exact hA.p51e v x y p q hnd f1 f2 f3 e1 e2 r (a1.trans (hm _)) (a2.trans (hm _)) r4 (a3.trans (hm _))
      (a4.trans (hm _)) (a5.trans (hm _))
  | p51m v x y p q r =>
    obtain ⟨hnd, f1, f2, e1, f3, e2, a1, a2, r4, a3, a4, a5⟩ := h
    exact hA.p51m v x y p q hnd f1 f2 e1 f3 e2 r (a1.trans (hm _)) (a2.trans (hm _)) r4 (a3.trans (hm _))
      (a4.trans (hm _)) (a5.trans (hm _))
  | p52 v x y p r1 r2 =>
    obtain ⟨hnd, f1, f2, f3, f4, a1, a2, a3, a4, q1, q2, a5, a6, a7⟩ := h
    exact hA.p52 v x y p hnd f1 f2 f3 f4 r1 r2 (a1.trans (hm _)) (a2.trans (hm _)) (a3.trans (hm _))
      (a4.trans (hm _)) q1 q2 (a5.trans (hm _)) (a6.trans (hm _)) (a7.trans (hm _))
  | p54 v x y p1 p2 p3 q1 q2 =>
    obtain ⟨hnd, hnd', f1, f2, e1, e2, e3, e4, e5, e6, e7, a1, a2, a3⟩ := h
    exact hA.p54 v x y p1 p2 p3 q1 q2 hnd hnd' f1 f2 e1 e2 e3 e4 e5 e6 e7 (a1.trans (hm _)) (a2.trans (hm _))
      (a3.trans (hm _))
  | p4e v1 v2 a1 a2 q1 q2 =>
    obtain ⟨hnd, e1, e2, f1, f2, e3, e4, e5, c1, c2, c3, c4, c5⟩ := h
    have c5' : 4 ≤ n v1 ∨ 4 ≤ n v2 ∨ 4 ≤ n a1 ∨ 4 ≤ n a2 := by
      rcases c5 with c | c | c | c
      · exact Or.inl (c.trans (hm _))
      · exact Or.inr (Or.inl (c.trans (hm _)))
      · exact Or.inr (Or.inr (Or.inl (c.trans (hm _))))
      · exact Or.inr (Or.inr (Or.inr (c.trans (hm _))))
    exact hA.p4e v1 v2 a1 a2 q1 q2 hnd e1 e2 f1 f2 e3 e4 e5 (c1.trans (hm _)) (c2.trans (hm _)) (c3.trans (hm _))
      (c4.trans (hm _)) c5'
end

theorem getD_map_range (f : Nat → Nat) (i : Nat) (hi : i < 7) : ((List.range 7).map f).getD i 0 = f i := by
  simp [List.getD_eq_getElem?_getD, hi]

theorem getD_set (l : List Nat) (u x i : Nat) :
    (l.set u x).getD i 0 = if u = i ∧ u < l.length then x else l.getD i 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set]
  by_cases h : u = i
  · subst h; by_cases h' : u < l.length <;> simp [h']
  · simp [h]

section
variable (n : Fin 7 → ℕ)

/-- the sum of `n` -/
def sn : ℕ := n 0 + n 1 + n 2 + n 3 + n 4 + n 5 + n 6

theorem prop_le (nd : Nat) (lo hi : List Nat) (hlo : ∀ i : Fin 7, lo.getD i.val 0 ≤ n i)
    (hhi : ∀ i : Fin 7, n i ≤ hi.getD i.val 0) (hs : nd ≤ sn n) : ∀ i : Fin 7, (prop nd lo hi).getD i.val 0 ≤ n i := by
  intro i
  unfold prop
  rw [getD_map_range _ _ i.2]
  refine max_le (hlo i) ?_
  have h0 := hhi 0; have h1 := hhi 1; have h2 := hhi 2; have h3 := hhi 3; have h4 := hhi 4; have h5 := hhi 5
  have h6 := hhi 6
  unfold sum7; unfold sn at hs
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two] at h0 h1 h2
  change n 3 ≤ hi.getD 3 0 at h3; change n 4 ≤ hi.getD 4 0 at h4; change n 5 ≤ hi.getD 5 0 at h5
  change n 6 ≤ hi.getD 6 0 at h6
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] at * <;> omega

theorem chk_sound (g : List Nat) (nd : Nat) (hC : W70Closes (bF g) n) (hA : Cl9A (bF g) n) (hs : nd ≤ sn n) :
    ∀ (t : NT) (lo hi : List Nat), chk g nd lo hi t = true → (∀ i : Fin 7, lo.getD i.val 0 ≤ n i) →
      (∀ i : Fin 7, n i ≤ hi.getD i.val 0) → False := by
  intro t
  induction t with
  | infeas =>
    intro lo hi h hlo hhi
    have hp := prop_le n nd lo hi hlo hhi hs
    simp only [chk, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, List.mem_finRange, true_and] at h
    rcases h with h | ⟨i, hi⟩
    · have h0 := hhi 0; have h1 := hhi 1; have h2 := hhi 2; have h3 := hhi 3; have h4 := hhi 4; have h5 := hhi 5
      have h6 := hhi 6
      unfold sum7 at h; unfold sn at hs
      change n 0 ≤ hi.getD 0 0 at h0; change n 1 ≤ hi.getD 1 0 at h1; change n 2 ≤ hi.getD 2 0 at h2
      change n 3 ≤ hi.getD 3 0 at h3; change n 4 ≤ hi.getD 4 0 at h4; change n 5 ≤ hi.getD 5 0 at h5
      change n 6 ≤ hi.getD 6 0 at h6
      omega
    · have := hp i; have := hhi i; omega
  | split u c l r ihl ihr =>
    intro lo hi h hlo hhi
    have hp := prop_le n nd lo hi hlo hhi hs
    simp only [chk, Bool.and_eq_true] at h
    by_cases hc : n u < c
    · refine ihl _ _ h.1 hp fun i => ?_
      rw [getD_set]
      split_ifs with he
      · obtain ⟨he, -⟩ := he
        have : i = u := Fin.ext he.symm
        subst this; omega
      · exact hhi i
    · refine ihr _ _ h.2 (fun i => ?_) hhi
      rw [getD_set]
      split_ifs with he
      · obtain ⟨he, -⟩ := he
        have : i = u := Fin.ext he.symm
        subst this; omega
      · exact hp i
  | leaf w =>
    intro lo hi h hlo hhi
    simp only [chk, decide_eq_true_eq] at h
    exact wok_sound hC hA (prop_le n nd lo hi hlo hhi hs) w h

theorem capL_getD (g : List Nat) (i : Fin 7) : (capL g).getD i.val 0 = capV (bF g) i := by
  simp [capL, List.getD_eq_getElem?_getD]

/-- **abstract (7,0) closure for one class** -/
theorem abs_of_chk (g : List Nat) (t : NT) (h : chk g (needF g) (List.replicate 7 0) (capL g) t = true)
    (hC : W70Closes (bF g) n) (hA : Cl9A (bF g) n) (hcap : ∀ i, n i ≤ capV (bF g) i) (hs : needF g ≤ sn n) : False :=
  chk_sound n g _ hC hA hs t _ _ h (fun i => by fin_cases i <;> simp)
    (fun i => (capL_getD g i).symm ▸ hcap i)
end

end K4D9H7
end
