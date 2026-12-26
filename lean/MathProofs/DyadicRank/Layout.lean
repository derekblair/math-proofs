import MathProofs.DyadicRank.Contraction

/-! The fixed order is split at floor(n/2), with both orientations charged.
The domain of a vertex order is exactly the type of host vertices. -/
noncomputable section
namespace DyadicRank
open Finset

variable {V : Type} [DecidableEq V]

def left (vs : List V) := vs.take (vs.length / 2)
def right (vs : List V) := vs.drop (vs.length / 2)

omit [DecidableEq V] in
theorem join (vs : List V) : left vs ++ right vs = vs := List.take_append_drop _ _

theorem shores {vs : List V} (h : vs.Nodup) :
    (left vs).Nodup ∧ (right vs).Nodup ∧ Disjoint (left vs).toFinset (right vs).toFinset := by
  rw [List.disjoint_toFinset_iff_disjoint, ← List.nodup_append', join]
  exact h

def fold (D : V → ℚ) (C : Finset V → Finset V → ℚ) : ℕ → List V → ℚ
  | 0, vs => ∑ x ∈ vs.toFinset, D x
  | d + 1, vs =>
    if vs.length ≤ 1 then ∑ x ∈ vs.toFinset, D x else
    let l := left vs
    let r := right vs
    fold D C d l + fold D C d r + C l.toFinset r.toFinset + C r.toFinset l.toFinset

def rect {K : Type} [AddCommMonoid K] (F : V → V → K) (s t : Finset V) := ∑ x ∈ s, ∑ y ∈ t, F x y

private theorem leaf (F : V → V → ℚ) (vs : List V) (h : vs.length ≤ 1) :
    (∑ x ∈ vs.toFinset, F x x) = rect F vs.toFinset vs.toFinset := by
  apply sum_congr rfl
  intro x hx
  symm
  refine sum_eq_single_of_mem x hx ?_
  intro y hy hne
  exact (hne (card_le_one.mp (vs.toFinset_card_le.trans h) y hy x hx)).elim

theorem fold_eq (F : V → V → ℚ) (C : Finset V → Finset V → ℚ)
    (hc : ∀ s t, Disjoint s t → C s t = rect F s t)
    (d : ℕ) (vs : List V) (h : vs.Nodup) (hd : vs.length ≤ 2 ^ d) :
    fold (fun x => F x x) C d vs = rect F vs.toFinset vs.toFinset := by
  induction d generalizing vs with
  | zero => exact leaf F vs (by simpa using hd)
  | succ d ih =>
    rw [fold]
    split
    · exact leaf F vs (by assumption)
    obtain ⟨hl, hr, hj⟩ := shores h
    rw [pow_succ] at hd
    have h₁ : (left vs).length ≤ 2 ^ d := by simp only [left, List.length_take]; omega
    have h₂ : (right vs).length ≤ 2 ^ d := by simp only [right, List.length_drop]; omega
    have hu : vs.toFinset = (left vs).toFinset ∪ (right vs).toFinset := by
      rw [← List.toFinset_append, join]
    dsimp only
    rw [ih _ hl h₁, ih _ hr h₂, hc _ _ hj, hc _ _ hj.symm, hu]
    simp only [rect, sum_union hj, sum_add_distrib]
    ring

variable [Fintype V]

def depth (o : Order V) := Nat.clog 2 o.vertices.length

/-- Bound every directed sibling block of this matrix, at every split. -/
def bounded (A : Mat V) (r : ℕ) : ℕ → List V → Prop
  | 0, _ => True
  | d + 1, vs => 1 < vs.length →
    (cut A (left vs).toFinset (right vs).toFinset).rank ≤ r ∧
    (cut A (right vs).toFinset (left vs).toFinset).rank ≤ r ∧
    bounded A r d (left vs) ∧ bounded A r d (right vs)

theorem bounded_mono {A : Mat V} {r q d : ℕ} {vs : List V}
    (h : bounded A r d vs) (hle : r ≤ q) : bounded A q d vs := by
  induction d generalizing vs with
  | zero => trivial
  | succ d ih =>
    intro hs
    obtain ⟨ha, hb, hl, hr⟩ := h hs
    exact ⟨ha.trans hle, hb.trans hle, ih hl, ih hr⟩

private theorem lift_subtree (A B : Mat V) (f : ℕ → ℕ) (hf : Monotone f)
    (ho : ∀ s, outgoing B s ≤ f (outgoing A s)) (r d : ℕ)
    (vs : List V) (hn : vs.Nodup) (h : bounded A r d vs) :
    bounded B (f (d * r + outgoing A vs.toFinset)) d vs := by
  induction d generalizing vs with
  | zero => trivial
  | succ d ih =>
    intro hs
    obtain ⟨ha, hb, hl, hr⟩ := h hs
    obtain ⟨hL, hR, hj⟩ := shores hn
    have hu : (left vs).toFinset ∪ (right vs).toFinset = vs.toFinset := by
      rw [← List.toFinset_append, join]
    have e := outgoing_child A hj
    have f := outgoing_child A hj.symm
    rw [hu] at e
    rw [union_comm, hu] at f
    rw [Nat.succ_mul d r]
    refine ⟨(rank_sibling B hj).trans ((ho _).trans
              (hf (by omega))),
            (rank_sibling B hj.symm).trans ((ho _).trans
              (hf (by omega))),
            bounded_mono (ih _ hL hl) (hf (by omega)),
            bounded_mono (ih _ hR hr) (hf (by omega))⟩

/-- Lift any monotone bound on outgoing ranks to all sibling cuts. -/
theorem lift_width (A B : Mat V) (f : ℕ → ℕ) (hf : Monotone f)
    (ho : ∀ s, outgoing B s ≤ f (outgoing A s)) (o : Order V) (r : ℕ)
    (h : bounded A r (depth o) o.vertices) :
    bounded B (f (depth o * r)) (depth o) o.vertices := by
  have he : outgoing A o.vertices.toFinset = 0 := by
    rw [o.covers]
    simp [outgoing, cut, mask]
  simpa only [he, add_zero] using lift_subtree A B f hf ho r (depth o) o.vertices o.nodup h

theorem path_width (A : Mat V) (ws : List (V → ℚ)) (o : Order V) (r : ℕ)
    (h : bounded A r (depth o) o.vertices) :
    bounded (path A ws) ((ws.length + 1) * (depth o * r)) (depth o) o.vertices :=
  lift_width A _ (fun t => (ws.length + 1) * t)
    (fun _ _ => Nat.mul_le_mul_left _) (outgoing_path A ws) o r h

/-- Include or exclude equal endpoints at the leaves. -/
def dyadic (o : Order V) (diag : Bool) (ms : List (Mat V)) (u v : V → ℚ) : ℚ :=
  fold (fun x => if diag then u x * v x * entries ms x x else 0)
    (fun s t => balanced o ms s t u v) (depth o) o.vertices

theorem dyadic_eq (o : Order V) (diag : Bool) (ms : List (Mat V)) (u v : V → ℚ) :
    dyadic o diag ms u v =
    ∑ x, ∑ y, if diag = true ∨ x ≠ y then u x * v y * entries ms x y else 0 := by
  let F := fun x y => if diag = true ∨ x ≠ y then u x * v y * entries ms x y else 0
  have hc : ∀ s t, Disjoint s t → balanced o ms s t u v = rect F s t := by
    intro s t hj
    rw [balanced_eq]
    apply sum_congr rfl
    intro x hx
    apply sum_congr rfl
    intro y hy
    exact (ite_eq_left (Or.inr (show x ≠ y from fun he => disjoint_left.mp hj hx (he ▸ hy)))).symm
  have h := fold_eq F _ hc (depth o) o.vertices o.nodup (Nat.le_pow_clog (by decide) _)
  rw [o.covers] at h
  simpa only [dyadic, rect, F, ne_eq, not_true_eq_false, or_false] using h

end DyadicRank
