import MathProofs.TomarPencil.GridView

/-! Transport one color family to the numbered grid. An exceptional zero
of deficit one in this packet occupies a pair of positions. The pair is
unavailable as a link, whatever the other endpoints are. -/
namespace TomarPencil.Board
open Finset Tiles
variable {P L : Type*} [DecidableEq P] [DecidableEq L]
variable {B : Board P L} {p q r : Fin 3} {x y z t w : P} {l : L} {a b : Edge}

def tag (x u : P) : ℕ := if x = u then 1 else 0
def hits (B : Board P L) (l : L) (x : P) : ℕ := if x ∈ B.ends l then 1 else 0

omit [DecidableEq L] in
theorem sum_tag (B : Board P L) (l : L) (x : P) : ∑ u ∈ B.ends l, tag x u = B.hits l x := by
  simp [tag,hits]

omit [DecidableEq L] in
theorem Valid.balance (h : B.Valid) (hl : l ∈ B.grid p)
    (f : ∀ u ∈ B.Z, B.deficit r u + tag z u = 1 + tag x u) :
    (∑ u ∈ B.ends l, B.deficit r u) + B.hits l z = 2 + B.hits l x := by
  have g := sum_congr (s₁ := B.ends l) rfl (fun u hu => f u ((h.edge _ _ hl).2.1 hu))
  simpa only [sum_add_distrib,sum_tag,sum_const,(h.edge _ _ hl).1,smul_eq_mul,mul_one] using g

omit [DecidableEq L] in
theorem hits_iff : B.hits l x = 1 ↔ x ∈ B.ends l := by simp [hits]

omit [DecidableEq L] in
theorem hits_zero : B.hits l x = 0 ↔ x ∉ B.ends l := by simp [hits]

namespace View
variable (V : B.View p x)

theorem main_hit (i : Cell) : (main i).toNat = B.hits (V.cell i) x := by
  by_cases h : main i = true
  · rw [h,Bool.toNat_true,hits_iff.mpr ((V.diag i).mp h)]
  rw [hits_zero.mpr (fun t => h ((V.diag i).mpr t))]
  exact Bool.toNat_eq_zero.mpr (Bool.eq_false_iff.mpr h)

theorem Shows.hit {V : B.View p x} (f : V.Shows z a) (i : Cell) :
    (onPair a i).toNat = B.hits (V.cell i) z := by
  by_cases h : onPair a i = true
  · rw [h,Bool.toNat_true,hits_iff.mpr ((f i).mp h)]
  rw [hits_zero.mpr (fun t => h ((f i).mpr t))]
  exact Bool.toNat_eq_zero.mpr (Bool.eq_false_iff.mpr h)

omit [DecidableEq P] in
theorem Shows.clear {V : B.View p x} (f : V.Shows z a) (n : ¬ B.Together p x z) :
    off a = true := by
  have t (i) (hi : onPair a i = true) : main i ≠ true :=
    fun h => n ⟨_,V.mem i,(V.diag i).mp h,(f i).mp hi⟩
  simp [off,Bool.eq_false_iff.mpr (t a.1 (by simp [onPair])),
    Bool.eq_false_iff.mpr (t a.2 (by simp [onPair]))]

omit [DecidableEq P] in
theorem Shows.separate {V : B.View p x} (f : V.Shows z a) (g : V.Shows t b)
    (n : ¬ B.Together p z t) : apart a b = true := by
  have k (i) (hi : onPair b i = true) : onPair a i ≠ true :=
    fun h => n ⟨_,V.mem i,(f i).mp h,(g i).mp hi⟩
  simp [apart,Bool.eq_false_iff.mpr (k b.1 (by simp [onPair])),
    Bool.eq_false_iff.mpr (k b.2 (by simp [onPair]))]

theorem Shows.diff {V : B.View p x} (f : V.Shows z a) (g : V.Shows w b)
    (h : B.Valid) (ha : a ∈ places) (ne : z ≠ w) : a ≠ b := by
  rintro rfl
  have k := (show ∀ e ∈ places, e.1 ≠ e.2 by decide +kernel) a ha
  have v (i) (hi : onPair a i = true) : z ∈ B.ends (V.cell i) ∧ w ∈ B.ends (V.cell i) :=
    ⟨(f i).mp hi,(g i).mp hi⟩
  have s := v a.1 (by simp [onPair])
  have t := v a.2 (by simp [onPair])
  obtain ⟨_,sub,c⟩ := h.edge _ _ (V.mem a.1)
  exact k (V.inj ((h.complete _ (sub s.1) _ (sub s.2) ne (c _ s.1 _ s.2 ne)).unique
    ⟨⟨p,V.mem _⟩,s⟩ ⟨⟨p,V.mem _⟩,t⟩))

omit [DecidableEq P] in
theorem Shows.ban {V : B.View p x} (f : V.Shows z a) {i j}
    (h : Disjoint (B.ends (V.cell i)) (B.ends (V.cell j))) : both a i j = false := by
  apply Bool.eq_false_iff.mpr
  intro k
  exact disjoint_left.mp h ((f _).mp (Bool.and_eq_true_iff.mp k).1) ((f _).mp (Bool.and_eq_true_iff.mp k).2)

theorem feasible (h : B.Sieved) (C : B.Coloring p) (i₁ : p ≠ q) (i₂ : p ≠ r) (i₃ : q ≠ r)
    (R : Request)
    (mass : ∀ i, R.need i + ∑ u ∈ B.ends (V.cell i), B.deficit r u = 3)
    (ban : ∀ i j, Disjoint (B.ends (V.cell i)) (B.ends (V.cell j)) → R.ban i j = false) :
    R.feasible = true := by
  let c (i j) := C.count q (V.cell i) (V.cell j)
  have sym (i j) : c i j = c j i := C.symm _ _ _
  have deg (i) : ∑ j, c i j = R.need i := by
    have e := C.mass (V.mem i) i₂ i₁ i₃.symm
    rw [V.grid,sum_image V.inj.injOn] at e
    exact Nat.add_right_cancel (e.trans (mass i).symm)
  apply R.sound c sym deg
  intro i j
  by_cases n : c i j = 0
  · rw [n]; exact Nat.zero_le _
  have e := C.total h (V.mem i) i₂ i₁ i₃.symm (V.mem j)
  change c i j + _ = _ at e
  have v : Disjoint (B.ends (V.cell i)) (B.ends (V.cell j)) ∧
      Disjoint (B.posts (V.cell i)) (B.posts (V.cell j)) := by
    unfold link at e
    split at e
    · assumption
    omega
  have positive : 0 < R.need j := by
    rw [← deg]
    exact lt_of_lt_of_le (Nat.pos_of_ne_zero (show c j i ≠ 0 by rwa [sym]))
      (single_le_sum (f := c j) (fun _ _ => Nat.zero_le _) (mem_univ i))
  have b := link_bound B (V.cell i) (V.cell j)
  rw [show R.option i j = 1 by simp [Request.option,(V.post _ _).mpr v.2,ban i j v.1,positive]]
  omega

end View
end TomarPencil.Board
