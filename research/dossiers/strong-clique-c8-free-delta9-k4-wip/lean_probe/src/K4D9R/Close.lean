module

public import K4D9R.Job
public import K4D9R.Setup
public import K4D9Q.Glue

/-!
K4D9R.Close — closing a (3,4) configuration (native, Neon review pending). `close_by_deg`: C-degree ≤ A outside the
labels with `3A < need` contradicts `HypJ.big`. `close_by_class`: a labelled C-graph isomorphic (via σ) to a class with
`ClassDone` contradicts the class's survivor jobs. `ec_split`: the label edge count of a block-diagonal labelling.
-/

@[expose] public section
namespace K4D9R
open SimpleGraph K4D9C3 K4D9U3 K4D9Q

universe u

variable {V : Type u} [Fintype V] [DecidableEq V] {G C : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel C.Adj]
  {uu e0 : Nat → V} {q0 : Nat} {cq0 F : List (Nat × Nat)} {need : Nat}

theorem close_by_deg (H : HypJ G C uu e0 q0 cq0 F need) {e : Nat → V} {q A : Nat} (hA : 3 * A < need)
    (ue : ∀ x < 3, ∀ a < q, uu x ≠ e a)
    (hdeg : ∀ x, (∀ a < q, x ≠ e a) → (C.neighborFinset x).card ≤ A) : False := by
  have hb := H.big
  have h : ∀ x < 3, nC C uu x ≤ A := fun x hx =>
    (Finset.card_le_card Finset.sdiff_subset).trans (hdeg _ (ue x hx))
  have := h 0 (by omega); have := h 1 (by omega); have := h 2 (by omega)
  omega

theorem close_by_class (H : HypJ G C uu e0 q0 cq0 F need) {r E : Nat} (hr : r < 4) (hF : F = REPS3.getD r [])
    (hneed : need = 40 + r - E) {e : Nat → V} {q : Nat} {adj : Nat → Nat → Bool} (hD : ClassDone.{u} q adj)
    {σ : Nat → Nat} (hσ : Bij σ q) (einj : ∀ a < q, ∀ b < q, e a = e b → a = b)
    (ue : ∀ x < 3, ∀ a < q, uu x ≠ e a)
    (hiso : ∀ a < q, ∀ b < q, adj a b = hOf C e (σ a) (σ b)) (hE : ec adj q = E) : False := by
  obtain ⟨cq, hcq, hlt, hJ⟩ := hD
  rw [hE] at hJ
  subst hF hneed
  refine hJ r hr V G C uu (fun a => e (σ a)) (HypJ.setQ3 H _ q cq ?_ ?_ ?_ hlt)
  · intro a ha b hb h
    exact hσ.2 a ha b hb (einj _ (hσ.1 a ha) _ (hσ.1 b hb) h)
  · intro x hx a ha; exact ue x hx _ (hσ.1 a ha)
  · intro a ha b hb
    rw [hcq a ha b hb, hiso a ha b hb]
    simp [hOf]

theorem sumR_zero : ∀ n, sumR (fun _ => 0) n = 0
  | 0 => rfl
  | n + 1 => by simp [sumR, sumR_zero n]

theorem cnt_split (f : Nat → Bool) (n : Nat) : ∀ m, cnt f (n + m) = cnt f n + cnt (fun a => f (a + n)) m
  | 0 => rfl
  | m + 1 => by
    have ih := cnt_split f n m
    unfold cnt at ih ⊢
    rw [← Nat.add_assoc, sumR, ih, sumR]
    beta_reduce
    rw [Nat.add_comm m n, Nat.add_assoc]

/-- block-diagonal labelling: no edge between `{0..n-1}` and `{n..n+m-1}` -/
theorem ec_split (h : Nat → Nat → Bool) (n : Nat) :
    ∀ m, (∀ a < n, ∀ b, n ≤ b → b < n + m → h a b = false) →
      ec h (n + m) = ec h n + ec (fun a b => h (a + n) (b + n)) m
  | 0 => fun _ => rfl
  | m + 1 => fun hx => by
    have ih := ec_split h n m (fun a ha b hb hb' => hx a ha b hb (by omega))
    have h0 : cnt (fun a => h a (n + m)) n = 0 := by
      rw [cnt_congr _ (fun _ => false) n (fun a ha => hx a ha _ (by omega) (by omega))]
      unfold cnt
      simpa using sumR_zero n
    rw [← Nat.add_assoc, ec, ih, ec, cnt_split, h0]
    beta_reduce
    rw [Nat.add_comm m n]
    omega

theorem cnt_le (f : Nat → Bool) : ∀ n, cnt f n ≤ n
  | 0 => le_refl _
  | n + 1 => by
    have := cnt_le f n
    unfold cnt at this ⊢
    rw [sumR]; split <;> omega

def tri : Nat → Nat
  | 0 => 0
  | n + 1 => tri n + n

theorem ec_le (h : Nat → Nat → Bool) : ∀ n, ec h n ≤ tri n
  | 0 => le_refl _
  | n + 1 => by
    have ih := ec_le h n
    have hc := cnt_le (fun a => h a n) n
    rw [ec, tri]; omega

end K4D9R
end
