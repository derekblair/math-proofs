import MathProofs.DyadicRank.StoredFastMomentTable

/-! Split at half the original number of paths. Collision leaves
may have fewer paths than the split index. Both feature dimensions
are bounded without requiring that many surviving paths. -/
noncomputable section
namespace DyadicRank.StoredFast
open Finset Hier
open StoredCut (Can RingAt Priced)
variable {I V : Type} {q b p R : ℕ} {s t : Finset V} {c : V → ℕ}

def momentCost (s t : Finset V) (c : V → ℕ) (b p R : ℕ) :=
  let d := R^(p/2)
  let e := R^(p-p/2)
  let S := s.card+t.card
  ((∑ x ∈ s, c x)+(∑ y ∈ t, c y))*(p*R) +
    (S*(d+e)*(p+2) + 2*gridCost b d d S e + (1+d*(2+e*2)))

set_option maxHeartbeats 1000000 in
theorem moments [Fact q.Prime] (hq : q ≤ 2^b) (ho : (16 : ZMod q) ≠ 0)
    (a : Rect V (RingAt I q)) (u v : V → RingAt I q)
    (hu : ∀ x, Can ∅ 0 (u x)) (hv : ∀ y, Can ∅ 0 (v y))
    (hr : 1 ≤ R) (hl : a.length ≤ p) (hw : ∀ w ∈ a, w.length ≤ R ∧ Priced s t c w) :
    Can ∅ (momentCost s t c b p R) (∑ x ∈ s, ∑ y ∈ t, u x * v y * point a x y) := by
  let k := p/2
  let l := p-k
  let f := a.take k
  let g := a.drop k
  have hk : k+l = p := Nat.add_sub_of_le (Nat.div_le_self p 2)
  have hf : f.length ≤ k := by simp only [f,List.length_take]; omega
  have hg : g.length ≤ l := by simp only [g,l,List.length_drop]; omega
  have hwf : ∀ w ∈ f, w.length ≤ R ∧ Priced s t c w :=
    fun w h => hw w (List.mem_of_mem_take h)
  have hwg : ∀ w ∈ g, w.length ≤ R ∧ Priced s t c w :=
    fun w h => hw w (List.mem_of_mem_drop h)
  have hx := (index_le f R (fun w h => (hwf w h).1)).trans (Nat.pow_le_pow_right hr hf)
  have hy := (index_le g R (fun w h => (hwg w h).1)).trans (Nat.pow_le_pow_right hr hg)
  have hd : 0 < R^k := pow_pos hr k
  obtain ⟨h₁,h₂⟩ := stripFeatures f hf hwf
  obtain ⟨h₃,h₄⟩ := stripFeatures g hg hwg
  have ha := momentTable hq ho hd hx hy (show s.card ≤ s.card+t.card from Nat.le_add_right _ _) hk
    u hu (first f) (first g) h₁ h₃
  have hb := momentTable hq ho hd hx hy (show t.card ≤ s.card+t.card from Nat.le_add_left _ _) hk
    v hv (second f) (second g) h₂ h₄
  have h := pairTables hx hy _ _ ha hb
  change Can ∅ _ (Hier.pair f g s t u v) at h
  rw [Hier.pair_eq,show f ++ g = a by simp only [f,g,List.take_append_drop]] at h
  exact h.raise (le_of_eq (by dsimp only [momentCost,l,k]; ring))

end DyadicRank.StoredFast
