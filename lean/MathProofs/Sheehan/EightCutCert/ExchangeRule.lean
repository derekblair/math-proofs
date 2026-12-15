import MathProofs.Sheehan.EightCutCert.Exchange

/-!
# The exchange rule in the parity model

If two completions differ only on a four-label block, their all-together
parities agree provided the block has no permitted singletons along the
two pairings and its only possible cover pairing is the third one.
-/

namespace Sheehan.EightCutCert

open Finset EightCutParity
open scoped Classical

/-- Relabel the slots of both blocks, keeping their internal indices. -/
theorem Cell.permute {M : PerfMatch 8} {ι κ : Block} {L K : PerfMatch 4} {e f : PortPair}
    (h : Cell M ι κ L K e f) (σ : Equiv.Perm (Fin 8)) :
    Cell (M.permute σ) (ι.trans σ.toEmbedding) (κ.trans σ.toEmbedding)
      L K (Sym2.map σ e) (Sym2.map σ f) where
  left k := by simp [PerfMatch.permute, h.left]
  right k := by simp [PerfMatch.permute, h.right]
  sep a b := fun heq => h.sep a b (σ.injective heq)
  all v := by
    rcases h.all (σ.symm v) with ⟨a, ha⟩ | ⟨b, hb⟩
    · exact Or.inl ⟨a, by simp [ha]⟩
    · exact Or.inr ⟨b, by simp [hb]⟩
  labels := by
    have heq : L.pairs.image (Sym2.map (ι.trans σ.toEmbedding)) =
        (L.pairs.image (Sym2.map ι)).image (Sym2.map σ) := by
      ext g
      simp [Sym2.map_map]
    rw [heq, h.labels]
    simp
  ne := (Sym2.map.injective σ.injective).ne h.ne

abbrev Profile := PerfMatch 8 → Bool
abbrev Supports := Block → PerfMatch 4 → Bool

/-- The bit u assigns permission for a singleton to the left if true,
to the right if false. The exchange rule only needs the four permissions
on the changing block. -/
def ExchangeRule (A : Profile) (u : PortPair → Bool) (side : Bool) (two : Supports) : Prop :=
  ∀ {M N ι κ L L' K e f g h}, Cell M ι κ L K e f → Cell N ι κ L' K g h →
    ∀ J : PerfMatch 4, J ≠ L → J ≠ L' →
    (∀ μ, two ι μ = true → μ = J) →
    u e ≠ side → u f ≠ side → u g ≠ side → u h ≠ side → A M = A N

theorem ExchangeRule.permute {A : Profile} {u : PortPair → Bool} {side : Bool} {two : Supports}
    (rule : ExchangeRule A u side two) (σ : Equiv.Perm (Fin 8)) :
    ExchangeRule (fun M => A (M.permute σ)) (fun e => u (Sym2.map σ e)) side
      (fun ι => two (ι.trans σ.toEmbedding)) := by
  intro M N ι κ L L' K e f g h hm hn
  exact rule (hm.permute σ) (hn.permute σ)

/-- A literal realization of the split bits gives the exchange rule
via Thomason's pair identity and the internal-set bijection. -/
theorem exchange_of_splits {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : Multigraph V E) (p : Fin 8 → V) (A : Profile)
    (s : PerfMatch 8 → PortPair → Bool) (u : PortPair → Bool) (side : Bool) (two : Supports)
    (hpair : ∀ (M : PerfMatch 8) {e f : PortPair}, e ∈ M.pairs → f ∈ M.pairs → e ≠ f →
      xor (A M) (xor (s M e) (xor (s M f) (extTwoTwoParity G p M e f))) = false)
    (hs : ∀ M e, s M e = true → u e = side)
    (ht : ∀ ι μ, HasTwoCoverSupport G p ι μ → two ι μ = true) :
    ExchangeRule A u side two := by
  intro M N ι κ L L' K e f g h hm hn J hj hj' hcov he hf hg hh
  have split : ∀ {R T a b}, Cell R ι κ T K a b → u a ≠ side → u b ≠ side →
      A R = extTwoTwoParity G p R a b := by
    intro R T a b hr ha hb
    have hx := hpair R (hr.mem_labels (.inl rfl)) (hr.mem_labels (.inr rfl)) hr.ne
    have h₁ : s R a = false := Bool.eq_false_iff.mpr (fun h => ha (hs R a h))
    have h₂ : s R b = false := Bool.eq_false_iff.mpr (fun h => hb (hs R b h))
    simpa [h₁, h₂] using hx
  rw [split hm he hf, split hn hg hh]
  exact hm.exchange hn G p J (fun μ hμ => hcov μ (ht ι μ hμ)) hj hj'

/-- The support proof and the unrestricted proof use the same profile
reduction and the same 448 variables, with different additional clauses. -/
inductive Criterion
  | support
  | exchange

def Criterion.Holds (c : Criterion) (X Y : Profile) (u : PortPair → Bool)
    (left right : Supports) : Prop :=
  match c with
  | .support => ∀ M : PerfMatch 8, ∃ e ∈ M.pairs, u e = true
  | .exchange => ExchangeRule X u true left ∧ ExchangeRule Y u false right

theorem Criterion.Holds.permute {c : Criterion} {X Y : Profile} {u : PortPair → Bool}
    {left right : Supports} (r : c.Holds X Y u left right) (σ : Equiv.Perm (Fin 8)) :
    c.Holds (fun M => X (M.permute σ.symm)) (fun M => Y (M.permute σ.symm))
      (fun e => u (Sym2.map σ.symm e)) (fun ι => left (ι.trans σ.symm.toEmbedding))
      (fun ι => right (ι.trans σ.symm.toEmbedding)) := by
  cases c with
  | exchange => exact ⟨ExchangeRule.permute r.1 σ.symm, ExchangeRule.permute r.2 σ.symm⟩
  | support =>
    intro M
    obtain ⟨e, he, hu⟩ := r (M.permute σ.symm)
    refine ⟨Sym2.map σ e, ?_, by simpa [Sym2.map_map] using hu⟩
    unfold PerfMatch.pairs at he ⊢
    rcases mem_image.mp he with ⟨x, _, rfl⟩
    refine mem_image.mpr ⟨σ x, mem_univ _, ?_⟩
    simp [PerfMatch.permute]

end Sheehan.EightCutCert
