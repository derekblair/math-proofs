import MathProofs.HasseStarForest.ChainFactors
import MathProofs.HasseStarForest.FactorEnumeration

namespace HasseStarForest.ChainFactors
open IntervalFactorClique PartiteClique
noncomputable section

variable {S : Type} {m n p k : ℕ} (read : Fin m → S)

abbrev Triple (n : ℕ) := Fin (n+1) × Fin (n+1) × Fin (n+1)

def digits : (f : Factor S m) → Local (Dom S m n) (scope read) f → Triple n
  | .inl v, l => (l ⟨v, by simp [scope]⟩, 0, 0)
  | .inr i, l => (l ⟨.inr i.castSucc, by simp [scope]⟩,
      l ⟨.inl (read i), by simp [scope]⟩, l ⟨.inr i.succ, by simp [scope]⟩)

theorem digits_inj (f : Factor S m) : Function.Injective (digits (n := n) read f) := by
  intro a b h
  funext v
  obtain ⟨v,hv⟩ := v
  cases f with
  | inl u =>
    simp only [scope, Finset.mem_singleton] at hv
    subst v
    exact congrArg Prod.fst h
  | inr i =>
    simp only [scope, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    · exact congrArg Prod.fst h
    · exact congrArg (fun t => t.2.1) h
    · exact congrArg (fun t => t.2.2) h

def pack : Triple n × Fin p ≃ Fin ((n+1)^3 * p) :=
  let t := (Equiv.prodCongr (Equiv.refl (Fin (n+1))) finProdFinEquiv).trans finProdFinEquiv
  (Equiv.prodCongr t (Equiv.refl (Fin p))).trans
    (finProdFinEquiv.trans (finCongr (by ring)))

variable [NeZero p] (z : (f : Factor S m) → Local (Dom S m n) (scope read) f → ZMod p)

abbrev Vertex (f : Factor S m) := Pick (Dom S m n) (scope read) (copies _ _ z) f

def encode (f : Factor S m) (a : Vertex read z f) : Fin ((n+1)^3 * p) :=
  pack (digits read f a.1, ⟨a.2.val, a.2.isLt.trans (ZMod.val_lt _)⟩)

theorem encode_inj (f : Factor S m) : Function.Injective (encode read z f) := by
  rintro ⟨a,i⟩ ⟨b,j⟩ h
  have e := pack.injective h
  have l : a = b := digits_inj read f (congrArg Prod.fst e)
  subst b
  have r : i = j := Fin.ext (congrArg (fun t => t.2.val) e)
  subst j
  rfl

variable [Fintype S] (e : Factor S m ≃ Fin k)

/-- Replace arbitrary vertex ranks by the three local digits and copy number. -/
def coded : PartiteGraph k where
  __ := graph (Dom S m n) (scope read) (copies _ _ z) e
  N := (n+1)^3 * p
  code i a := (encode read z (e.symm i) a).val + 1
  code_pos _ _ := Nat.succ_pos _
  code_le i a := (encode read z (e.symm i) a).isLt
  code_inj i := fun _ _ h => encode_inj read z _ (Fin.ext (Nat.succ.inj h))

theorem coded_count : Nat.card (ColoredClique (Dom S m n) (scope read) (copies _ _ z)) =
    mcliqueCount (coded read z e) :=
  graph_count _ _ _ e

end
end HasseStarForest.ChainFactors
