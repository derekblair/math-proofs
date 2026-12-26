import FixedQuotient

namespace FixedQuotient

variable {N X U V : Type*} [Group N]
variable (R : Set (FreeGroup X)) (K : Subgroup N) (rel : R ≃ U ⊕ V)

/-- Actions, charged relator values in K, and unrestricted values in N. -/
abbrev ChargedData := (X → N ≃* N) × (U → K) × (V → N)

def ChargedData.values (d : ChargedData (X := X) (U := U) (V := V) K) : R → N :=
  fun r => Sum.elim (fun u => (d.2.1 u : N)) d.2.2 (rel r)

/-- A realization needs exact extension and lift data, not an arbitrary presentation. -/
def IsRealization (d : ChargedData (X := X) (U := U) (V := V) K)
    (G : Type*) [Group G] : Prop :=
  ∃ (i : N →* G) (g : X → G) (q : G →* PresentedGroup R),
    Function.Injective i ∧ q.ker = i.range ∧
    (∀ x, q (g x) = PresentedGroup.of x) ∧
    (∀ x n, g x * i n * (g x)⁻¹ = i (d.1 x n)) ∧
    (∀ r : R, FreeGroup.lift g r.val = i (ChargedData.values R K rel d r))

theorem iso_of_same_charged_data
    (d : ChargedData (X := X) (U := U) (V := V) K)
    {G H : Type*} [Group G] [Group H]
    (hG : IsRealization R K rel d G) (hH : IsRealization R K rel d H) :
    Nonempty (G ≃* H) := by
  obtain ⟨i,g,q,hi,hk,hq,ha,hr⟩ := hG
  obtain ⟨i',g',q',hi',hk',hq',ha',hr'⟩ := hH
  let e := realizationIso R d.1 (ChargedData.values R K rel d) i g q hi hk hq ha hr
  let e' := realizationIso R d.1 (ChargedData.values R K rel d) i' g' q' hi' hk' hq' ha' hr'
  exact ⟨e.symm.trans e'⟩

/-- Count pairwise distinct extension types, without fixing any lift choices
or presentations of the realization group in advance. -/
theorem card_realized_types
    {I : Type*} (G : I → Type*) [∀ i, Group (G i)]
    [Finite N] [Finite X] [Finite U] [Finite V]
    (different : ∀ {a b}, Nonempty (G a ≃* G b) → a = b)
    (realizable : ∀ i, ∃ d, IsRealization R K rel d (G i)) :
    Finite I ∧ Nat.card I ≤
      Nat.card (N ≃* N) ^ Nat.card X * Nat.card K ^ Nat.card U *
        Nat.card N ^ Nat.card V := by
  classical
  choose f hf using realizable
  have hinj : Function.Injective f := by
    intro a b h
    apply different
    exact iso_of_same_charged_data R K rel (f a) (hf a) (h ▸ hf b)
  have hc := Nat.card_le_card_of_injective f hinj
  refine ⟨Finite.of_injective f hinj, ?_⟩
  simpa only [ChargedData, Nat.card_prod, Nat.card_fun, mul_assoc] using hc

end FixedQuotient
