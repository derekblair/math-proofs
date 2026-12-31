import MathProofs.Erdos151.RamseyEndpoint99

/-! Separate the two sums in §§872–875. The upper test knows the
low-degree counts but uses no restoration gains. The lower test
uses the gains but needs no graph enumeration on the low vertices.
Both tests and the private-row exclusions are explicit hypotheses. -/
noncomputable section
open Finset
namespace Erdos151.MarkSums.Endpoint100
open Frozen

def forty : List Counts := [(2,24,40),(3,22,40),(3,23,40),(3,24,40)]

def other : List Counts := [(4,20,40),(4,21,40),(4,22,40),(3,23,41)]

def remaining : List Counts :=
  [(0,24,44),(1,23,43),(1,24,42),(1,24,43),(2,22,42),(2,23,41),
   (2,23,42),(2,24,41),(2,24,42),(3,21,41),(3,22,41)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem partition : remaining.length = 11 ∧ remaining.Nodup ∧
    ∀ z ∈ Endpoint99.profiles, z ∈ forty ∨ z ∈ other ∨ z ∈ remaining := by
  decide +kernel

/-- Compare twice H plus twice the blank edges with twice the
weighted contacts. The directed sums avoid any rounding convention. -/
structure Data where
  a : ℕ
  r : ℕ
  inside : ℕ
  blankEdges : ℕ
  contacts : ℕ

def data (X : Point → Finset Point) (L : Point → Label) : Data :=
  let q := fun x => (L x).card - 1
  let spare := fun x => 9 - ((X x).card + max 1 (L x).card)
  ⟨∑ x ∈ once L, spare x, ∑ x ∈ twice L, spare x,
   ∑ x, ∑ y ∈ X x, q x * q y,
   ∑ x ∈ blank L, ((X x) ∩ blank L).card,
   ∑ x ∈ blank L, ∑ y ∈ X x, q y⟩

/-- h is half the internal degree sum on T. k counts the incidences
there at sixes. A spare on a double accounts for a distinct six. -/
def Upper (v : Data) (t p : ℕ) : Prop :=
  ∃ b c h k : ℕ,
    c + 28 = 2*t+p ∧ c + v.r ≤ b ∧ b ≤ 2 ∧
    2*h+k+4*b ≤ 22 ∧ b ≤ k ∧ k+10 ≤ 2*h+2*b ∧
    (c = 0 → v.inside ≤ 2*h) ∧
    (c = 1 → v.inside + 2*v.r ≤ 2*h + 2*k) ∧
    (c = 2 → v.inside ≤ 2*h + 2*k + 2) ∧
    v.blankEdges + 2 ≤ 2*t ∧
    (t = 2 → v.r = 2 → 2 ≤ v.contacts) ∧
    (t = 3 → v.a+v.r = 1 → 3 ≤ v.contacts)

/-- Keep the gain F separate from the correction for spare units. -/
def Lower (v : Data) (t p : ℕ) : Prop :=
  v.a + v.r + t ≤ 4 ∧ ∃ F : ℕ,
    (t = 2 → 29 ≤ F ∧
      2*(F+v.contacts) ≤ v.inside + v.blankEdges + 2*(8+4*v.a+7*v.r)) ∧
    (t = 3 → 43 ≤ F+p ∧
      2*(F+2*p+v.contacts) ≤ v.inside + v.blankEdges + 2*(50+4*v.a+7*v.r))

set_option maxHeartbeats 4000000 in
theorem incompatible {v : Data} {t p s : ℕ} (i : (t,p,s) ∈ forty)
    (high : Upper v t p) (low : Lower v t p) : False := by
  obtain ⟨b,c,h,k,tc,cb,bb,cap,bk,kh,no,one,two,dd,d2,d3⟩ := high
  obtain ⟨spare,F,f2,f3⟩ := low
  have size : (t = 2 ∧ p = 24) ∨ (t = 3 ∧ 22 ≤ p ∧ p ≤ 24) := by
    simp only [forty,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at i
    omega
  have edges : (b = 0 → h ≤ 11) ∧ (b = 1 → h ≤ 8 ∧ h+k ≤ 11) ∧
      (b = 2 → h ≤ 6 ∧ h+k ≤ 9) := by omega
  rcases size with ⟨ht,hp⟩|⟨ht,pl,pu⟩
  · obtain ⟨gain,need⟩ := f2 ht
    have := no (by omega)
    omega
  obtain ⟨gain,need⟩ := f3 ht
  rcases (show c = 0 ∨ c = 1 ∨ c = 2 by omega) with zero|single|pair
  · have := no zero
    omega
  · have := one single
    omega
  have := two pair
  omega

def Test (P : Data → ℕ → ℕ → Prop) : Prop :=
  ∀ (X : Point → Finset Point), ResidualGraph 131 131 X → ¬ Contains34 X →
    ∀ L : Point → Label, PartnerInventory L (∑ i, (X i).card) →
    ((blank L).card,(once L).card,∑ x, (L x).card) ∈ forty →
    layerTest 9 6 30 118 134 X L false = true →
    P (data X L) (blank L).card (once L).card

set_option synthInstance.maxSize 2048 in
theorem reduce (first : Copy67) (nextCut : Endpoint99.At131)
    (high : Test Upper) (low : Test Lower)
    (outside : Endpoint117 131 other) (rest : Endpoint117 131 remaining) :
    Endpoint117 131 forty131 := by
  apply Endpoint99.reduce first nextCut
  intro X r out L inv listed shape degree p budget seven old price sat upper floor charge contacts
  rcases partition.2.2 _ listed with i|i|i
  · cases ok : layerTest 9 6 30 118 134 X L false with
    | false => rfl
    | true =>
      exact (incompatible i (high X r out L inv i ok) (low X r out L inv i ok)).elim
  · exact outside X r out L inv i shape degree p budget seven old price sat upper floor charge contacts
  exact rest X r out L inv i shape degree p budget seven old price sat upper floor charge contacts

end Erdos151.MarkSums.Endpoint100
