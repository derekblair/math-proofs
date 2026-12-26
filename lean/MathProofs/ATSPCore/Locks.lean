import MathProofs.ATSPCore.Branches

/-! Fix the concrete outgoing choices of a sparse set of rows. This
eliminates port multiplicities from the residual matching problem. -/
noncomputable section
namespace ATSPCore
open Finset
open scoped Classical
variable {V I : Type} {P P' : Parts V} {m m' : V → Option I} {f g : V → V}
  {B : Finset (V × V)} {A : Finset I} {W : Finset (I × I)} {i : I} {v : V}

lemma Signal.copy (s : Signal P m f B i v) (sub : P.R ⊆ P'.R)
    (eq : ∀ x ∈ P.R, m' x = m x ∧ g x = f x) : Signal P' m' g B i v := by
  induction s with
  | @start u hr hi ha =>
    obtain ⟨a,b⟩ := eq u hr
    rw [← b]
    exact .start (sub hr) (a.trans hi) (b.symm ▸ sub ha)
  | @jump u t hr hi hp ht =>
    obtain ⟨a,b⟩ := eq u hr
    exact .jump (sub hr) (a.trans hi) (by rw [b]; exact hp) (sub ht)
  | @step u prev hm ha ih =>
    obtain ⟨a,b⟩ := eq u prev.inside
    rw [← b]
    exact .step ih (a.trans hm) (b.symm ▸ sub ha)

structure Locks (P : Parts V) (A : Finset I) (W : Finset (I × I)) (B : Finset (V × V))
    (L : ℕ) (H : Finset V) (r : V → Option I) (t : V → V) : Prop where
  sub : H ⊆ P.R
  size : H.card ≤ A.card + W.card * (L+3)
  paid : ∀ i ∈ A, ∃ u ∈ H, r u = some i
  force : ∀ e ∈ W, Forced ⟨H,P.U⟩ r t B e.1 e.2

variable {N : Network V I} {S : Finset V} {E : V → V → Prop}
  {D w : V → V → ℤ} {L : ℕ} {H : Finset V} {r : V → Option I} {t : V → V}

def Eligible (N : Network V I) (P : Parts V) (A : Finset I)
    (H : Finset V) (r : V → Option I) (t : V → V) (x y : V) (o : Option I) :=
  N.allowed x y o ∧ (o = none → y ∈ P.R) ∧ (∀ i, o = some i → i ∈ A) ∧
  (x ∈ H → o = r x ∧ y = t x)

theorem Locks.apply (l : Locks P A W B L H r t) (a : Bij f P.R P.U)
    (off : ∀ x, x ∉ P.R → m x = none)
    (e : ∀ x ∈ P.R, Eligible N P A H r t x (f x) (m x)) :
    Matching N P m f ∧ Active m A ∧ ∀ p ∈ W, Forced P m f B p.1 p.2 := by
  have eq : ∀ x ∈ H, m x = r x ∧ f x = t x := fun x hx => (e _ (l.sub hx)).2.2.2 hx
  refine ⟨⟨a,fun x hx => (e x hx).1,off,fun x hx => (e x hx).2.1⟩,?_,?_⟩
  · intro i
    constructor
    · intro hi
      obtain ⟨x,hx,he⟩ := l.paid i hi
      exact ⟨x,(eq x hx).1.trans he⟩
    rintro ⟨x,hx⟩
    by_cases h : x ∈ P.R
    · exact (e _ h).2.2.1 i hx
    simp [off x h] at hx
  intro p hp
  obtain ⟨x,s,hx⟩ := l.force p hp
  exact ⟨x,s.copy l.sub eq,(eq _ s.inside).1.trans hx⟩

variable [Fintype V]

theorem lock_exists (shape : P.Shape S L) (hd : starts E S (L+1) = ∅)
    (h : Matching (N.overlay w S E D) P m f) (a : Active m A)
    (links : ∀ p ∈ W, Forced P m f B p.1 p.2) :
    ∃ H, Locks P A W B L H m f := by
  have one (p : ↥W) : ∃ K : Finset V, K ⊆ P.R ∧ K.card ≤ L+3 ∧
      ∀ P' : Parts V, K ⊆ P'.R → Forced P' m f B p.val.1 p.val.2 := by
    obtain ⟨x,hx,he⟩ := links p p.property
    obtain ⟨K,sub,_,size,keep⟩ := signal_support shape hd h hx
    exact ⟨K,sub,size,fun P' s => ⟨x,keep P' s,he⟩⟩
  choose K sub size keep using one
  choose u hu using fun i : ↥A => (a i).mp i.property
  let J := univ.image u
  let G := univ.biUnion K
  refine ⟨J ∪ G,?_,?_,?_,?_⟩
  · intro x hx
    rcases mem_union.mp hx with hj|hg
    · obtain ⟨i,_,rfl⟩ := mem_image.mp hj
      by_contra bad
      have eq := hu i
      simp [h.marks _ bad] at eq
    obtain ⟨p,_,hp⟩ := mem_biUnion.mp hg
    exact sub p hp
  · have j : J.card ≤ A.card := card_image_le.trans (by simp)
    have g : G.card ≤ W.card * (L+3) := by
      calc
        _ ≤ ∑ p, (K p).card := card_biUnion_le
        _ ≤ ∑ _ : ↥W, (L+3) := sum_le_sum fun p _ => size p
        _ = _ := by simp
    exact (card_union_le ..).trans (Nat.add_le_add j g)
  · intro i hi
    let z : ↥A := ⟨i,hi⟩
    exact ⟨u z,mem_union_left _ (mem_image_of_mem _ (mem_univ z)),hu z⟩
  intro p hp
  exact keep ⟨p,hp⟩ _ fun x hx => mem_union_right _
    (mem_biUnion.mpr ⟨⟨p,hp⟩,mem_univ _,hx⟩)

end ATSPCore
