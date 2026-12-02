import Mathproofs.Combinatorics.TournamentDiameterFourDriver

/-! Actual high-score peripheral extension from exact proper smaller copies. -/
namespace Sumner.DiameterFour

open scoped BigOperators
open Sumner.MedianOrders (Tournament inPool outPool)
open Sumner.SignedWing (WingVertex WingArc)

variable {V : Type*} [DecidableEq V]
variable (A : V → V → Prop) [DecidableRel A]

abbrev FullVertex {a b : ℕ} (x : Fin b → ℕ) (y : Fin (a+1) → ℕ) :=
  WingVertex (crossIn x) (crossOut y)

abbrev ProperVertex {a b : ℕ} (x : Fin b → ℕ) (y : Fin (a+1) → ℕ) :=
  WingVertex (crossIn (a := a) x) (crossOut (fun i : Fin a => y i.succ))

/-- Exact decomposition into the old vertices and the removed source
    (none) plus its individually indexed leaves (some). -/
def splitSource {a b : ℕ} (x : Fin b → ℕ) (y : Fin (a+1) → ℕ) :
    FullVertex x y → ProperVertex x y ⊕ Option (Fin (y 0))
  | .heart none => .inl (.heart none)
  | .heart (some (.inl j)) => Fin.cases (.inr none)
      (fun k => .inl (.heart (some (.inl k)))) j
  | .heart (some (.inr k)) => .inl (.heart (some (.inr k)))
  | .incoming none i => Fin.elim0 i
  | .incoming (some (.inl _)) i => Fin.elim0 i
  | .incoming (some (.inr k)) i => .inl (.incoming (some (.inr k)) i)
  | .outgoing none i => Fin.elim0 i
  | .outgoing (some (.inl j)) i =>
      (Fin.cases (motive := fun k => Fin (y k) →
        ProperVertex x y ⊕ Option (Fin (y 0)))
        (fun t => .inr (some t))
        (fun k t => .inl (.outgoing (some (.inl k)) t)) j) i
  | .outgoing (some (.inr _)) i => Fin.elim0 i

def joinSource {a b : ℕ} (x : Fin b → ℕ) (y : Fin (a+1) → ℕ) :
    ProperVertex x y ⊕ Option (Fin (y 0)) → FullVertex x y
  | .inr none => .heart (some (.inl 0))
  | .inr (some i) => .outgoing (some (.inl 0)) i
  | .inl (.heart none) => .heart none
  | .inl (.heart (some (.inl j))) => .heart (some (.inl j.succ))
  | .inl (.heart (some (.inr j))) => .heart (some (.inr j))
  | .inl (.incoming none i) => Fin.elim0 i
  | .inl (.incoming (some (.inl _)) i) => Fin.elim0 i
  | .inl (.incoming (some (.inr k)) i) => .incoming (some (.inr k)) i
  | .inl (.outgoing none i) => Fin.elim0 i
  | .inl (.outgoing (some (.inl j)) i) => .outgoing (some (.inl j.succ)) i
  | .inl (.outgoing (some (.inr _)) i) => Fin.elim0 i

theorem splitSource_leftInverse {a b : ℕ} (x : Fin b → ℕ) (y : Fin (a+1) → ℕ) :
    Function.LeftInverse (joinSource x y) (splitSource x y) := by
  intro v
  cases v with
  | heart j =>
    cases j with
    | none => rfl
    | some j =>
      cases j with
      | inr j => rfl
      | inl j => exact Fin.cases rfl (fun k => rfl) j
  | incoming j i =>
    cases j with
    | none => exact Fin.elim0 i
    | some j =>
      cases j with
      | inl j => exact Fin.elim0 i
      | inr j => rfl
  | outgoing j i =>
    cases j with
    | none => exact Fin.elim0 i
    | some j =>
      cases j with
      | inr j => exact Fin.elim0 i
      | inl j =>
        exact (Fin.cases (motive := fun k => ∀ t : Fin (y k),
          joinSource x y (splitSource x y (.outgoing (some (.inl k)) t)) =
            .outgoing (some (.inl k)) t) (fun _ => rfl) (fun _ _ => rfl) j) i

private def wingVertexEquiv {K : Type*} (d e : K → ℕ) :
    WingVertex d e ≃ (K ⊕ ((Σ k : K, Fin (d k)) ⊕ (Σ k : K, Fin (e k)))) where
  toFun
    | .heart k => .inl k
    | .incoming k i => .inr (.inl ⟨k,i⟩)
    | .outgoing k i => .inr (.inr ⟨k,i⟩)
  invFun
    | .inl k => .heart k
    | .inr (.inl ⟨k,i⟩) => .incoming k i
    | .inr (.inr ⟨k,i⟩) => .outgoing k i
  left_inv w := by cases w <;> rfl
  right_inv w := by
    cases w with
    | inl _ => rfl
    | inr w =>
      cases w with
      | inl w => cases w; rfl
      | inr w => cases w; rfl

/-- An image of the proper copy occupies exactly its structural number
    of seats; in particular it uses no unaccounted ambient vertices. -/
theorem proper_source_image {a b : ℕ} (x : Fin b → ℕ) (y : Fin (a+1) → ℕ)
    (P : Finset V) (F : ProperVertex x y ↪ ↥P) :
    ∃ U : Finset V, U ⊆ P ∧ (∀ w, (F w).val ∈ U) ∧
      U.card = a+b+1+(∑ i : Fin b, x i)+(∑ j : Fin a, y j.succ) := by
  classical
  let E := wingVertexEquiv (crossIn (a := a) x) (crossOut (fun j : Fin a => y j.succ))
  letI : Fintype (ProperVertex x y) := Fintype.ofEquiv _ E.symm
  let g := fun w : ProperVertex x y => (F w).val
  have gi : Function.Injective g := by
    intro i j h
    exact F.injective (Subtype.ext h)
  let U := (Finset.univ : Finset (ProperVertex x y)).image g
  have cardU : U.card = Fintype.card (ProperVertex x y) := by
    change ((Finset.univ : Finset (ProperVertex x y)).image g).card = _
    rw [Finset.card_image_of_injective _ gi,Finset.card_univ]
  have structCard : Fintype.card (ProperVertex x y) =
      a+b+1+(∑ i : Fin b, x i)+(∑ j : Fin a, y j.succ) := by
    calc
      Fintype.card (ProperVertex x y) =
          Fintype.card (CrossCore a b ⊕
            ((Σ k : CrossCore a b, Fin (crossIn x k)) ⊕
             (Σ k : CrossCore a b, Fin (crossOut (fun j : Fin a => y j.succ) k)))) :=
        Fintype.card_congr E
      _ = _ := by
        simp only [Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin, Fintype.card_option]
        simp [Fintype.sum_option, Fintype.sum_sum_type, crossIn, crossOut,
          Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
  refine ⟨U,?_,?_,cardU.trans structCard⟩
  · intro z hz
    obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp hz
    exact (F w).property
  · intro w
    exact Finset.mem_image.mpr ⟨w,Finset.mem_univ _,rfl⟩

/-- Extend a proper source-deleted embedding already lying in the
    actual out-neighborhood. The remaining y₀ seats are chosen outside
    its exact image, and every label is embedded injectively. -/
theorem peripheral_source_extension (T : Tournament A) (host : Finset V)
    {a b : ℕ} (x : Fin b → ℕ) (y : Fin (a+1) → ℕ) (s : V) (hs : s ∈ host)
    (room : a+b+1+(∑ i : Fin b, x i)+(∑ j : Fin a, y j.succ)+y 0 ≤
      (outPool A host s).card)
    (proper : CrossedHostCopy A (outPool A host s) x (fun j : Fin a => y j.succ)) :
    CrossedHostCopy A host x y := by
  classical
  let P := outPool A host s
  obtain ⟨F,hF⟩ := proper
  obtain ⟨U,hUP,hFU,cU⟩ := proper_source_image x y P F
  have hNeed : y 0 ≤ (P \ U).card := by
    rw [Finset.card_sdiff_of_subset hUP,cU]
    change _ ≤ P.card at room
    omega
  obtain ⟨R,hR,cR⟩ := Finset.exists_subset_card_eq hNeed
  let E := (Finset.equivFinOfCardEq cR).symm
  have hE (i : Fin (y 0)) : (E i).val ∈ P ∧ (E i).val ∉ U :=
    Finset.mem_sdiff.mp (hR (E i).property)
  have hSub (z : V) (hz : z ∈ P) : z ∈ host ∧ A s z :=
    Finset.mem_filter.mp hz
  have sNot : s ∉ P := fun h => T.irrefl s (hSub s h).2
  let g : ProperVertex x y ⊕ Option (Fin (y 0)) → ↥host
    | .inl w => ⟨(F w).val,(hSub _ (F w).property).1⟩
    | .inr none => ⟨s,hs⟩
    | .inr (some i) => ⟨(E i).val,(hSub _ (hE i).1).1⟩
  have gi : Function.Injective g := by
    intro p q eq
    have h := congrArg Subtype.val eq
    cases p with
    | inl p =>
      cases q with
      | inl q =>
        change (F p).val = (F q).val at h
        exact congrArg Sum.inl (F.injective (Subtype.ext h))
      | inr q =>
        cases q with
        | none =>
          change (F p).val = s at h
          exact (sNot (h ▸ (F p).property)).elim
        | some j =>
          change (F p).val = (E j).val at h
          exact ((hE j).2 (h ▸ hFU p)).elim
    | inr p =>
      cases q with
      | inl q =>
        cases p with
        | none =>
          change s = (F q).val at h
          exact (sNot (h.symm ▸ (F q).property)).elim
        | some i =>
          change (E i).val = (F q).val at h
          exact ((hE i).2 (h.symm ▸ hFU q)).elim
      | inr q =>
        cases p with
        | none =>
          cases q with
          | none => rfl
          | some j =>
            change s = (E j).val at h
            exact (sNot (h.symm ▸ (hE j).1)).elim
        | some i =>
          cases q with
          | none =>
            change (E i).val = s at h
            exact (sNot (h ▸ (hE i).1)).elim
          | some j =>
            change (E i).val = (E j).val at h
            have he : i = j := E.injective (Subtype.ext h)
            subst j
            rfl
  let f : FullVertex x y ↪ ↥host :=
    ⟨fun w => g (splitSource x y w),
      fun {_ _} h => (splitSource_leftInverse x y).injective (gi h)⟩
  refine ⟨f,?_⟩
  intro p q h
  cases h with
  | heart h =>
    cases h with
    | source j =>
      refine Fin.cases ?_ (fun j => ?_) j
      · exact (hSub _ (F (.heart none)).property).2
      · exact hF _ _ (.heart (.source j))
    | sink j => exact hF _ _ (.heart (.sink j))
  | incoming k i =>
    cases k with
    | none => exact Fin.elim0 i
    | some k =>
      cases k with
      | inl _ => exact Fin.elim0 i
      | inr j =>
        exact hF _ _ (@WingArc.incoming (CrossCore a b) (CrossArc a b)
          (crossIn x) (crossOut (fun t : Fin a => y t.succ)) (some (Sum.inr j)) i)
  | outgoing k i =>
    cases k with
    | none => exact Fin.elim0 i
    | some k =>
      cases k with
      | inr _ => exact Fin.elim0 i
      | inl j =>
        have step (j : Fin (a+1)) (i : Fin (y j)) :
            A (f (.heart (some (.inl j)))).val
              (f (.outgoing (some (.inl j)) i)).val := by
          revert i
          refine Fin.cases ?_ (fun j => ?_) j
          · intro i
            exact (hSub _ (hE i).1).2
          · intro i
            exact hF _ _ (@WingArc.outgoing (CrossCore a b) (CrossArc a b)
              (crossIn x) (crossOut (fun t : Fin a => y t.succ)) (some (Sum.inl j)) i)
        exact step j i

/-- Monotone inclusion of an actual proper host, preserving its embedder
    and actual original vertex labels. -/
theorem crossed_copy_mono {a b : ℕ} (x : Fin b → ℕ) (y : Fin a → ℕ)
    {S P : Finset V} (sub : S ⊆ P) (copy : CrossedHostCopy A S x y) :
    CrossedHostCopy A P x y := by
  obtain ⟨F,hF⟩ := copy
  exact ⟨⟨fun w => ⟨(F w).val,sub (F w).property⟩,
    fun {_ _} h => F.injective (Subtype.ext (congrArg (fun w : ↥P => w.val) h))⟩,hF⟩

/-- The exact proper source-deleted copy supplied by the induction
    hypothesis on a host of size twice its order minus two. -/
def ProperSourceAt (host : Finset V) {a b : ℕ}
    (x : Fin b → ℕ) (y : Fin (a+1) → ℕ) : Prop :=
  ∀ S : Finset V, S ⊆ host →
    S.card = 2*(a+b+1+(∑ i : Fin b, x i)+(∑ j : Fin a, y j.succ))-2 →
    CrossedHostCopy A S x (fun j : Fin a => y j.succ)

/-- Both exact peripheral continuations follow from their properly
    smaller host-copy premises, using actual graph reversal for the sink. -/
theorem peripheral_of_proper_sources (T : Tournament A) (host : Finset V)
    (a b X Y : ℕ) (x : Fin (b+1) → ℕ) (y : Fin (a+1) → ℕ)
    (xSum : (∑ i : Fin (b+1), x i) = X) (ySum : (∑ i : Fin (a+1), y i) = Y)
    (source : ProperSourceAt A host x y)
    (sinkOpp : ProperSourceAt (oppositeArc A) host y x) :
    PeripheralCase A host x y X Y := by
  have sourceStep :
      ∀ (B : V → V → Prop) [DecidableRel B] (TB : Tournament B)
      (p q U W : ℕ) (d : Fin (q+1) → ℕ) (e : Fin (p+1) → ℕ),
      (∑ i : Fin (q+1), d i) = U → (∑ i : Fin (p+1), e i) = W →
      ProperSourceAt B host d e →
      ∀ s ∈ host,
        half U W (p+1) (q+1) ≤ (outPool B host s).card →
        2*(half U W (p+1) (q+1)-e 0)-2 ≤ (outPool B host s).card →
        CrossedHostCopy B host d e := by
    intro B _ TB p q U W d e hd he proper s hs big properRoom
    have ht := he
    rw [Fin.sum_univ_succ] at ht
    have hProper : p+(q+1)+1+(∑ i : Fin (q+1), d i)+(∑ j : Fin p, e j.succ) =
        half U W (p+1) (q+1)-e 0 := by
      simp only [half,arms]
      omega
    have sumRoom : p+(q+1)+1+(∑ i : Fin (q+1), d i)+(∑ j : Fin p, e j.succ)+e 0 ≤
        (outPool B host s).card := by
      simp only [half,arms] at big
      omega
    let P := outPool B host s
    obtain ⟨S,hSP,hS⟩ := Finset.exists_subset_card_eq properRoom
    have hPH : P ⊆ host := fun _ h => (Finset.mem_filter.mp h).1
    have hsmall := proper S (hSP.trans hPH) (by rw [hProper]; exact hS)
    exact peripheral_source_extension B TB host d e s hs sumRoom
      (crossed_copy_mono B d (fun j : Fin p => e j.succ) hSP hsmall)
  constructor
  · exact sourceStep A T a b X Y x y xSum ySum source
  · intro s hs big room
    let B := oppositeArc A
    letI : DecidableRel B := oppositeArc_decidable A
    have TB : Tournament B := oppositeTournament T
    have he : half X Y (a+1) (b+1) = half Y X (b+1) (a+1) := by
      simp only [half,arms]; omega
    rw [he] at big room
    exact embedding_of_opposite A host x y
      (sourceStep B TB b a Y X y x ySum xSum sinkOpp s hs big room)

#print axioms Sumner.DiameterFour.splitSource_leftInverse
#print axioms Sumner.DiameterFour.proper_source_image
#print axioms Sumner.DiameterFour.peripheral_source_extension
#print axioms Sumner.DiameterFour.crossed_copy_mono
#print axioms Sumner.DiameterFour.peripheral_of_proper_sources

end Sumner.DiameterFour
