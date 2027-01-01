import URMCutBlocks
import URMSurvivors

namespace URMForestLift.Reduction.Cut
open Finset Summary Summary.Bits Numbering
variable {B I V J U : Type}

theorem rename_cuts (N : Net I V) (M : Net J U) (p : B → V) (q : B → U)
    (v : V → U) (e : I → J) (inj : Function.Injective v)
    (ports : ∀ x, v (p x) = q x) (live : ∀ i, N.used i → M.used (e i))
    (onto : ∀ j, M.used j → ∃ i, N.used i ∧ e i = j)
    (ends : ∀ i, Same ((N.pair i).map v v) (M.pair (e i)))
    (weight : ∀ i, M.score (e i) = N.score i) : cuts N p = cuts M q := by
  classical
  apply (cuts_eq ..).mpr
  intro t x y
  rw [← ports,← ports]
  constructor
  · intro path
    apply transport v _ path
    intro i hi
    exact mappedEdge ends i ⟨live i hi.1,by rw [weight]; exact hi.2⟩
  · intro path
    haveI : Nonempty V := ⟨p x⟩
    let u := Function.invFun v
    have back : Function.LeftInverse u v := Function.leftInverse_invFun inj
    have step (j) (hj : M.used j ∧ t ≤ M.score j) :
        reaches N t (u (M.pair j).1) (u (M.pair j).2) := by
      obtain ⟨i,hi,rfl⟩ := onto j hj.1
      have le := hj.2
      rw [weight] at le
      have d : reaches N t (N.pair i).1 (N.pair i).2 := direct i ⟨hi,le⟩
      rcases ends i with h|h
      · rw [← h]
        simpa only [Prod.map,back _] using d
      · rw [show M.pair (e i) = ((N.pair i).map v v).swap by rw [h] <;> rfl]
        simpa only [Prod.map,Prod.swap,back _] using reversePath d
    simpa only [back _] using transport u step path

variable {b n m : ℕ}

noncomputable def rowNet (x : Row b n m) (φ : ℚ ↪o ℚ) :=
  all x.2.2.1 (scaled φ ∘ segment x)

def readRanks (x : Row b n m) (φ : ℚ ↪o ℚ) :=
  (liveRanks x).image fun i : ℕ => φ (i : ℚ)

theorem readRanks_eq (x : Row b n m) (φ : ℚ ↪o ℚ) :
    readRanks x φ = univ.image (fun i : Pins x.1 (Fin m) =>
      φ ((x.2.2.2.2 (token x.1 i)).val : ℚ)) := by
  rw [readRanks,liveRanks,image_image] <;> rfl

theorem forest_safe {p : I → V × V} [Finite I] (w : I → Score)
    (h : Acyclic p (fun _ => True)) : Safe (all p w) := by
  intro t _
  apply (free_iff _ _).mpr
  intro i _ _ path
  exact h i trivial (transport id (fun j hj => direct j ⟨trivial,hj.2.2⟩) path)

theorem canonical_maps (x : Row b n m) (φ : ℚ ↪o ℚ) :
    ∃ ψ : ℚ ↪o ℚ,
      (∀ i, x.1 i = true → ψ (vertexRank (canonical x) i : ℚ) = φ (vertexRank x i : ℚ)) ∧
      readRanks (canonical x) ψ = readRanks x φ ∧
      ∃ (f : Equiv.Perm (Fin n)) (g : Equiv.Perm (Fin m)),
        (∀ i, Same ((x.2.2.1 i).map (Sum.map id f) (Sum.map id f))
          ((canonical x).2.2.1 (g i))) ∧
        ∀ i, scaled ψ (segment (canonical x) (g i)) = scaled φ (segment x i) := by
  have h := canonical_label x
  unfold label at h
  obtain ⟨f,g,eq⟩ := (key_eq _ _ _ _ _ _).mp h
  have same := (agrees_iff (Summary.Bits.decode (canonical x)) (Summary.Bits.decode x) f g).mpr eq
  let y := canonical x
  let e := reindexPins (canonical_flags x).1.symm g
  let raw := fun i : Pins x.1 (Fin m) => ((y.2.2.2.2 (token y.1 (e i))).val : ℚ)
  let val := fun i : Pins x.1 (Fin m) => φ ((x.2.2.2.2 (token x.1 i)).val : ℚ)
  have cmp (i j) : raw i ≤ raw j ↔ val i ≤ val j := by
    unfold raw val
    rw [φ.le_iff_le,Nat.cast_le,Nat.cast_le]
    change y.2.2.2.2 (token y.1 (e i)) ≤ y.2.2.2.2 (token y.1 (e j)) ↔
      x.2.2.2.2 (token x.1 i) ≤ x.2.2.2.2 (token x.1 j)
    rw [← pin_le y,← pin_le x]
    unfold e
    rw [reindex_token,reindex_token,same.2.2.2.2]
  obtain ⟨ψ,hψ⟩ := Piece.align raw val cmp
  have pin (i : Pins x.1 (Fin m)) :
      ψ ((y.2.2.2.2 ((token x.1 i).map id g)).val : ℚ) = val i := by
    have H := hψ i
    unfold raw e at H
    rw [reindex_token] at H
    exact H
  refine ⟨ψ,fun i hi => pin (.inl ⟨i,hi⟩),?_,?_⟩
  · rw [readRanks_eq,readRanks_eq]
    have image : univ.image e = univ := by
      ext i
      exact iff_of_true (mem_image.mpr ⟨e.symm i,mem_univ _,e.apply_symm_apply _⟩) (mem_univ _)
    rw [← image,image_image]
    exact image_congr (fun i _ => hψ i)
  let a : Vertex b n → Vertex b n := Sum.map id f
  have inj : Function.Injective a := by
    rintro (i|i) (j|j) h <;> simp [a] at h ⊢ <;> assumption
  have sur : Function.Surjective a := by
    rintro (i|i)
    · exact ⟨.inl i,rfl⟩
    · exact ⟨.inr (f.symm i),by simp [a]⟩
  refine ⟨f,g,?_,?_⟩
  · intro i
    apply same_of_incidence
    intro z
    obtain ⟨z,rfl⟩ := sur z
    change (a (x.2.2.1 i).1 = a z ∨ a (x.2.2.1 i).2 = a z) ↔ _
    rw [inj.eq_iff,inj.eq_iff]
    exact (decide_eq_decide.mp (same.2.2.1 i z)).symm
  · intro i
    have bit : y.2.2.2.1 (g i) = x.2.2.2.1 i := same.2.2.2.1 i
    have rank : ψ ((y.2.2.2.2 (.inr (g i))).val : ℚ) =
        φ ((x.2.2.2.2 (.inr i)).val : ℚ) := pin (.inr i)
    change toLex (ψ ((y.2.2.2.2 (.inr (g i))).val : ℚ),!y.2.2.2.1 (g i)) =
      toLex (φ ((x.2.2.2.2 (.inr i)).val : ℚ),!x.2.2.2.1 i)
    rw [bit,rank]

theorem canonical_scale (x : Row b n m) (φ : ℚ ↪o ℚ) :
    ∃ ψ : ℚ ↪o ℚ,
      (∀ i, x.1 i = true → ψ (vertexRank (canonical x) i : ℚ) = φ (vertexRank x i : ℚ)) ∧
      readRanks (canonical x) ψ = readRanks x φ ∧
      ∀ s : B → Fin b, cuts (rowNet (canonical x) ψ) (side s n) =
        cuts (rowNet x φ) (side s n) := by
  obtain ⟨ψ,bag,image,f,g,ends,score⟩ := canonical_maps x φ
  refine ⟨ψ,bag,image,fun s => ?_⟩
  symm
  let a : Vertex b n → Vertex b n := Sum.map id f
  have inj : Function.Injective a := by
    rintro (i|i) (j|j) h <;> simp [a] at h ⊢ <;> assumption
  exact rename_cuts _ _ _ _ a g inj (fun _ => rfl) (fun _ _ => trivial)
    (fun j _ => ⟨g.symm j,trivial,g.apply_symm_apply _⟩) ends score

end URMForestLift.Reduction.Cut
#print axioms URMForestLift.Reduction.Cut.rename_cuts
#print axioms URMForestLift.Reduction.Cut.readRanks_eq
#print axioms URMForestLift.Reduction.Cut.forest_safe
#print axioms URMForestLift.Reduction.Cut.canonical_maps
#print axioms URMForestLift.Reduction.Cut.canonical_scale
