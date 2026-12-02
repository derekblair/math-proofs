import Mathproofs.Combinatorics.TournamentDiameterFourExtremeLarge

/-! Sharp actual signed-star embedding, the zero-arm radius-two case. -/
namespace Sumner.DiameterFour

open Sumner.MedianOrders (Tournament inPool outPool)
open Sumner.SignedWing (WingVertex WingArc AttachmentWitness)

variable {V : Type*} [DecidableEq V]
variable (A : V → V → Prop) [DecidableRel A]

abbrev StarHeartArc : Unit → Unit → Prop := fun _ _ => False
abbrev starDemand (n : ℕ) : Unit → ℕ := fun _ => n

/-- In an actual tournament, some vertex meets both signed star quotas.
    The zero-quota cases are included rather than assumed nonzero. -/
theorem signed_star_center (T : Tournament A) (host : Finset V) (I O : ℕ)
    (nontrivial : 0 < I+O) (size : 2*(I+O) ≤ host.card) :
    ∃ c ∈ host, I ≤ (inPool A host c).card ∧ O ≤ (outPool A host c).card := by
  let BI := host.filter (fun c => (inPool A host c).card < I)
  let BO := host.filter (fun c => (outPool A host c).card < O)
  have countI : BI.card ≤ 2*I-1 := by
    by_cases hI : 0 < I
    · exact card_low_indegree_subset A T host BI I hI
        (fun _ h => (Finset.mem_filter.mp h).1) (fun _ h => (Finset.mem_filter.mp h).2)
    · have hz : I = 0 := by omega
      simp [BI,hz]
  have countO : BO.card ≤ 2*O-1 := by
    by_cases hO : 0 < O
    · exact card_low_outdegree_subset A T host BO O hO
        (fun _ h => (Finset.mem_filter.mp h).1) (fun _ h => (Finset.mem_filter.mp h).2)
    · have hz : O = 0 := by omega
      simp [BO,hz]
  have h := Finset.card_union_le BI BO
  have room : (BI ∪ BO).card < host.card := by omega
  obtain ⟨c,hc,good⟩ := Finset.exists_mem_notMem_of_card_lt_card room
  have ngI : ¬ (inPool A host c).card < I := fun h =>
    good (Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hc,h⟩)))
  have ngO : ¬ (outPool A host c).card < O := fun h =>
    good (Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hc,h⟩)))
  exact ⟨c,hc,by omega,by omega⟩

/-- Every nontrivial signed star has an actual arc-preserving embedding
    at Sumner's bound, and in every larger finite tournament. -/
theorem signed_star_host_embedding (T : Tournament A) (host : Finset V) (I O : ℕ)
    (nontrivial : 0 < I+O) (size : 2*(I+O) ≤ host.card) :
    ∃ F : WingVertex (starDemand I) (starDemand O) ↪ ↥host,
      ∀ p q, WingArc StarHeartArc (starDemand I) (starDemand O) p q →
        A (F p).val (F q).val := by
  obtain ⟨c,hc,hI,hO⟩ := signed_star_center A T host I O nontrivial size
  obtain ⟨S,hS,cS⟩ := Finset.exists_subset_card_eq hI
  obtain ⟨Q,hQ,cQ⟩ := Finset.exists_subset_card_eq hO
  let e : Unit ↪ V := ⟨fun _ => c,by intro p q _; exact Subsingleton.elim p q⟩
  let Fs : Unit → Finset V := fun _ => S
  let Fq : Unit → Finset V := fun _ => Q
  have sInfo (z : V) (hz : z ∈ S) : z ∈ host ∧ A z c :=
    Finset.mem_filter.mp (hS hz)
  have qInfo (z : V) (hz : z ∈ Q) : z ∈ host ∧ A c z :=
    Finset.mem_filter.mp (hQ hz)
  have both : Disjoint S Q := by
    refine Finset.disjoint_left.mpr ?_
    intro z hz hw
    exact T.asymm (sInfo z hz).2 (qInfo z hw).2
  have W : AttachmentWitness A StarHeartArc host (starDemand I) (starDemand O) :=
    ⟨e,Fs,Fq,fun _ => hc,fun _ _ h => h.elim,
      fun _ => cS,fun _ => cQ,fun _ z hz => sInfo z hz,fun _ z hz => qInfo z hz,
      (fun {_ _} h => (h (Subsingleton.elim _ _)).elim),
      (fun {_ _} h => (h (Subsingleton.elim _ _)).elim),
      (fun _ _ => both),
      (fun _ _ hz => T.irrefl c (sInfo c hz).2),
      (fun _ _ hz => T.irrefl c (qInfo c hz).2)⟩
  exact W.toEmbedding

#print axioms Sumner.DiameterFour.signed_star_center
#print axioms Sumner.DiameterFour.signed_star_host_embedding

end Sumner.DiameterFour
