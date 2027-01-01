import MathProofs.DyadicRank.MomentTicketMixed

/-! The blank trace may have arbitrarily many extensions. For a
fixed middle across a cut, only traces containing that middle matter. -/
noncomputable section
namespace DyadicRank.MomentTicket
open Finset
open Route (Input)
variable {n c q : ℕ} {N : Input n} {L T : Finset (Fin n)} {a : Fin n}

def incident (N : Input n) (L : Finset (Fin n)) (a : Fin n) :=
  (L.filter fun x => a ∈ N x).image fun x => (N x).toFinset

def extensions (N : Input n) (L T X : Finset (Fin n)) :=
  (L.image fun x => (N x).toFinset).filter fun Y => Y ∩ T = X

def Few (N : Input n) (c : ℕ) (L T : Finset (Fin n)) :=
  ∀ X ∈ MomentTrace.rows N L T, X.Nonempty → (extensions N L T X).card ≤ c

theorem across (hc : Few N c L T) (hq : (MomentTrace.rows N L T).card ≤ q) (ha : a ∈ T) :
    (incident N L a).card ≤ q*c := by
  let F := (MomentTrace.rows N L T).filter fun X => a ∈ X
  have hs : incident N L a ⊆ F.biUnion (extensions N L T) := by
    intro Y hY
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hY
    obtain ⟨hl,he⟩ := mem_filter.mp hx
    refine mem_biUnion.mpr ⟨(N x).toFinset ∩ T,mem_filter.mpr
      ⟨mem_image_of_mem _ hl,mem_inter.mpr ⟨List.mem_toFinset.mpr he,ha⟩⟩,?_⟩
    exact mem_filter.mpr ⟨mem_image_of_mem _ hl,rfl⟩
  have hf : F.card ≤ q := (card_filter_le _ _).trans hq
  calc
    _ ≤ (F.biUnion (extensions N L T)).card := card_le_card hs
    _ ≤ ∑ X ∈ F, (extensions N L T X).card := card_biUnion_le
    _ ≤ ∑ _X ∈ F, c := sum_le_sum fun X hX =>
      hc X (mem_filter.mp hX).1 ⟨a,(mem_filter.mp hX).2⟩
    _ = F.card*c := by rw [sum_const,Nat.nsmul_eq_mul]
    _ ≤ _ := Nat.mul_le_mul_right _ hf

theorem incident_union (N : Input n) (L T : Finset (Fin n)) (a : Fin n) :
    incident N (L ∪ T) a = incident N L a ∪ incident N T a := by
  ext Y
  simp only [incident,mem_image,mem_filter,mem_union]
  constructor
  · rintro ⟨x,⟨hx,ha⟩,he⟩
    exact hx.elim (fun h => Or.inl ⟨x,⟨h,ha⟩,he⟩) (fun h => Or.inr ⟨x,⟨h,ha⟩,he⟩)
  · rintro (⟨x,⟨hx,ha⟩,he⟩|⟨x,⟨hx,ha⟩,he⟩)
    · exact ⟨x,⟨Or.inl hx,ha⟩,he⟩
    · exact ⟨x,⟨Or.inr hx,ha⟩,he⟩

theorem incident_full (hu : MomentTwin.Undirected N) (a : Fin n) :
    MomentTrace.rows N (N a).toFinset univ = incident N univ a := by
  have he : (univ.filter fun x => a ∈ N x) = (N a).toFinset := hu.column a
  simp only [incident,he,MomentTrace.rows,inter_univ]

end DyadicRank.MomentTicket
