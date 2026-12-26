import MathProofs.ATSPCore.Join

/-! Matching and path-cover feasible sets form a Cartesian product once
the physical cut, active ports, links and endpoint pins have been fixed. -/
noncomputable section
namespace ATSPCore
open Finset Equiv
open scoped Classical
variable {V I : Type} [Fintype V]

structure Branch (P : Parts V) (A : Finset I) (W : Finset (I × I))
    (B : Finset (V × V)) : Prop where
  small : W.card ≤ A.card-1
  spans : Spans A W
  few : B.card ≤ W.card
  proper : Proper P B

def Assigned (N : Network V I) (P : Parts V) (A : Finset I) (W : Finset (I × I))
    (B : Finset (V × V)) (c : ℤ) :=
  ∃ m f, Matching N P m f ∧ Active m A ∧ (∀ e ∈ W, Forced P m f B e.1 e.2) ∧
    matchCost N P m f ≤ c

def Routed (N : Network V I) (P : Parts V) (B : Finset (V × V)) (d : ℤ) :=
  ∃ g, Cover N P B g ∧ coverCost N P g ≤ d

def SplitCost (N : Network V I) (S : Finset V) (L : ℕ) (z : ℤ) :=
  ∃ (P : Parts V), ∃ A W B, P.Shape S L ∧ Branch P A W B ∧
    ∃ c d, Assigned N P A W B c ∧ Routed N P B d ∧ c+d ≤ z

variable {P : Parts V} {A : Finset I} {W : Finset (I × I)} {B : Finset (V × V)}
  {N : Network V I} {S : Finset V} {E : V → V → Prop} {D w : V → V → ℤ}
  {L : ℕ} {c d : ℤ} [Nontrivial V]

theorem combine_components (hd : starts E S (L+1) = ∅)
    (hw : (N.overlay w S E D).represents w)
    (shape : P.Shape S L) (br : Branch P A W B)
    (a : Assigned (N.overlay w S E D) P A W B c)
    (b : Routed (N.overlay w S E D) P B d) :
    ∃ τ : Perm V, Tour τ ∧ tourCost w τ ≤ c+d := by
  obtain ⟨m,f,h,ha,forced,hc⟩ := a
  obtain ⟨g,r,he⟩ := b
  obtain ⟨σ,eq,eq'⟩ := join_bijections h.bij r.bij
  have mat := h.replace eq
  have valid : (N.overlay w S E D).valid m σ := by
    intro x
    by_cases hx : x ∈ P.R
    · exact mat.valid x hx
    have hy := mem_rows.mpr hx
    rw [h.marks x hx,eq' x hy,Network.allowed]
    exact r.direct x hy
  have root (x) (hx : x ∈ P.rows) : ∃ e ∈ P.exits, Route P.rows σ e x := by
    obtain ⟨e,hp,p⟩ := r.rooted x hx
    exact ⟨e,hp,p.change eq'⟩
  have covers := matching_covered shape hd mat root
  have pins : ∀ e ∈ B, Route P.rows σ e.1 e.2 := fun e t => (r.pins e t).change eq'
  have links := fun e he => forced_link mat pins eq (forced e he)
  have conn := pinned_connected ha covers br.spans links
  apply (exact_relaxation hw _).mpr
  exact ⟨m,σ,valid,conn,(joined_cost h eq eq').trans_le (add_le_add hc he)⟩

/-- Exact decomposition, with no compatibility test between the two
component outputs after the branch is selected. -/
theorem split_exact (hd : starts E S (L+1) = ∅)
    (big : (L+1) * (univ \ S).card < S.card)
    (hw : (N.overlay w S E D).represents w) (z : ℤ) :
    SplitCost (N.overlay w S E D) S L z ↔ ∃ τ : Perm V, Tour τ ∧ tourCost w τ ≤ z := by
  constructor
  · rintro ⟨P,A,W,B,shape,br,c,d,hc,hr,le⟩
    obtain ⟨τ,ht,hz⟩ := combine_components hd hw shape br hc hr
    exact ⟨τ,ht,hz.trans le⟩
  rintro ⟨τ,ht,hz⟩
  obtain ⟨m,hv,_,cost⟩ := lift_tour hw ht
  obtain ⟨u,i,hi⟩ := factor_exists hd big hv
  obtain ⟨P,shape,mat⟩ := physical_cut hd hv
  let A := univ.biUnion fun v => (m v).toFinset
  have active : Active m A := by
    intro j
    simp only [A,mem_biUnion,mem_univ,true_and,Option.mem_toFinset]
    rfl
  have nonempty : A.Nonempty := ⟨i,(active _).mpr ⟨u,hi⟩⟩
  obtain ⟨W,hc,links,span⟩ := small_witness ht active nonempty
  obtain ⟨B,hb,proper,paths,forced⟩ := pin_tree mat W links
  have hu : u ∈ P.R := by
    by_contra hn
    simp [mat.marks u hn] at hi
  have cover := cover_of_tour mat hv ht ⟨u,hu⟩ paths
  refine ⟨P,A,W,B,shape,⟨hc,span,hb,proper⟩,_,_,
    ⟨m,τ,mat,active,forced,le_rfl⟩,⟨τ,cover,le_rfl⟩,?_⟩
  rw [← joined_cost (σ := τ) mat (fun _ _ => rfl) (fun _ _ => rfl),cost]
  exact hz

end ATSPCore
