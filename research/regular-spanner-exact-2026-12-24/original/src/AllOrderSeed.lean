import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Tactic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
open scoped BigOperators
namespace SeedComponents
variable {V : Type*} (G : SimpleGraph V)

def vertexEquiv : V ≃ (Σ c : G.ConnectedComponent, c.supp) where
  toFun v := ⟨G.connectedComponentMk v, ⟨v,rfl⟩⟩
  invFun p := p.2.val
  left_inv _ := rfl
  right_inv := by
    rintro ⟨c,v,hv⟩
    change G.connectedComponentMk v = c at hv
    cases hv
    rfl

variable [Fintype V] [DecidableRel G.Adj]

theorem comp_card_bound (c : G.ConnectedComponent) [DecidablePred (· ∈ c.supp)] :
    2 * Nat.card c.supp ≤
      (∑ v : c.supp, G.degree v) + 2 := by
  classical
  let H := G.induce c.supp
  have hC := c.connected_toSimpleGraph.card_vert_le_card_edgeSet_add_one
  have hcard : Nat.card c.supp ≤ H.edgeFinset.card + 1 := by
    calc
      _ ≤ Nat.card H.edgeSet+1 := hC
      _ = _ := by rw [Nat.card_eq_fintype_card, H.card_edgeSet]
  have hdeg : ∀ v : c.supp, H.degree v = G.degree v := by
    intro v
    apply G.degree_induce_of_neighborSet_subset
    intro w hw
    exact (c.mem_supp_congr_adj hw).mp v.property
  have hs := H.sum_degrees_eq_twice_card_edges
  have hs' : (∑ v : c.supp, H.degree v) = ∑ v : c.supp, G.degree v :=
    Finset.sum_congr rfl (fun v _ => hdeg v)
  rw [hs'] at hs
  omega

theorem card_le_edges_add_components :
    Fintype.card V ≤ G.edgeFinset.card + Nat.card G.ConnectedComponent := by
  classical
  let : Fintype G.ConnectedComponent := Fintype.ofFinite _
  have hcard : Fintype.card V = ∑ c : G.ConnectedComponent, Fintype.card c.supp := by
    rw [Fintype.card_congr (vertexEquiv G), Fintype.card_sigma]
  have hsum : (∑ v : V, G.degree v) =
       ∑ c : G.ConnectedComponent, ∑ v : c.supp, G.degree v := by
    have he := Fintype.sum_equiv (vertexEquiv G) (fun v => G.degree v)
      (fun p => G.degree p.2.val) (fun _ => rfl)
    rw [Fintype.sum_sigma] at he
    exact he
  have H := Finset.sum_le_sum (s:= (Finset.univ : Finset G.ConnectedComponent))
      (fun c _ => comp_card_bound G c)
  simp_rw [Nat.card_eq_fintype_card] at H
  rw [← Finset.mul_sum, ← hcard, Finset.sum_add_distrib, ← hsum,
    G.sum_degrees_eq_twice_card_edges, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at H
  -- normalize instance-independent component cardinalities
  rw [← Nat.card_eq_fintype_card (α := G.ConnectedComponent)] at H
  norm_num at H
  rw [Nat.card_eq_fintype_card]
  omega
#print axioms vertexEquiv
#print axioms comp_card_bound
#print axioms card_le_edges_add_components

theorem card_le_edges_add_cover (S : Finset V)
    (hcover : ∀ c : G.ConnectedComponent, ∃ v ∈ S, G.connectedComponentMk v = c) :
    Fintype.card V ≤ G.edgeFinset.card + S.card := by
  classical
  let : Fintype G.ConnectedComponent := Fintype.ofFinite _
  have himage : S.image G.connectedComponentMk = Finset.univ := by
    ext c
    simp only [Finset.mem_image, Finset.mem_univ, iff_true]
    exact hcover c
  have hcard : Nat.card G.ConnectedComponent ≤ S.card := by
    have h := Finset.card_image_le (s:=S) (f:=G.connectedComponentMk)
    rw [himage, Finset.card_univ, ← Nat.card_eq_fintype_card] at h
    exact h
  have h := card_le_edges_add_components G
  omega
#print axioms card_le_edges_add_cover
end SeedComponents
namespace SeedTwoHub
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

def hubNeighbors (a b : V) : Finset V := (G.neighborFinset a).erase b
def outside (a b : V) : Finset V := ((Finset.univ : Finset V).erase a).erase b
def common (a b : V) : Finset V := hubNeighbors G a b ∩ hubNeighbors G b a
def residual (a b : V) : Finset V := outside a b \ (hubNeighbors G a b ∪ hubNeighbors G b a)
def hubEdge (a b : V) : ℕ := if G.Adj a b then 1 else 0

theorem erasedNeighbors (a b : V) (hab : a≠b) :
    (G.deleteIncidenceSet a).neighborFinset b = hubNeighbors G b a := by
  ext w
  simp [hubNeighbors, SimpleGraph.deleteIncidenceSet_adj, Ne.symm hab, and_comm]

theorem hubNeighbors_card (a b : V) :
    (hubNeighbors G a b).card + hubEdge G a b = G.degree a := by
  unfold hubNeighbors hubEdge
  by_cases h : G.Adj a b
  · have hm := (G.mem_neighborFinset a b).mpr h
    rw [ite_eq_left h,Finset.card_erase_of_mem hm, G.card_neighborFinset_eq_degree]
    have hp : 0<G.degree a := by
      rw [← G.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨b,hm⟩
    omega
  · have hn : b ∉ G.neighborFinset a := fun hm => h ((G.mem_neighborFinset a b).mp hm)
    rw [ite_eq_right h,Finset.erase_eq_of_notMem hn, G.card_neighborFinset_eq_degree]
    simp

theorem hubNeighbors_subset (a b : V) :
    hubNeighbors G a b ⊆ outside a b := by
  intro w hw
  have hw' := Finset.mem_erase.mp hw
  have ha : w≠a := by
    intro he
    subst w
    exact G.notMem_neighborFinset_self a hw'.2
  simp [outside,hw'.1,ha]

theorem hubNeighbors_subset_swap (a b : V) :
    hubNeighbors G b a ⊆ outside a b := by
  intro w hw
  have hw' := Finset.mem_erase.mp hw
  have hb : w≠b := by
    intro he
    subst w
    exact G.notMem_neighborFinset_self b hw'.2
  simp [outside,hw'.1,hb]

theorem outside_card (a b : V) (hab : a≠b) :
    (outside a b).card+2=Fintype.card V := by
  unfold outside
  have h1 : a ∈ (Finset.univ : Finset V) := Finset.mem_univ a
  have h2 : b ∈ (Finset.univ : Finset V).erase a := by simp [Ne.symm hab]
  rw [Finset.card_erase_of_mem h2, Finset.card_erase_of_mem h1, Finset.card_univ]
  have hp : 0<((Finset.univ : Finset V).erase a).card := Finset.card_pos.mpr ⟨b,h2⟩
  rw [Finset.card_erase_of_mem h1,Finset.card_univ] at hp
  omega

theorem twoHubEdgeIdentity (a b : V) (hab : a≠b) :
    G.edgeFinset.card + (residual G a b).card+2 =
      ((G.deleteIncidenceSet a).deleteIncidenceSet b).edgeFinset.card +
        Fintype.card V+(common G a b).card+hubEdge G a b := by
  let H := G.deleteIncidenceSet a
  have h1 := G.card_edgeFinset_deleteIncidenceSet a
  have h2 := H.card_edgeFinset_deleteIncidenceSet b
  have h3 : G.degree a≤G.edgeFinset.card := G.degree_le_card_edgeFinset a
  have h4 : H.degree b≤H.edgeFinset.card := H.degree_le_card_edgeFinset b
  have h5 : H.degree b=(hubNeighbors G b a).card := by
    rw [← H.card_neighborFinset_eq_degree b]
    exact congrArg Finset.card (erasedNeighbors G a b hab)
  have h6 := hubNeighbors_card G a b
  have h7 := Finset.card_union_add_card_inter (hubNeighbors G a b) (hubNeighbors G b a)
  have h8 := Finset.card_sdiff_add_card_eq_card
    (Finset.union_subset (hubNeighbors_subset G a b) (hubNeighbors_subset_swap G a b))
  have h9 := outside_card a b hab
  change (G.deleteIncidenceSet a).edgeFinset.card = G.edgeFinset.card-G.degree a at h1
  change H.edgeFinset.card = G.edgeFinset.card-G.degree a at h1
  change (H.deleteIncidenceSet b).edgeFinset.card = H.edgeFinset.card-H.degree b at h2
  unfold residual common
  change G.edgeFinset.card + (outside a b \ (hubNeighbors G a b ∪ hubNeighbors G b a)).card+2 =
    (H.deleteIncidenceSet b).edgeFinset.card+Fintype.card V+
      (hubNeighbors G a b ∩ hubNeighbors G b a).card+hubEdge G a b
  omega
#print axioms erasedNeighbors
#print axioms hubNeighbors_card
#print axioms twoHubEdgeIdentity


def wing (a b : V) : Finset V := hubNeighbors G a b \ hubNeighbors G b a

theorem wing_mem (a b w : V) (hw : w∈ wing G a b) :
    w≠a ∧ w≠b ∧ G.Adj w a ∧ ¬G.Adj w b := by
  have ho := hubNeighbors_subset G a b (Finset.mem_sdiff.mp hw).1
  have hb := (Finset.mem_erase.mp ho).1
  have ha := (Finset.mem_erase.mp (Finset.mem_erase.mp ho).2).1
  refine ⟨ha,hb,?_,?_⟩
  · exact ((G.mem_neighborFinset a w).mp (Finset.mem_erase.mp (Finset.mem_sdiff.mp hw).1).2).symm
  · intro h
    exact (Finset.mem_sdiff.mp hw).2 (Finset.mem_erase.mpr ⟨ha,(G.mem_neighborFinset b w).mpr h.symm⟩)

theorem wing_card_lower (d : ℕ) (a b : V) (hab : a≠b)
    (hr : (residual G a b).card=0) (hcap : G.degree b+d+2≤Fintype.card V) :
    d+hubEdge G a b≤(wing G a b).card := by
  have h1 := hubNeighbors_card G b a
  have h2 := Finset.card_union_add_card_inter (hubNeighbors G a b) (hubNeighbors G b a)
  have h3 := Finset.card_sdiff_add_card_eq_card (Finset.union_subset
    (hubNeighbors_subset G a b) (hubNeighbors_subset_swap G a b))
  have h4 := Finset.card_sdiff_add_card_eq_card
    (t:=hubNeighbors G a b) (s:=hubNeighbors G a b ∩ hubNeighbors G b a) Finset.inter_subset_left
  have h5 : hubNeighbors G a b \ (hubNeighbors G a b ∩ hubNeighbors G b a) = wing G a b := by
    ext w
    simp [wing]
  rw [h5] at h4
  have h6 := outside_card a b hab
  have h7 : hubEdge G b a=hubEdge G a b := by simp [hubEdge, G.adj_comm]
  unfold residual at hr
  omega

#print axioms wing_mem
#print axioms wing_card_lower

theorem residual_mem (a b r : V) (hr : r∈residual G a b) :
    r≠a ∧ r≠b ∧ ¬G.Adj r a ∧ ¬G.Adj r b := by
  have hr' := Finset.mem_sdiff.mp hr
  have hrout := Finset.mem_erase.mp hr'.1
  have hrb : r≠b := hrout.1
  have hra : r≠a := (Finset.mem_erase.mp hrout.2).1
  have hnA : r∉hubNeighbors G a b := fun h => hr'.2 (Finset.mem_union_left _ h)
  have hnB : r∉hubNeighbors G b a := fun h => hr'.2 (Finset.mem_union_right _ h)
  exact ⟨hra,hrb,
    fun h => hnA (Finset.mem_erase.mpr ⟨hrb,(G.mem_neighborFinset a r).mpr h.symm⟩),
    fun h => hnB (Finset.mem_erase.mpr ⟨hra,(G.mem_neighborFinset b r).mpr h.symm⟩)⟩

theorem residual_far (F : SimpleGraph V)
    (hseed : ∀ v w, v≠w → ¬ F.Adj v w →
      G.Adj v w ∨ ∃ z, G.Adj v z ∧ G.Adj z w)
    (a b r w : V) (hr : r∈residual G a b) (hwa : w≠a) (hwb : w≠b)
    (hcomp : ((G.deleteIncidenceSet a).deleteIncidenceSet b).connectedComponentMk r ≠
      ((G.deleteIncidenceSet a).deleteIncidenceSet b).connectedComponentMk w) :
    F.Adj r w := by
  let H := (G.deleteIncidenceSet a).deleteIncidenceSet b
  obtain ⟨hra,hrb,hna,hnb⟩ := residual_mem G a b r hr
  have hxy : r≠w := fun he => hcomp (congrArg H.connectedComponentMk he)
  by_contra hn
  rcases hseed r w hxy hn with he|⟨z,h1,h2⟩
  · have hH : H.Adj r w := SimpleGraph.deleteIncidenceSet_adj.mpr
      ⟨SimpleGraph.deleteIncidenceSet_adj.mpr ⟨he,hra,hwa⟩,hrb,hwb⟩
    exact hcomp (SimpleGraph.ConnectedComponent.sound hH.reachable)
  · have hza : z≠a := fun h=>hna (h ▸ h1)
    have hzb : z≠b := fun h=>hnb (h ▸ h1)
    have hH1 : H.Adj r z := SimpleGraph.deleteIncidenceSet_adj.mpr
      ⟨SimpleGraph.deleteIncidenceSet_adj.mpr ⟨h1,hra,hza⟩,hrb,hzb⟩
    have hH2 : H.Adj z w := SimpleGraph.deleteIncidenceSet_adj.mpr
      ⟨SimpleGraph.deleteIncidenceSet_adj.mpr ⟨h2,hza,hwa⟩,hzb,hwb⟩
    exact hcomp (SimpleGraph.ConnectedComponent.sound (hH1.reachable.trans hH2.reachable))

theorem residual_connected (F : SimpleGraph V) [DecidableRel F.Adj] (d : ℕ)
    (hseed : ∀ v w, v≠w → ¬ F.Adj v w →
      G.Adj v w ∨ ∃ z, G.Adj v z ∧ G.Adj z w)
    (hf : ∀ v, F.degree v≤d) (hn : 2*d+3≤Fintype.card V)
    (a b r s : V) (hab : a≠b) (hr : r∈residual G a b) (hs : s∈residual G a b) :
    ((G.deleteIncidenceSet a).deleteIncidenceSet b).connectedComponentMk r =
      ((G.deleteIncidenceSet a).deleteIncidenceSet b).connectedComponentMk s := by
  classical
  let H := (G.deleteIncidenceSet a).deleteIncidenceSet b
  by_contra hneq
  have hc : outside a b ⊆ F.neighborFinset r ∪ F.neighborFinset s := by
    intro w hw
    have hwb := (Finset.mem_erase.mp hw).1
    have hwa := (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).1
    by_cases he : H.connectedComponentMk r=H.connectedComponentMk w
    · have he' : H.connectedComponentMk s≠H.connectedComponentMk w :=
        fun h=>hneq (he.trans h.symm)
      exact Finset.mem_union_right _ ((F.mem_neighborFinset s w).mpr
        (residual_far G F hseed a b s w hs hwa hwb he'))
    · exact Finset.mem_union_left _ ((F.mem_neighborFinset r w).mpr
        (residual_far G F hseed a b r w hr hwa hwb he))
  have h := Finset.card_le_card hc
  have hU := Finset.card_union_le (F.neighborFinset r) (F.neighborFinset s)
  rw [F.card_neighborFinset_eq_degree,F.card_neighborFinset_eq_degree] at hU
  have hO := outside_card a b hab
  have hfr := hf r
  have hfs := hf s
  omega

#print axioms residual_mem
#print axioms residual_far
#print axioms residual_connected

theorem wing_residual_card_lower (d : ℕ) (a b : V) (hab : a≠b)
    (hcap : G.degree b+d+2≤Fintype.card V) :
    d+hubEdge G a b≤(wing G a b ∪ residual G a b).card := by
  have he : wing G a b ∪ residual G a b = outside a b \ hubNeighbors G b a := by
    ext w
    simp only [wing,residual,Finset.mem_sdiff,Finset.mem_union]
    have hsub := hubNeighbors_subset G a b
    constructor
    · rintro (⟨hA,hnB⟩|⟨hO,hn⟩)
      · exact ⟨hsub hA,hnB⟩
      · exact ⟨hO,fun hB=>hn (Or.inr hB)⟩
    · rintro ⟨hO,hnB⟩
      by_cases hA : w∈hubNeighbors G a b
      · exact Or.inl ⟨hA,hnB⟩
      · exact Or.inr ⟨hO,fun h=>h.elim hA hnB⟩
  rw [he]
  have h := Finset.card_sdiff_add_card_eq_card (hubNeighbors_subset_swap G a b)
  have hO := outside_card a b hab
  have hD := hubNeighbors_card G b a
  have hE : hubEdge G b a=hubEdge G a b := by simp [hubEdge,G.adj_comm]
  omega

theorem wing_far (F : SimpleGraph V)
    (hseed : ∀ v w, v≠w → ¬ F.Adj v w →
      G.Adj v w ∨ ∃ z, G.Adj v z ∧ G.Adj z w)
    (a b x y : V) (hx : x∈wing G a b) (hy : y∈wing G b a)
    (hcomp : ((G.deleteIncidenceSet a).deleteIncidenceSet b).connectedComponentMk x ≠
      ((G.deleteIncidenceSet a).deleteIncidenceSet b).connectedComponentMk y) :
    F.Adj x y := by
  let H := (G.deleteIncidenceSet a).deleteIncidenceSet b
  have hH : ∀ {v w}, G.Adj v w → v≠a → v≠b → w≠a → w≠b → H.Adj v w := by
    intro v w hv hva hvb hwa hwb
    exact SimpleGraph.deleteIncidenceSet_adj.mpr ⟨SimpleGraph.deleteIncidenceSet_adj.mpr ⟨hv,hva,hwa⟩,hvb,hwb⟩
  obtain ⟨hxa,hxb,hxA,hxB⟩ := wing_mem G a b x hx
  obtain ⟨hyb,hya,hyB,hyA⟩ := wing_mem G b a y hy
  by_contra hn
  have hxy : x≠y := fun h => hcomp (congrArg H.connectedComponentMk h)
  rcases hseed x y hxy hn with he|⟨z,h1,h2⟩
  · exact hcomp (SimpleGraph.ConnectedComponent.sound (hH he hxa hxb hya hyb).reachable)
  · have hza : z≠a := fun h =>hyA (h ▸ h2.symm)
    have hzb : z≠b := fun h =>hxB (h ▸ h1)
    exact hcomp (SimpleGraph.ConnectedComponent.sound ((hH h1 hxa hxb hza hzb).reachable.trans
      (hH h2 hza hzb hya hyb).reachable))

theorem wing_component_mixed (F : SimpleGraph V) [DecidableRel F.Adj] (d : ℕ)
    (hseed : ∀ v w, v≠w → ¬ F.Adj v w →
      G.Adj v w ∨ ∃ z, G.Adj v z ∧ G.Adj z w)
    (hf : ∀ v, F.degree v≤d) (a b u : V) (hab : a≠b)
    (hcap : G.degree a+d+2≤Fintype.card V) (hu : u∈wing G a b)
    (hnC : ∀ z∈common G a b, ((G.deleteIncidenceSet a).deleteIncidenceSet b).connectedComponentMk u ≠
      ((G.deleteIncidenceSet a).deleteIncidenceSet b).connectedComponentMk z)
    (hnR : ∀ z∈residual G a b, ((G.deleteIncidenceSet a).deleteIncidenceSet b).connectedComponentMk u ≠
      ((G.deleteIncidenceSet a).deleteIncidenceSet b).connectedComponentMk z) :
    ∃ y∈wing G b a, ((G.deleteIncidenceSet a).deleteIncidenceSet b).connectedComponentMk u =
      ((G.deleteIncidenceSet a).deleteIncidenceSet b).connectedComponentMk y := by
  classical
  let H := (G.deleteIncidenceSet a).deleteIncidenceSet b
  have hsR : residual G b a = residual G a b := by ext w; simp [residual,outside,and_comm,or_comm]
  have hsE : hubEdge G b a = hubEdge G a b := by simp [hubEdge,G.adj_comm]
  have hbN := wing_residual_card_lower G d b a hab.symm hcap
  rw [hsR,hsE] at hbN
  obtain ⟨hua,hub,huA,huB⟩ := wing_mem G a b u hu
  by_contra hn
  push Not at hn
  have hsub : wing G b a ∪ residual G a b ⊆ F.neighborFinset u := by
    intro y hy
    rcases Finset.mem_union.mp hy with hy|hy
    · exact (F.mem_neighborFinset u y).mpr (wing_far G F hseed a b u y hu hy (hn y hy))
    · exact (F.mem_neighborFinset u y).mpr (residual_far G F hseed a b y u hy hua hub (Ne.symm (hnR y hy))).symm
  have hcard := Finset.card_le_card hsub
  rw [F.card_neighborFinset_eq_degree] at hcard
  have hfu := hf u
  have hab0 : ¬G.Adj a b := by
    by_contra he
    simp [hubEdge,he] at hbN
    omega
  have hfb : F.Adj u b := by
    by_contra hnF
    rcases hseed u b hub hnF with he|⟨z,h1,h2⟩
    · exact huB he
    · have hza : z≠a := fun h =>hab0 (h ▸ h2)
      have hzb : z≠b := fun h =>huB (h ▸ h1)
      have hm : z∈hubNeighbors G b a := Finset.mem_erase.mpr ⟨hza,(G.mem_neighborFinset b z).mpr h2.symm⟩
      have hH1 : H.Adj u z := SimpleGraph.deleteIncidenceSet_adj.mpr
        ⟨SimpleGraph.deleteIncidenceSet_adj.mpr ⟨h1,hua,hza⟩,hub,hzb⟩
      have hh := SimpleGraph.ConnectedComponent.sound hH1.reachable
      by_cases hz : z∈common G a b
      · exact hnC z hz hh
      · have hzB : z∈wing G b a := Finset.mem_sdiff.mpr ⟨hm,fun hmA => hz (Finset.mem_inter.mpr ⟨hmA,hm⟩)⟩
        exact hn z hzB hh
  have hbnot : b∉wing G b a ∪ residual G a b := by
    intro hb
    rcases Finset.mem_union.mp hb with hb|hb
    · exact (wing_mem G b a b hb).1 rfl
    · exact (residual_mem G a b b hb).2.1 rfl
  have hs : insert b (wing G b a ∪ residual G a b)⊆F.neighborFinset u := Finset.insert_subset_iff.mpr ⟨(F.mem_neighborFinset u b).mpr hfb,hsub⟩
  have ht := Finset.card_le_card hs
  rw [Finset.card_insert_of_notMem hbnot,F.card_neighborFinset_eq_degree] at ht
  omega
#print axioms wing_residual_card_lower
#print axioms wing_far
#print axioms wing_component_mixed

theorem residual_has_outside_wing (F : SimpleGraph V) [DecidableRel F.Adj] (d : ℕ)
    (hseed : ∀ v w, v≠w → ¬ F.Adj v w →
      G.Adj v w ∨ ∃ z, G.Adj v z ∧ G.Adj z w)
    (hf : ∀ v, F.degree v≤d) (hn : 2*d+3≤Fintype.card V)
    (a b r : V) (hab : a≠b) (hr : r∈residual G a b)
    (hR : (residual G a b).card≤d) :
    ∃ v, v≠a ∧ v≠b ∧ v∉residual G a b ∧
      ((G.deleteIncidenceSet a).deleteIncidenceSet b).connectedComponentMk r =
      ((G.deleteIncidenceSet a).deleteIncidenceSet b).connectedComponentMk v := by
  classical
  let H := (G.deleteIncidenceSet a).deleteIncidenceSet b
  by_contra hn'
  push Not at hn'
  have hclosed : ∀ p∈residual G a b, ∀ w, G.Adj p w → w∈residual G a b := by
    intro p hp w hw
    obtain ⟨hpa,hpb,hna,hnb⟩ := residual_mem G a b p hp
    have hwa : w≠a := fun h=>hna (h ▸ hw)
    have hwb : w≠b := fun h=>hnb (h ▸ hw)
    have hH : H.Adj p w := SimpleGraph.deleteIncidenceSet_adj.mpr
      ⟨SimpleGraph.deleteIncidenceSet_adj.mpr ⟨hw,hpa,hwa⟩,hpb,hwb⟩
    have hcomp := (residual_connected G F d hseed hf hn a b r p hab hr hp).trans
      (SimpleGraph.ConnectedComponent.sound hH.reachable)
    by_contra hwR
    exact hn' w hwa hwb hwR hcomp
  have hcover : (Finset.univ : Finset V)⊆residual G a b ∪ F.neighborFinset r := by
    intro w _
    by_cases hw : w∈residual G a b
    · exact Finset.mem_union_left _ hw
    · have hrw : r≠w := fun h=>hw (h ▸ hr)
      have hfw : F.Adj r w := by
        by_contra hf'
        rcases hseed r w hrw hf' with he|⟨z,h1,h2⟩
        · exact hw (hclosed r hr w he)
        · exact hw (hclosed z (hclosed r hr z h1) w h2)
      exact Finset.mem_union_right _ ((F.mem_neighborFinset r w).mpr hfw)
  have h := Finset.card_le_card hcover
  have hU := Finset.card_union_le (residual G a b) (F.neighborFinset r)
  rw [Finset.card_univ] at h
  rw [F.card_neighborFinset_eq_degree] at hU
  have hfr := hf r
  omega
#print axioms residual_has_outside_wing

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem deleteHubComm (a b : V) :
    (G.deleteIncidenceSet a).deleteIncidenceSet b = (G.deleteIncidenceSet b).deleteIncidenceSet a := by
  ext v w
  simp only [SimpleGraph.deleteIncidenceSet_adj]
  tauto

theorem outside_partition (a b w : V) (hwa : w≠a) (hwb : w≠b) :
    w∈wing G a b ∨ w∈wing G b a ∨ w∈common G a b ∨ w∈residual G a b := by
  have hwo : w∈outside a b := by simp [outside,hwa,hwb]
  simp only [wing,common,residual,Finset.mem_sdiff,Finset.mem_inter,Finset.mem_union]
  tauto

theorem mixedComponent (F : SimpleGraph V) [DecidableRel F.Adj] (d : ℕ)
    (hseed : ∀ v w, v≠w → ¬ F.Adj v w →
      G.Adj v w ∨ ∃ z, G.Adj v z ∧ G.Adj z w)
    (hf : ∀ v, F.degree v≤d) (a b : V) (hab : a≠b)
    (hcap : ∀ v, G.degree v+d+2≤Fintype.card V)
    (letH : SimpleGraph V)
    (hH : letH = (G.deleteIncidenceSet a).deleteIncidenceSet b)
    (c : letH.ConnectedComponent)
    (hna : letH.connectedComponentMk a≠c) (hnb : letH.connectedComponentMk b≠c)
    (hnC : ∀ z∈common G a b, letH.connectedComponentMk z≠c)
    (hnR : ∀ z∈residual G a b, letH.connectedComponentMk z≠c) :
    (∃ w∈wing G a b, letH.connectedComponentMk w=c) ∧
    (∃ x∈wing G b a, letH.connectedComponentMk x=c) := by
  subst letH
  let H := (G.deleteIncidenceSet a).deleteIncidenceSet b
  obtain ⟨u,hu⟩ := c.exists_rep
  have hua : u≠a := fun h=>hna (h ▸ hu)
  have hub : u≠b := fun h=>hnb (h ▸ hu)
  rcases outside_partition G a b u hua hub with hw|hx|hc|hr
  · refine ⟨⟨u,hw,hu⟩,?_⟩
    obtain ⟨y,hy,hey⟩ := wing_component_mixed G F d hseed hf a b u hab (hcap a) hw
      (fun z hz he=>hnC z hz (he.symm.trans hu)) (fun z hz he=>hnR z hz (he.symm.trans hu))
    exact ⟨y,hy,hey.symm.trans hu⟩
  · refine ⟨?_,⟨u,hx,hu⟩⟩
    have hsR : residual G b a = residual G a b := by ext w; simp [residual,outside,and_comm,or_comm]
    have hsC : common G b a = common G a b := by simp [common,Finset.inter_comm]
    have hswap := wing_component_mixed G F d hseed hf b a u hab.symm (hcap b) hx
    rw [hsC,hsR,←deleteHubComm G a b] at hswap
    obtain ⟨y,hy,hey⟩ := hswap
      (fun z hz he=>hnC z hz (he.symm.trans hu)) (fun z hz he=>hnR z hz (he.symm.trans hu))
    exact ⟨y,hy,hey.symm.trans hu⟩
  · exact False.elim (hnC u hc hu)
  · exact False.elim (hnR u hr hu)

#print axioms mixedComponent

theorem pairCoverOriented (F : SimpleGraph V) [DecidableRel F.Adj] (d : ℕ)
    (hseed : ∀ v w, v≠w → ¬ F.Adj v w →
      G.Adj v w ∨ ∃ z, G.Adj v z ∧ G.Adj z w)
    (hf : ∀ v, F.degree v≤d) (hn : 2*d+3≤Fintype.card V)
    (a b r y : V) (hab : a≠b) (hr : r∈residual G a b)
    (hcap : ∀ v, G.degree v+d+2≤Fintype.card V)
    (hy : y∈wing G a b)
    (hyR : ((G.deleteIncidenceSet a).deleteIncidenceSet b).connectedComponentMk y ≠
      ((G.deleteIncidenceSet a).deleteIncidenceSet b).connectedComponentMk r)
    (hq : ∃ z∈common G a b ∪ wing G b a,
      ((G.deleteIncidenceSet a).deleteIncidenceSet b).connectedComponentMk r =
      ((G.deleteIncidenceSet a).deleteIncidenceSet b).connectedComponentMk z) :
    2*Fintype.card V+hubEdge G a b≤G.edgeFinset.card+d+5 := by
  classical
  let H := (G.deleteIncidenceSet a).deleteIncidenceSet b
  let C := common G a b
  let R := residual G a b
  let S := insert a (insert b (insert y (C ∪ (F.neighborFinset y \ R))))
  obtain ⟨hya,hyb,_,_⟩ := wing_mem G a b y hy
  have hRsub : R⊆F.neighborFinset y := by
    intro z hz
    have he := residual_connected G F d hseed hf hn a b r z hab hr hz
    exact (F.mem_neighborFinset y z).mpr
      (residual_far G F hseed a b z y hz hya hyb (fun he' =>hyR (he'.symm.trans he.symm))).symm
  have hBnotR : ∀ z∈wing G b a, z∉R := by
    intro z hz hzR
    exact (Finset.mem_sdiff.mp hzR).2 (Finset.mem_union_right _ (Finset.mem_sdiff.mp hz).1)
  have hcover : ∀ c : H.ConnectedComponent, ∃ v∈S, H.connectedComponentMk v=c := by
    intro c
    by_cases ha : H.connectedComponentMk a=c
    · exact ⟨a,by simp [S],ha⟩
    by_cases hb : H.connectedComponentMk b=c
    · exact ⟨b,by simp [S],hb⟩
    by_cases hy' : H.connectedComponentMk y=c
    · exact ⟨y,by simp [S],hy'⟩
    by_cases hC' : ∃ z∈C, H.connectedComponentMk z=c
    · obtain ⟨z,hz,hzc⟩ := hC'
      exact ⟨z,by simp [S,hz],hzc⟩
    have hz : ∃ z∈wing G b a, H.connectedComponentMk z=c := by
      by_cases hr' : H.connectedComponentMk r=c
      · obtain ⟨z,hz,hzc⟩ := hq
        rcases Finset.mem_union.mp hz with hz|hz
        · exact False.elim (hC' ⟨z,hz,hzc.symm.trans hr'⟩)
        · exact ⟨z,hz,hzc.symm.trans hr'⟩
      · have hnR : ∀ z∈R, H.connectedComponentMk z≠c := by
          intro z hz he
          exact hr' ((residual_connected G F d hseed hf hn a b r z hab hr hz).trans he)
        exact (mixedComponent G F d hseed hf a b hab hcap H rfl c ha hb
          (fun z hz he=>hC' ⟨z,hz,he⟩) hnR).2
    obtain ⟨z,hz,hzc⟩ := hz
    have hF := wing_far G F hseed a b y z hy hz (fun he=>hy' (he.trans hzc))
    have hzF := (F.mem_neighborFinset y z).mpr hF
    have hnR := hBnotR z hz
    exact ⟨z,by simp [S,hzF,hnR],hzc⟩
  have hsize : S.card+R.card≤C.card+d+3 := by
    have h1 := Finset.card_insert_le a (insert b (insert y (C ∪ (F.neighborFinset y \ R))))
    have h2 := Finset.card_insert_le b (insert y (C ∪ (F.neighborFinset y \ R)))
    have h3 := Finset.card_insert_le y (C ∪ (F.neighborFinset y \ R))
    have h4 := Finset.card_union_le C (F.neighborFinset y \ R)
    have h5 := Finset.card_sdiff_add_card_eq_card hRsub
    rw [F.card_neighborFinset_eq_degree] at h5
    have h6 := hf y
    change (insert a (insert b (insert y (C ∪ (F.neighborFinset y \ R))))).card+R.card≤C.card+d+3
    omega
  have he := SeedComponents.card_le_edges_add_cover H S hcover
  have hid := twoHubEdgeIdentity G a b hab
  change G.edgeFinset.card+R.card+2 = H.edgeFinset.card+Fintype.card V+C.card+hubEdge G a b at hid
  omega

#print axioms pairCoverOriented

theorem pairNonempty (F : SimpleGraph V) [DecidableRel F.Adj] (d : ℕ)
    (hseed : ∀ v w, v≠w → ¬ F.Adj v w →
      G.Adj v w ∨ ∃ z, G.Adj v z ∧ G.Adj z w)
    (hf : ∀ v, F.degree v≤d) (hn : 2*d+3≤Fintype.card V)
    (a b r : V) (hab : a≠b) (hr : r∈residual G a b)
    (hR : (residual G a b).card≤d) (hcap : ∀ v, G.degree v+d+2≤Fintype.card V) :
    2*Fintype.card V+hubEdge G a b≤G.edgeFinset.card+d+5 := by
  classical
  let H := (G.deleteIncidenceSet a).deleteIncidenceSet b
  let C := common G a b
  let R := residual G a b
  by_cases hmix : ∃ c : H.ConnectedComponent,
    H.connectedComponentMk a≠c ∧ H.connectedComponentMk b≠c ∧
    (∀ z∈C, H.connectedComponentMk z≠c) ∧ (∀ z∈R, H.connectedComponentMk z≠c)
  · obtain ⟨c,ha,hb,hc,hrc⟩ := hmix
    obtain ⟨⟨w,hw,hwc⟩,⟨x,hx,hxc⟩⟩ := mixedComponent G F d hseed hf a b hab hcap H rfl c ha hb hc hrc
    have hwr : H.connectedComponentMk w≠H.connectedComponentMk r :=
      fun he=>hrc r hr (he.symm.trans hwc)
    have hxr : H.connectedComponentMk x≠H.connectedComponentMk r :=
      fun he=>hrc r hr (he.symm.trans hxc)
    obtain ⟨z,hza,hzb,hzR,hzc⟩ := residual_has_outside_wing G F d hseed hf hn a b r hab hr hR
    rcases outside_partition G a b z hza hzb with hzW|hzX|hzC|hzR'
    · have hsR : residual G b a = residual G a b := by ext v; simp [residual,outside,and_comm,or_comm]
      have hsC : common G b a = common G a b := by simp [common,Finset.inter_comm]
      have hsE : hubEdge G b a = hubEdge G a b := by simp [hubEdge,G.adj_comm]
      have he := pairCoverOriented G F d hseed hf hn b a r x hab.symm (by rw [hsR]; exact hr)
        hcap hx
      rw [←deleteHubComm G a b,hsC,hsE] at he
      exact he hxr ⟨z,Finset.mem_union_right _ hzW,hzc⟩
    · exact pairCoverOriented G F d hseed hf hn a b r w hab hr hcap hw hwr
        ⟨z,Finset.mem_union_right _ hzX,hzc⟩
    · exact pairCoverOriented G F d hseed hf hn a b r w hab hr hcap hw hwr
        ⟨z,Finset.mem_union_left _ hzC,hzc⟩
    · exact False.elim (hzR hzR')
  · let S := insert a (insert b (insert r C))
    have hcover : ∀ c : H.ConnectedComponent, ∃ v∈S, H.connectedComponentMk v=c := by
      intro c
      by_cases ha : H.connectedComponentMk a=c
      · exact ⟨a,by simp [S],ha⟩
      by_cases hb : H.connectedComponentMk b=c
      · exact ⟨b,by simp [S],hb⟩
      by_cases hr' : H.connectedComponentMk r=c
      · exact ⟨r,by simp [S],hr'⟩
      by_cases hc : ∃ z∈C, H.connectedComponentMk z=c
      · obtain ⟨z,hz,hzc⟩ := hc
        exact ⟨z,by simp [S,hz],hzc⟩
      · exact False.elim (hmix ⟨c,ha,hb,
          fun z hz he=>hc ⟨z,hz,he⟩,fun z hz he=>hr'
            ((residual_connected G F d hseed hf hn a b r z hab hr hz).trans he)⟩)
    have hsize : S.card≤C.card+3 := by
      have h1 := Finset.card_insert_le a (insert b (insert r C))
      have h2 := Finset.card_insert_le b (insert r C)
      have h3 := Finset.card_insert_le r C
      change (insert a (insert b (insert r C))).card≤C.card+3
      omega
    have he := SeedComponents.card_le_edges_add_cover H S hcover
    have hid := twoHubEdgeIdentity G a b hab
    change G.edgeFinset.card+R.card+2 = H.edgeFinset.card+Fintype.card V+C.card+hubEdge G a b at hid
    change R.card≤d at hR
    omega
#print axioms pairNonempty
theorem residualEmptyCase (F : SimpleGraph V) [DecidableRel F.Adj] (d : ℕ)
    (hd : 0<d) (hseed : ∀ v w, v≠w → ¬ F.Adj v w →
      G.Adj v w ∨ ∃ z, G.Adj v z ∧ G.Adj z w)
    (hf : ∀ v, F.degree v≤d)
    (a b : V) (hab : a≠b) (hr : (residual G a b).card=0)
    (hcap : ∀ v, G.degree v+d+2≤Fintype.card V) :
    2*Fintype.card V+hubEdge G a b ≤ G.edgeFinset.card+d+5 := by
  classical
  let H := (G.deleteIncidenceSet a).deleteIncidenceSet b
  let A := wing G a b
  let B := wing G b a
  let C := common G a b
  have haN : d+hubEdge G a b≤A.card := wing_card_lower G d a b hab hr (hcap b)
  have hr' : (residual G b a).card=0 := by
    have hswap : residual G b a = residual G a b := by
      ext w
      simp [residual,outside,and_comm,or_comm]
    rw [hswap]
    exact hr
  have hbN : d+hubEdge G a b≤B.card := by
    have h := wing_card_lower G d b a hab.symm hr' (hcap a)
    simpa [hubEdge,G.adj_comm] using h
  have hc : ∀ w, w≠a → w≠b → w∈A ∨ w∈B ∨ w∈C := by
    intro w hwa hwb
    have hz : residual G a b = ∅ := Finset.card_eq_zero.mp hr
    have hwo : w∈outside a b := by simp [outside,hwa,hwb]
    have hu : w∈hubNeighbors G a b ∪ hubNeighbors G b a := by
      by_contra hn
      have hm : w∈residual G a b := Finset.mem_sdiff.mpr ⟨hwo,hn⟩
      simp [hz] at hm
    simp only [Finset.mem_union] at hu
    unfold A B C wing common
    simp only [Finset.mem_sdiff,Finset.mem_inter]
    tauto
  have hH : ∀ {v w}, G.Adj v w → v≠a → v≠b → w≠a → w≠b → H.Adj v w := by
    intro v w hv hva hvb hwa hwb
    exact SimpleGraph.deleteIncidenceSet_adj.mpr ⟨SimpleGraph.deleteIncidenceSet_adj.mpr ⟨hv,hva,hwa⟩,hvb,hwb⟩
  have hfar : ∀ x∈A, ∀ y∈B, H.connectedComponentMk x≠H.connectedComponentMk y →
      F.Adj x y := by
    intro x hx y hy hneq
    obtain ⟨hxa,hxb,hxA,hxB⟩ := wing_mem G a b x hx
    obtain ⟨hyb,hya,hyB,hyA⟩ := wing_mem G b a y hy
    by_contra hn
    have hxy : x≠y := fun h => hneq (congrArg H.connectedComponentMk h)
    rcases hseed x y hxy hn with he|⟨z,h1,h2⟩
    · exact hneq (SimpleGraph.ConnectedComponent.sound (hH he hxa hxb hya hyb).reachable)
    · have hza : z≠a := fun h =>hyA (h ▸ h2.symm)
      have hzb : z≠b := fun h =>hxB (h ▸ h1)
      exact hneq ((SimpleGraph.ConnectedComponent.sound (hH h1 hxa hxb hza hzb).reachable).trans
        (SimpleGraph.ConnectedComponent.sound (hH h2 hza hzb hya hyb).reachable))
  have hBpos : 0<B.card := by omega
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0<A.card by omega)
  have hnonmono : ∀ x∈A, (∀ z∈C, H.connectedComponentMk x≠H.connectedComponentMk z) → ∃ y∈B, H.connectedComponentMk x=H.connectedComponentMk y := by
    intro u hu hnC
    by_contra hn
    push Not at hn
    have hsub : B⊆F.neighborFinset u := fun y hy => (F.mem_neighborFinset u y).mpr (hfar u hu y hy (hn y hy))
    have hcard := Finset.card_le_card hsub
    rw [F.card_neighborFinset_eq_degree] at hcard
    have hfu := hf u
    have hab0 : ¬G.Adj a b := by
      by_contra he
      simp [hubEdge,he] at hbN
      omega
    obtain ⟨hua,hub,huA,huB⟩ := wing_mem G a b u hu
    have hfb : F.Adj u b := by
      by_contra hnF
      rcases hseed u b hub hnF with he|⟨z,h1,h2⟩
      · exact huB he
      · have hza : z≠a := fun h =>hab0 (h ▸ h2)
        have hzb : z≠b := fun h =>huB (h ▸ h1)
        have hm : z∈hubNeighbors G b a := Finset.mem_erase.mpr ⟨hza,(G.mem_neighborFinset b z).mpr h2.symm⟩
        have hh := SimpleGraph.ConnectedComponent.sound (hH h1 hua hub hza hzb).reachable
        by_cases hz : z∈C
        · exact hnC z hz hh
        · have hzB : z∈B := Finset.mem_sdiff.mpr ⟨hm,fun hmA => hz (Finset.mem_inter.mpr ⟨hmA,hm⟩)⟩
          exact hn z hzB hh
    have hbnot : b∉B := fun hb => (wing_mem G b a b hb).1 rfl
    have hs : insert b B⊆F.neighborFinset u := Finset.insert_subset_iff.mpr ⟨(F.mem_neighborFinset u b).mpr hfb,hsub⟩
    have ht := Finset.card_le_card hs
    rw [Finset.card_insert_of_notMem hbnot,F.card_neighborFinset_eq_degree] at ht
    omega

  let S := insert a (insert b (insert x (C ∪ F.neighborFinset x)))
  have hcover : ∀ c : H.ConnectedComponent, ∃ v∈S, H.connectedComponentMk v=c := by
    intro c
    by_cases ha : H.connectedComponentMk a=c
    · exact ⟨a,by simp [S],ha⟩
    by_cases hb : H.connectedComponentMk b=c
    · exact ⟨b,by simp [S],hb⟩
    by_cases hx' : H.connectedComponentMk x=c
    · exact ⟨x,by simp [S],hx'⟩
    by_cases hC' : ∃ z∈C, H.connectedComponentMk z=c
    · obtain ⟨z,hz,hzc⟩ := hC'
      exact ⟨z,by simp [S,hz],hzc⟩
    obtain ⟨u,hu⟩ := c.exists_rep
    have hua : u≠a := fun h=>ha (h ▸ hu)
    have hub : u≠b := fun h=>hb (h ▸ hu)
    have hy : ∃ y∈B, H.connectedComponentMk y=c := by
      rcases hc u hua hub with hw|hw|hw
      · obtain ⟨y,hy,hey⟩ := hnonmono u hw (fun z hz he=>hC' ⟨z,hz,he.symm.trans hu⟩)
        exact ⟨y,hy,hey.symm.trans hu⟩
      · exact ⟨u,hw,hu⟩
      · exact False.elim (hC' ⟨u,hw,hu⟩)
    obtain ⟨y,hy,hyc⟩ := hy
    have hfy := hfar x hx y hy (fun he=>hx' (he.trans hyc))
    have hmy := (F.mem_neighborFinset x y).mpr hfy
    exact ⟨y,by simp [S,hmy],hyc⟩
  have hsize : S.card≤C.card+d+3 := by
    have h1 := Finset.card_insert_le a (insert b (insert x (C ∪ F.neighborFinset x)))
    have h2 := Finset.card_insert_le b (insert x (C ∪ F.neighborFinset x))
    have h3 := Finset.card_insert_le x (C ∪ F.neighborFinset x)
    have h4 := Finset.card_union_le C (F.neighborFinset x)
    have h5 := hf x
    rw [F.card_neighborFinset_eq_degree] at h4
    change (insert a (insert b (insert x (C ∪ F.neighborFinset x)))).card≤C.card+d+3
    omega
  have he := SeedComponents.card_le_edges_add_cover H S hcover
  have hid := twoHubEdgeIdentity G a b hab
  change G.edgeFinset.card+(residual G a b).card+2 = H.edgeFinset.card+Fintype.card V+C.card+hubEdge G a b at hid
  omega
#print axioms residualEmptyCase

theorem pairBound (F : SimpleGraph V) [DecidableRel F.Adj] (d : ℕ)
    (hd : 0<d) (hseed : ∀ v w, v≠w → ¬ F.Adj v w →
      G.Adj v w ∨ ∃ z, G.Adj v z ∧ G.Adj z w)
    (hf : ∀ v, F.degree v≤d) (hn : 2*d+3≤Fintype.card V)
    (a b : V) (hab : a≠b) (hR : (residual G a b).card≤d)
    (hcap : ∀ v, G.degree v+d+2≤Fintype.card V) :
    2*Fintype.card V+hubEdge G a b≤G.edgeFinset.card+d+5 := by
  by_cases h : (residual G a b).card=0
  · exact residualEmptyCase G F d hd hseed hf a b hab h hcap
  · obtain ⟨r,hr⟩ := Finset.card_pos.mp (show 0<(residual G a b).card by omega)
    exact pairNonempty G F d hseed hf hn a b r hab hr hR hcap

theorem degreeTwoBound (F : SimpleGraph V) [DecidableRel F.Adj] (d : ℕ)
    (hd : 0<d) (hseed : ∀ v w, v≠w → ¬ F.Adj v w →
      G.Adj v w ∨ ∃ z, G.Adj v z ∧ G.Adj z w)
    (hf : ∀ v, F.degree v≤d) (hn : 2*d+3≤Fintype.card V)
    (v : V) (hv : G.degree v=2)
    (hcap : ∀ v, G.degree v+d+2≤Fintype.card V) :
    2*Fintype.card V≤G.edgeFinset.card+d+5 := by
  classical
  have hN : (G.neighborFinset v).card=2 := by rw [G.card_neighborFinset_eq_degree,hv]
  obtain ⟨a,b,hab,hN⟩ := Finset.card_eq_two.mp hN
  have hva : G.Adj v a := (G.mem_neighborFinset v a).mp (by rw [hN]; simp)
  have hvb : G.Adj v b := (G.mem_neighborFinset v b).mp (by rw [hN]; simp)
  have hR : residual G a b ⊆ F.neighborFinset v := by
    intro r hr
    obtain ⟨hra,hrb,hrA,hrB⟩ := residual_mem G a b r hr
    have hvr : v≠r := fun h=>hrA (h ▸ hva)
    have hfvr : F.Adj v r := by
      by_contra hno
      rcases hseed v r hvr hno with he|⟨z,h1,h2⟩
      · have hm := (G.mem_neighborFinset v r).mpr he
        rw [hN] at hm
        simp only [Finset.mem_insert,Finset.mem_singleton] at hm
        exact hm.elim hra hrb
      · have hm := (G.mem_neighborFinset v z).mpr h1
        rw [hN] at hm
        simp only [Finset.mem_insert,Finset.mem_singleton] at hm
        rcases hm with ha|hb
        · exact hrA (ha ▸ h2.symm)
        · exact hrB (hb ▸ h2.symm)
    exact (F.mem_neighborFinset v r).mpr hfvr
  have h := Finset.card_le_card hR
  rw [F.card_neighborFinset_eq_degree] at h
  have hpair := pairBound G F d hd hseed hf hn a b hab (h.trans (hf v)) hcap
  omega

#print axioms pairBound
#print axioms degreeTwoBound
end SeedTwoHub


namespace SeedBall
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

def branch (v w : V) : Finset V :=
  insert w ((G.neighborFinset w).erase v)

def ball (v : V) : Finset V :=
  insert v ((G.neighborFinset v).biUnion (branch G v))

theorem branch_card {v w : V} (hw : w ∈ G.neighborFinset v) :
    (branch G v w).card = G.degree w := by
  have hv : v ∈ G.neighborFinset w :=
    (G.mem_neighborFinset w v).mpr ((G.mem_neighborFinset v w).mp hw).symm
  have hself : w ∉ (G.neighborFinset w).erase v := by
    intro h
    exact G.notMem_neighborFinset_self w (Finset.mem_of_mem_erase h)
  unfold branch
  rw [Finset.card_insert_of_notMem hself, Finset.card_erase_of_mem hv,
    SimpleGraph.card_neighborFinset_eq_degree]
  have hpos : 0 < G.degree w := by
    rw [← G.card_neighborFinset_eq_degree w]
    exact Finset.card_pos.mpr ⟨v,hv⟩
  omega

theorem ball_card_le (v : V) :
    (ball G v).card ≤ 1 + ∑ w ∈ G.neighborFinset v, G.degree w := by
  unfold ball
  calc
    _ ≤ ((G.neighborFinset v).biUnion (branch G v)).card + 1 :=
      Finset.card_insert_le _ _
    _ ≤ (∑ w ∈ G.neighborFinset v, (branch G v w).card) + 1 :=
      Nat.add_le_add_right Finset.card_biUnion_le 1
    _ = _ := by
      rw [Finset.sum_congr rfl (fun w hw => branch_card G hw), add_comm]

theorem adj_mem_ball {v w : V} (h : G.Adj v w) : w ∈ ball G v := by
  apply Finset.mem_insert_of_mem
  apply Finset.mem_biUnion.mpr
  exact ⟨w,(G.mem_neighborFinset v w).mpr h, Finset.mem_insert_self _ _⟩

theorem two_step_mem_ball {v w u : V} (h1 : G.Adj v u) (h2 : G.Adj u w) :
    w ∈ ball G v := by
  by_cases e : w=v
  · subst w
    exact Finset.mem_insert_self _ _
  · apply Finset.mem_insert_of_mem
    apply Finset.mem_biUnion.mpr
    exact ⟨u, (G.mem_neighborFinset v u).mpr h1,
      Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨e,(G.mem_neighborFinset u w).mpr h2⟩)⟩

theorem seed_reach_count (F : SimpleGraph V) [DecidableRel F.Adj]
    (hseed : ∀ v w, v≠w → ¬ F.Adj v w →
       G.Adj v w ∨ ∃ u, G.Adj v u ∧ G.Adj u w) (v : V) :
    Fintype.card V ≤ 1 + F.degree v + ∑ w ∈ G.neighborFinset v, G.degree w := by
  have hp : (Finset.univ : Finset V) ⊆ ball G v ∪ F.neighborFinset v := by
    intro w _
    by_cases he : v=w
    · subst w
      exact Finset.mem_union_left _ (Finset.mem_insert_self _ _)
    · by_cases hf : F.Adj v w
      · exact Finset.mem_union_right _ ((F.mem_neighborFinset v w).mpr hf)
      · rcases hseed v w he hf with ha | ⟨u,h1,h2⟩
        · exact Finset.mem_union_left _ (adj_mem_ball G ha)
        · exact Finset.mem_union_left _ (two_step_mem_ball G h1 h2)
  have hc := Finset.card_le_card hp
  have hu := Finset.card_union_le (ball G v) (F.neighborFinset v)
  rw [Finset.card_univ] at hc
  rw [F.card_neighborFinset_eq_degree v] at hu
  have hb := ball_card_le G v
  omega

#print axioms branch_card
#print axioms ball_card_le
#print axioms adj_mem_ball
#print axioms two_step_mem_ball
#print axioms seed_reach_count

omit [DecidableEq V] in
theorem neighbor_degree_sum :
    (∑ v : V, ∑ w ∈ G.neighborFinset v, G.degree w) = ∑ w : V, G.degree w ^ 2 := by
  simp_rw [SimpleGraph.neighborFinset_eq_filter, Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro w _
  calc
    (∑ v : V, if G.Adj v w then G.degree w else 0) =
        ∑ v : V, if G.Adj w v then G.degree w else 0 := by
      apply Finset.sum_congr rfl
      intro v _
      by_cases h : G.Adj v w
      · simp [h,h.symm]
      · have hn : ¬G.Adj w v := fun hh => h hh.symm
        simp [h,hn]
    _ = ∑ v ∈ G.neighborFinset w, G.degree w := by
      rw [SimpleGraph.neighborFinset_eq_filter, Finset.sum_filter]
    _ = G.degree w ^ 2 := by
      rw [Finset.sum_const, nsmul_eq_mul, G.card_neighborFinset_eq_degree w, pow_two]
      simp

theorem seed_global_count (F : SimpleGraph V) [DecidableRel F.Adj]
    (hseed : ∀ v w, v≠w → ¬ F.Adj v w →
      G.Adj v w ∨ ∃ u, G.Adj v u ∧ G.Adj u w) (d : ℕ)
    (hd : ∀ v, F.degree v ≤ d) :
    (Fintype.card V)^2 ≤ Fintype.card V*(1+d) + ∑ w : V, G.degree w^2 := by
  have h : ∀ v : V, Fintype.card V ≤ 1+d+∑ w ∈ G.neighborFinset v, G.degree w := by
    intro v
    have hv := seed_reach_count G F hseed v
    have hD := hd v
    omega
  have H := Finset.sum_le_sum (s := (Finset.univ : Finset V)) (fun v _ => h v)
  simpa [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    neighbor_degree_sum G, pow_two, Nat.mul_add, Nat.mul_one, add_assoc] using H

#print axioms neighbor_degree_sum
#print axioms seed_global_count
end SeedBall

namespace AllOrderSupport

theorem oneHubTightness (n d s eH e : ℤ) (hs : s ≤ d)
    (hh : n-2-d ≤ eH) (he : e = n-1-s+eH)
    (h : e < 2*n-2*d-2) : s=d ∧ eH=n-2-d := by omega

theorem degreeTwoArithmetic (d r C s c eps cyc t : ℤ)
    (hd : 1 ≤ d) (hr : r ≤ d) (hs : 1 ≤ s) (hC : s ≤ C)
    (heps : 0 ≤ eps) (hcyc : 0 ≤ cyc)
    (ht : t ≤ d) (ht' : s+2*(c-1-s) ≤ t)
    (hbad : max (2*d-2) (d+1)+eps+C+cyc < r+c) :
    d=3 ∧ r=3 ∧ C=1 ∧ s=1 ∧ c=3 ∧ eps=0 ∧ cyc=0 ∧ t=3 := by
  omega

theorem secondMomentOne (n : ℝ) (hn : 14 ≤ n)
    (h : n*(n-11) ≤ n*(n-14)) : False := by nlinarith

theorem secondMomentTwo (n : ℝ) (hn : 16 ≤ n)
    (h : n*(n-12) ≤ (n-1)*(n-16)) : False := by nlinarith

theorem secondMomentGeneral (n d : ℝ) (hd : 3 ≤ d)
    (hn : 4*d+6 ≤ n) (h : n*(n-10-d) ≤ (n+1-d)*(n-4*d-6)) : False := by
  have h1 : (4*d-5)*n ≤ (d-1)*(4*d+6) := by nlinarith
  have h2 : (4*d-5)*(4*d+6) ≤ (4*d-5)*n :=
    mul_le_mul_of_nonneg_left hn (by linarith)
  have h3 : (d-1)*(4*d+6) < (4*d-5)*(4*d+6) :=
    mul_lt_mul_of_pos_right (by linarith) (by linarith)
  exact (not_lt_of_ge (h2.trans h1)) h3

theorem secondMoment (n d : ℝ) (hd : d=1 ∨ d=2 ∨ 3≤d)
    (hn : 2*max (d+5) (2*d+2)+2 ≤ n)
    (h : n*(n-10-d) ≤ (n+1-d)*(n-2*max (d+5) (2*d+2)-2)) : False := by
  rcases hd with rfl | rfl | hd
  · norm_num at hn h
    exact secondMomentOne n (by linarith) (by nlinarith)
  · norm_num at hn h
    exact secondMomentTwo n (by linarith) (by nlinarith)
  · have hM : max (d+5) (2*d+2)=2*d+2 := max_eq_right (by linarith)
    rw [hM] at hn h
    exact secondMomentGeneral n d hd (by linarith) (by nlinarith)

#print axioms oneHubTightness
#print axioms degreeTwoArithmetic
#print axioms secondMomentOne
#print axioms secondMomentTwo
#print axioms secondMomentGeneral
#print axioms secondMoment
end AllOrderSupport

namespace SeedBall
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem minDegreeThreeBound (G F : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel F.Adj]
    (d : ℕ) (hd : 1≤d)
    (hseed : ∀ v w, v≠w → ¬ F.Adj v w →
      G.Adj v w ∨ ∃ u, G.Adj v u ∧ G.Adj u w)
    (hf : ∀ v, F.degree v≤d) (hmin : ∀ v, 3≤G.degree v)
    (hmax : ∀ v, G.degree v+d+2≤Fintype.card V) :
    2*Fintype.card V ≤ G.edgeFinset.card + max (d+5) (2*d+2) := by
  by_contra! hbad
  let n : ℝ := Fintype.card V
  let e : ℝ := G.edgeFinset.card
  let M : ℝ := max ((d:ℝ)+5) (2*(d:ℝ)+2)
  have hi : G.edgeFinset.card + max (d+5) (2*d+2)+1 ≤ 2*Fintype.card V := by omega
  have hbadR : e+M+1 ≤ 2*n := by
    dsimp [e,M,n]
    exact_mod_cast hi
  have hsum : (∑ v : V, (G.degree v:ℝ)) = 2*e := by
    dsimp [e]
    exact_mod_cast G.sum_degrees_eq_twice_card_edges
  have hex : (∑ v : V, ((G.degree v:ℝ)-3)) = 2*e-3*n := by
    rw [Finset.sum_sub_distrib, hsum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    dsimp [n]
    ring
  have hepos : 0≤2*e-3*n := by
    rw [← hex]
    exact Finset.sum_nonneg (fun v _ => sub_nonneg.mpr (by exact_mod_cast hmin v))
  have hnM : 2*M+2≤n := by linarith
  have hE : 2*e-3*n≤n-2*M-2 := by linarith
  have hM : (d:ℝ)+5 ≤ M := le_max_left _ _
  have hcoef : 0≤n+1-(d:ℝ) := by linarith
  have hglobal : n^2 ≤ n*(1+(d:ℝ)) + ∑ v : V, (G.degree v:ℝ)^2 := by
    dsimp [n]
    exact_mod_cast seed_global_count G F hseed d hf
  have hp : ∀ v : V,
      (G.degree v:ℝ)^2 ≤ (n+1-(d:ℝ))*((G.degree v:ℝ)-3)+9 := by
    intro v
    have hl : (3:ℝ)≤G.degree v := by exact_mod_cast hmin v
    have hu : (G.degree v:ℝ)+(d:ℝ)+2≤n := by
      dsimp [n]
      exact_mod_cast hmax v
    nlinarith [mul_nonneg (sub_nonneg.mpr hl)
      (show 0≤n-2-(d:ℝ)-(G.degree v:ℝ) by linarith)]
  have hq := Finset.sum_le_sum (s := (Finset.univ : Finset V)) (fun v _ => hp v)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, hex, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul] at hq
  change (∑ v : V, (G.degree v:ℝ)^2) ≤ (n+1-(d:ℝ))*(2*e-3*n)+n*9 at hq
  have hc := mul_le_mul_of_nonneg_left hE hcoef
  have hh : n*(n-10-(d:ℝ)) ≤ (n+1-(d:ℝ))*(n-2*M-2) := by nlinarith
  have hdc : (d:ℝ)=1 ∨ (d:ℝ)=2 ∨ 3≤(d:ℝ) := by
    have hdn : d=1 ∨ d=2 ∨ 3≤d := by omega
    rcases hdn with h1|h2|h3
    · left; exact_mod_cast h1
    · right; left; exact_mod_cast h2
    · right; right; exact_mod_cast h3
  exact AllOrderSupport.secondMoment n d hdc hnM hh
#print axioms minDegreeThreeBound
end SeedBall

open scoped BigOperators
namespace SeedOneHub
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G F : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel F.Adj]

theorem oneHub (d : ℕ)
    (hseed : ∀ v w, v≠w → ¬ F.Adj v w →
      G.Adj v w ∨ ∃ z, G.Adj v z ∧ G.Adj z w)
    (hdis : ∀ v w, F.Adj v w → ¬G.Adj v w)
    (hf : ∀ v, F.degree v≤d)
    (u x : V) (hxu : F.Adj x u)
    (hu : Fintype.card V≤G.degree u+d+1) :
    2*Fintype.card V≤G.edgeFinset.card+2*d+2 := by
  classical
  let H := G.deleteIncidenceSet u
  let C := H.connectedComponentMk x
  let : Fintype C.supp := Fintype.ofFinite _
  have hxne : x≠u := hxu.ne
  have hxadj : ¬G.Adj x u := hdis x u hxu
  have hxmem : x ∈ C.supp := rfl
  have hcover : (Finset.univ : Finset V) ⊆ C.supp.toFinset ∪ F.neighborFinset x := by
    intro w _
    by_cases hw : w=u
    · subst w
      exact Finset.mem_union_right _ ((F.mem_neighborFinset x u).mpr hxu)
    by_cases hxx : w=x
    · subst w
      exact Finset.mem_union_left _ (Set.mem_toFinset.mpr hxmem)
    by_cases hf' : F.Adj x w
    · exact Finset.mem_union_right _ ((F.mem_neighborFinset x w).mpr hf')
    · have hc : w∈C.supp := by
        rcases hseed x w (Ne.symm hxx) hf' with h | ⟨z,h1,h2⟩
        · have hH : H.Adj x w := SimpleGraph.deleteIncidenceSet_adj.mpr ⟨h,hxne,hw⟩
          exact (C.mem_supp_congr_adj hH).mp hxmem
        · have hz : z≠u := fun e => hxadj (e ▸ h1)
          have hH1 : H.Adj x z := SimpleGraph.deleteIncidenceSet_adj.mpr ⟨h1,hxne,hz⟩
          have hH2 : H.Adj z w := SimpleGraph.deleteIncidenceSet_adj.mpr ⟨h2,hz,hw⟩
          exact (C.mem_supp_congr_adj hH2).mp ((C.mem_supp_congr_adj hH1).mp hxmem)
      exact Finset.mem_union_left _ (Set.mem_toFinset.mpr hc)
  have hcard := Finset.card_le_card hcover
  have hUnion := Finset.card_union_le C.supp.toFinset (F.neighborFinset x)
  rw [Finset.card_univ] at hcard
  rw [F.card_neighborFinset_eq_degree x] at hUnion
  have hC : C.supp.toFinset.card ≤ H.edgeFinset.card+1 := by
    have hc := C.connected_toSimpleGraph.card_vert_le_card_edgeSet_add_one
    let emb : (H.induce C.supp).edgeSet ↪ H.edgeSet :=
      (SimpleGraph.Embedding.induce (G:=H) C.supp).mapEdgeSet
    have he : Nat.card (H.induce C.supp).edgeSet ≤ Nat.card H.edgeSet :=
      Nat.card_le_card_of_injective emb emb.injective
    calc
      C.supp.toFinset.card = Nat.card C.supp := by
        rw [Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card']
      _ ≤ Nat.card (H.induce C.supp).edgeSet+1 := hc
      _ ≤ Nat.card H.edgeSet+1 := Nat.add_le_add_right he 1
      _ = H.edgeFinset.card+1 := by rw [Nat.card_eq_fintype_card, H.card_edgeSet]
  have hdelete : H.edgeFinset.card = G.edgeFinset.card-G.degree u :=
    G.card_edgeFinset_deleteIncidenceSet u
  have hdx := hf x
  have hud : G.degree u≤G.edgeFinset.card := by
    rw [← G.card_incidenceFinset_eq_degree u]
    exact Finset.card_le_card (G.incidenceFinset_subset u)
  omega

#print axioms oneHub
end SeedOneHub

namespace SeedBall
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem noDegreeTwoBound (G F : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel F.Adj]
    (d : ℕ) (hd : 1≤d)
    (hseed : ∀ v w, v≠w → ¬ F.Adj v w →
      G.Adj v w ∨ ∃ z, G.Adj v z ∧ G.Adj z w)
    (hdis : ∀ v w, F.Adj v w → ¬G.Adj v w)
    (hf : ∀ v, F.degree v≤d) (hfpos : ∀ v, 0<F.degree v)
    (hnotTwo : ∀ v, G.degree v≠2) :
    2*Fintype.card V≤G.edgeFinset.card+max (d+5) (2*d+2) := by
  by_cases hh : ∃ u : V, Fintype.card V≤G.degree u+d+1
  · obtain ⟨u,hu⟩ := hh
    have hp : 0<(F.neighborFinset u).card := by
      rw [F.card_neighborFinset_eq_degree]
      exact hfpos u
    obtain ⟨x,hx⟩ := Finset.card_pos.mp hp
    have hxF : F.Adj x u := ((F.mem_neighborFinset u x).mp hx).symm
    have H := SeedOneHub.oneHub G F d hseed hdis hf u x hxF hu
    omega
  · have hmax : ∀ v, G.degree v+d+2≤Fintype.card V := by
      intro v
      have h : ¬ Fintype.card V≤G.degree v+d+1 := fun h => hh ⟨v,h⟩
      omega
    have hmin : ∀ v, 3≤G.degree v := by
      intro v
      have hc := seed_reach_count G F hseed v
      have hvf := hf v
      by_contra! hlt
      have hcase : G.degree v=0 ∨ G.degree v=1 := by
        have htwo := hnotTwo v
        omega
      rcases hcase with h0|h1
      · have hcard : (G.neighborFinset v).card=0 := by rw [G.card_neighborFinset_eq_degree, h0]
        have hset := Finset.card_eq_zero.mp hcard
        rw [hset, Finset.sum_empty] at hc
        exact hh ⟨v, by omega⟩
      · have hcard : (G.neighborFinset v).card=1 := by rw [G.card_neighborFinset_eq_degree,h1]
        obtain ⟨u,hu⟩ := Finset.card_eq_one.mp hcard
        rw [hu, Finset.sum_singleton] at hc
        exact hh ⟨u, by omega⟩
    exact minDegreeThreeBound G F d hd hseed hf hmin hmax
#print axioms noDegreeTwoBound
end SeedBall

namespace SeedBall
variable {V : Type*} [Fintype V] [DecidableEq V]
theorem allOrderSeedBound (G F : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel F.Adj]
    (d : ℕ) (hd : 1≤d)
    (hseed : ∀ v w, v≠w → ¬ F.Adj v w →
      G.Adj v w ∨ ∃ z, G.Adj v z ∧ G.Adj z w)
    (hdis : ∀ v w, F.Adj v w → ¬G.Adj v w)
    (hf : ∀ v, F.degree v≤d) (hfpos : ∀ v, 0<F.degree v) :
    2*Fintype.card V≤G.edgeFinset.card+max (d+5) (2*d+2) := by
  classical
  by_cases hh : ∃ u : V, Fintype.card V≤G.degree u+d+1
  · obtain ⟨u,hu⟩ := hh
    have hp : 0<(F.neighborFinset u).card := by
      rw [F.card_neighborFinset_eq_degree]
      exact hfpos u
    obtain ⟨x,hx⟩ := Finset.card_pos.mp hp
    have hxF : F.Adj x u := ((F.mem_neighborFinset u x).mp hx).symm
    have H := SeedOneHub.oneHub G F d hseed hdis hf u x hxF hu
    omega
  · have hmax : ∀ v, G.degree v+d+2≤Fintype.card V := by
      intro v
      have h : ¬ Fintype.card V≤G.degree v+d+1 := fun h => hh ⟨v,h⟩
      omega
    have hmin : ∀ v, 2≤G.degree v := by
      intro v
      have hc := seed_reach_count G F hseed v
      have hvf := hf v
      by_contra! hlt
      have hcase : G.degree v=0 ∨ G.degree v=1 := by omega
      rcases hcase with h0|h1
      · have hcard : (G.neighborFinset v).card=0 := by rw [G.card_neighborFinset_eq_degree,h0]
        have hset := Finset.card_eq_zero.mp hcard
        rw [hset, Finset.sum_empty] at hc
        exact hh ⟨v,by omega⟩
      · have hcard : (G.neighborFinset v).card=1 := by rw [G.card_neighborFinset_eq_degree,h1]
        obtain ⟨u,hu⟩ := Finset.card_eq_one.mp hcard
        rw [hu,Finset.sum_singleton] at hc
        exact hh ⟨u,by omega⟩
    by_cases hn : Fintype.card V≤2*d+2
    · have hs := Finset.sum_le_sum (s:=(Finset.univ : Finset V)) (fun v _=>hmin v)
      rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,G.sum_degrees_eq_twice_card_edges] at hs
      have hs' : 2*Fintype.card V≤2*G.edgeFinset.card := by simpa [Nat.mul_comm] using hs
      omega
    · by_cases ht : ∃ v, G.degree v=2
      · obtain ⟨v,hv⟩ := ht
        have h := SeedTwoHub.degreeTwoBound G F d hd hseed hf (by omega) v hv hmax
        omega
      · exact noDegreeTwoBound G F d hd hseed hdis hf hfpos (fun v hv=>ht ⟨v,hv⟩)
#print axioms allOrderSeedBound
end SeedBall
