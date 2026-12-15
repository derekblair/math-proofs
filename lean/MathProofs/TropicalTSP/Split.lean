import MathProofs.TropicalTSP.Capacity

/-! Partition the orders by their p-th internal vertex and the set of
vertices before it. No order is fixed within either side. -/
noncomputable section
namespace TSP
open Finset
open scoped Classical

abbrev Cut (V : Type) := Σ _ : V, Finset V

variable {V : Type} {S : Finset V} {p : ℕ}

def cuts (S : Finset V) (p : ℕ) : Finset (Cut V) :=
  S.sigma fun x => (S.erase x).powersetCard (p-1)

lemma cut_iff {z : Cut V} :
    z ∈ cuts S p ↔ z.1 ∈ S ∧ z.2 ⊆ S.erase z.1 ∧ z.2.card = p-1 := by
  rw [cuts,mem_sigma,mem_powersetCard]

lemma cuts_card (S : Finset V) (hp : 0 < p) :
    (cuts S p).card = J (S.card+1) p := by
  rw [cuts,card_sigma,pivotChoices _ _ hp,Nat.add_sub_cancel]
  calc
    _ = ∑ _x ∈ S, (S.card-1).choose (p-1) := by
      refine sum_congr rfl fun x hx => ?_
      rw [card_powersetCard,card_erase_of_mem hx]
    _ = _ := by simp

def rest (S : Finset V) (z : Cut V) := S.erase z.1 \ z.2

lemma rest_card {z : Cut V} (hz : z ∈ cuts S p) (hp : 0 < p) :
    (rest S z).card = S.card-p := by
  obtain ⟨hx,hs,he⟩ := cut_iff.mp hz
  rw [rest,card_sdiff_of_subset hs,card_erase_of_mem hx,he]
  omega

def piece (s t : V) (S : Finset V) (z : Cut V) :=
  join (routes s z.1 z.2) (routes z.1 t (rest S z))

lemma separate {l r : List V} {x : V}
    (h : l ++ x::r ∈ orders S) (hl : l.length = p-1) :
    (⟨x,l.toFinset⟩ : Cut V) ∈ cuts S p ∧ l ∈ orders l.toFinset ∧
    r ∈ orders (S.erase x \ l.toFinset) := by
  obtain ⟨nd,mem⟩ := order_spec.mp h
  rw [List.nodup_append,List.nodup_cons] at nd
  simp only [List.mem_append,List.mem_cons] at mem nd
  rw [cut_iff,order_spec,order_spec]
  simp only [List.mem_toFinset,mem_sdiff,mem_erase,List.toFinset_card_of_nodup nd.1,hl]
  refine ⟨⟨(mem x).mp (by simp),?_,trivial⟩,⟨nd.1,by simp⟩,nd.2.1.2,?_⟩
  · intro a ha
    have hl' := List.mem_toFinset.mp ha
    exact mem_erase.mpr ⟨nd.2.2 _ hl' _ (.inl rfl),(mem _).mp (.inl hl')⟩
  · intro a
    rw [← mem]
    grind

lemma combine {z : Cut V} {l r : List V}
    (h : z ∈ cuts S p) (hl : l ∈ orders z.2) (hr : r ∈ orders (rest S z)) :
    l ++ z.1::r ∈ orders S := by
  obtain ⟨hx,hs,_⟩ := cut_iff.mp h
  obtain ⟨nl,ml⟩ := order_spec.mp hl
  obtain ⟨nr,mr⟩ := order_spec.mp hr
  simp only [rest,mem_sdiff,mem_erase] at mr
  have sub (a) (ha : a ∈ z.2) := mem_erase.mp (hs ha)
  rw [order_spec,List.nodup_append,List.nodup_cons]
  simp only [List.mem_append,List.mem_cons]
  grind

lemma route_sum (s t x : V) (l r : List V) :
    (walk s t (l ++ x::r) : Bag V) = ↑(walk s x l) + ↑(walk x t r) := by
  rw [walk_append,Multiset.coe_add]

theorem decomposition (s t : V) (hp : 0 < p) (hd : p ≤ S.card) :
    routes s t S = (cuts S p).biUnion (piece s t S) := by
  ext m
  constructor
  · intro hm
    obtain ⟨l,hl,rfl⟩ := mem_routes.mp hm
    have len := order_length hl
    obtain ⟨x,r,er⟩ : ∃ x r, l.drop (p-1) = x::r := by
      cases e : l.drop (p-1) with
      | nil =>
        have h := congrArg List.length e
        simp [len] at h
        omega
      | cons => exact ⟨_,_,rfl⟩
    let a := l.take (p-1)
    have e : a ++ x::r = l := by rw [← er]; exact List.take_append_drop ..
    have al : a.length = p-1 := by simp [a,len,Nat.min_eq_left (by omega : p-1 ≤ S.card)]
    have ha : a ++ x::r ∈ orders S := by rwa [e]
    obtain ⟨hc,h₁,h₂⟩ := separate ha al
    exact mem_biUnion.mpr ⟨_,hc,mem_join.mpr ⟨_,mem_routes.mpr ⟨a,h₁,rfl⟩,
      _,mem_routes.mpr ⟨r,h₂,rfl⟩,by rw [← route_sum, e]⟩⟩
  · intro hm
    obtain ⟨z,hz,hj⟩ := mem_biUnion.mp hm
    obtain ⟨u,hu,v,hv,rfl⟩ := mem_join.mp hj
    obtain ⟨l,hl,rfl⟩ := mem_routes.mp hu
    obtain ⟨r,hr,rfl⟩ := mem_routes.mp hv
    exact mem_routes.mpr ⟨_,combine hz hl hr,route_sum ..⟩

end TSP
