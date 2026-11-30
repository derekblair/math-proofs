import HubBlockPack

namespace StrongCliqueWeighted
variable {V : Type*}

def HubBlock.triple (w : HubBlock V) : V × V × V :=
  (w.a,w.h,w.b)

/-- Reinsert the reserved connectors exactly on the forced sublist while
preserving every endpoint triple and the order of the connectors. -/
theorem align_hub_connectors (forced : (V × V × V) → Bool) :
    ∀ (t : List (V × V × V)) (s : List (V × (V × V × V) × V)),
      s.map (fun y ↦ y.2.1) = t.filter forced →
      ∃ w : List (HubBlock V),
        w.map HubBlock.triple = t ∧ hubConnectors w = blockEndWord s ∧
        ∀ x ∈ w, (forced x.triple = false ∧ x.extra = none) ∨
          ∃ a b, (a,x.triple,b) ∈ s ∧ x.extra = some (a,b) := by
  intro t
  induction t with
  | nil =>
    intro s hs
    have h : s = [] := by simpa using hs
    subst s
    exact ⟨[],rfl,rfl,by simp⟩
  | cons x t ih =>
    intro s hs
    rcases x with ⟨a,h,b⟩
    cases hf : forced (a,h,b) with
    | false =>
      have htail : s.map (fun y ↦ y.2.1) = t.filter forced := by simpa [hf] using hs
      obtain ⟨w,ht,hz,hw⟩ := ih s htail
      let x : HubBlock V := ⟨a,h,b,none⟩
      refine ⟨x::w,by simp [x,HubBlock.triple,ht],?_,?_⟩
      · simpa [hubConnectors,x,HubBlock.outside] using hz
      · intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · exact Or.inl ⟨hf,rfl⟩
        · exact hw _ hy
    | true =>
      cases s with
      | nil => simp [hf] at hs
      | cons z s =>
        have hs' : z.2.1 = (a,h,b) ∧ s.map (fun y ↦ y.2.1) = t.filter forced := by
          simpa [hf] using hs
        obtain ⟨w,ht,hz,hw⟩ := ih s hs'.2
        let x : HubBlock V := ⟨a,h,b,some (z.1,z.2.2)⟩
        refine ⟨x::w,by simp [x,HubBlock.triple,ht],?_,?_⟩
        · change z.1::z.2.2::hubConnectors w = z.1::z.2.2::blockEndWord s
          rw [hz]
        · intro y hy
          rcases List.mem_cons.mp hy with rfl | hy
          · refine Or.inr ⟨z.1,z.2.2,?_,rfl⟩
            rw [show x.triple = z.2.1 from hs'.1.symm]
            exact List.mem_cons_self
          · rcases hw y hy with ho | ⟨i,j,hij,he⟩
            · exact Or.inl ho
            · exact Or.inr ⟨i,j,List.mem_cons_of_mem _ hij,he⟩

theorem hubEndpoints_of_triples (w : List (HubBlock V)) :
    hubEndpoints w = blockEndWord (w.map HubBlock.triple) := by
  induction w with
  | nil => rfl
  | cons x t ih =>
    change x.a::x.b::hubEndpoints t = x.a::x.b::blockEndWord (t.map HubBlock.triple)
    rw [ih]

theorem hubCenters_of_triples (w : List (HubBlock V)) :
    w.map HubBlock.h = (w.map HubBlock.triple).map (fun x ↦ x.2.1) := by
  rw [List.map_map]
  rfl

#print axioms align_hub_connectors
end StrongCliqueWeighted
