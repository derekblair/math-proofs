import MathProofs.HasseJump.BagGuideRecover

/-! # Assembling the guide in a supplied component order

The empty tail contributes an ordinary tip. Each fork has the same bag
as the tip and attaches one child on the left. The proof works for any
order listing each residual component once.
-/

namespace HasseJump.Frontier.Detour.Guide
open Finset Detour

variable {n : ℕ} {G : Fin n → Fin n → Bool} {U W S : Area n} {t p : ℕ}
  {f : Area n → GuideTree n} {L : List (Area n)}

def assemble (X : Area n) (f : Area n → GuideTree n) : List (Area n) → GuideTree n
  | [] => .tip X
  | E :: K => .fork X (f E) (assemble X f K)

theorem assemble_bag (X : Area n) (f : Area n → GuideTree n) (L : List (Area n)) :
    (assemble X f L).bag = X := by cases L <;> rfl

theorem assemble_names (X : Area n) (f : Area n → GuideTree n) (L : List (Area n)) :
    (assemble X f L).names = X ∪ L.toFinset.biUnion (fun E => (f E).names) := by
  induction L with
  | nil => simp [assemble, GuideTree.names]
  | cons E K ih =>
    ext x
    simp only [assemble, GuideTree.names, ih, List.toFinset_cons, biUnion_insert, mem_union]
    tauto

theorem assemble_bags (X : Area n) (f : Area n → GuideTree n) (L : List (Area n)) :
    (assemble X f L).bags = insert X (L.toFinset.biUnion (fun E => (f E).bags)) := by
  induction L with
  | nil => simp [assemble, GuideTree.bags]
  | cons E K ih => simp [assemble, GuideTree.bags, ih]

theorem assemble_spec (sym : ∀ u v, G u v = G v u) (inside : W ⊆ U) (withinS : S ⊆ U)
    (ord : (W ∪ S).card ≤ 5*t+1) (insideF : ∀ E ∈ residual G U S, E ⊆ U)
    (nodup : L.Nodup) (list : L.toFinset = residual G U S)
    (fspec : ∀ E ∈ residual G U S, (f E).Linked ∧ (f E).Sized t p (W ∪ S) ∧
      (f E).names = E ∪ S ∧ (f E).Covers G ∧ (W ∪ S) ∩ (f E).names ⊆ (f E).bag) :
    (assemble (W ∪ S) f L).Usable G t p ∧ (assemble (W ∪ S) f L).names = U ∧
      (assemble (W ∪ S) f L).bag = W ∪ S := by
  -- A name shared by two different children belongs to S.
  have chain : ∀ K : List (Area n), K.Nodup → K.toFinset ⊆ residual G U S →
      (assemble (W ∪ S) f K).Linked ∧ (assemble (W ∪ S) f K).Sized t p (W ∪ S) := by
    intro K
    induction K with
    | nil => exact fun _ _ => ⟨trivial, Or.inl ord⟩
    | cons D K ih =>
      rw [List.nodup_cons, List.toFinset_cons]
      rintro ⟨fresh, nd⟩ sub
      have hD := sub (mem_insert_self D K.toFinset)
      have tail : K.toFinset ⊆ residual G U S := fun _ m => sub (mem_insert_of_mem m)
      obtain ⟨ld, sd, names, _, lift⟩ := fspec D hD
      obtain ⟨lk, sk⟩ := ih nd tail
      rw [assemble, GuideTree.Linked, GuideTree.Sized]
      refine ⟨⟨ld, lk, lift, by rw [assemble_bag]; exact inter_subset_left, ?_⟩, ord, sd, sk⟩
      intro x hx
      obtain ⟨xd, xk⟩ := mem_inter.mp hx
      rw [assemble_names] at xk
      rcases mem_union.mp xk with m | m
      · exact m
      obtain ⟨E, hE, xe⟩ := mem_biUnion.mp m
      rw [names] at xd
      rw [(fspec E (tail hE)).2.2.1] at xe
      by_cases xs : x ∈ S
      · exact mem_union_right _ xs
      have eq := sideOf_eq_of_mem sym xs (residual_comp hD) (residual_comp (tail hE))
        ((mem_union.mp xd).resolve_right xs) ((mem_union.mp xe).resolve_right xs)
      exact (fresh (List.mem_toFinset.mp (eq.symm ▸ hE))).elim
  obtain ⟨linked, sized⟩ := chain L nodup list.le
  have names : (assemble (W ∪ S) f L).names = U := by
    rw [assemble_names, list]
    refine le_antisymm (union_subset (union_subset inside withinS) ?_) ?_
    · intro x hx
      obtain ⟨E, hE, m⟩ := mem_biUnion.mp hx
      rw [(fspec E hE).2.2.1] at m
      exact union_subset (insideF E hE) withinS m
    intro x hx
    by_cases xs : x ∈ S
    · exact mem_union_left _ (mem_union_right _ xs)
    have hE := mem_residual (G := G) (mem_sdiff.mpr ⟨hx, xs⟩)
    refine mem_union_right _ (mem_biUnion.mpr ⟨_, hE, ?_⟩)
    rw [(fspec _ hE).2.2.1]
    exact mem_union_left _ (mem_sideOf_self xs)
  refine ⟨⟨by rw [assemble_bag]; exact ord, ?_, linked, by rw [assemble_bag]; exact sized⟩,
    names, assemble_bag _ _ _⟩
  intro u hu v hv e
  rw [names] at hu hv
  rw [assemble_bags, list]
  have cover : ∀ E ∈ residual G U S, u ∈ E ∪ S → v ∈ E ∪ S →
      ∃ q ∈ insert (W ∪ S) ((residual G U S).biUnion fun D => (f D).bags), u ∈ q ∧ v ∈ q := by
    intro E hE a b
    rw [← (fspec E hE).2.2.1] at a b
    obtain ⟨q, hq, ends⟩ := (fspec E hE).2.2.2.1 u a v b e
    exact ⟨q, mem_insert_of_mem (mem_biUnion.mpr ⟨E, hE, hq⟩), ends⟩
  by_cases us : u ∈ S
  · by_cases vs : v ∈ S
    · exact ⟨_, mem_insert_self _ _, mem_union_right _ us, mem_union_right _ vs⟩
    exact cover _ (mem_residual (mem_sdiff.mpr ⟨hv, vs⟩))
      (mem_union_right _ us) (mem_union_left _ (mem_sideOf_self vs))
  have hE := mem_residual (G := G) (mem_sdiff.mpr ⟨hu, us⟩)
  refine cover _ hE (mem_union_left _ (mem_sideOf_self us)) ?_
  by_cases vs : v ∈ S
  · exact mem_union_right _ vs
  exact mem_union_left _ (sideOf_edge sym e (mem_sideOf_self us) vs (residual_comp hE))

end HasseJump.Frontier.Detour.Guide
