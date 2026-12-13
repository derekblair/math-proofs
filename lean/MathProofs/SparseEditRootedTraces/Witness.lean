import MathProofs.SparseEditRootedTraces.Detours

/-! Localize all short edges and branch on a single recovered witness. -/
namespace SparseEdit
open Finset
noncomputable section
variable {V : Type*} [LinearOrder V] [Fintype V]

theorem hit_or_preserve {G B : Graph V} {e : Dart V} {k : ℕ} {x z : V}
    (h : z ∈ ball (G.erase e) k x) :
    z ∈ ball (B.erase e) k x ∨ ∃ u ∈ ends (G \ B), u ∈ ball G k x := by
  induction k generalizing x with
  | zero => left; simpa [ball] using h
  | succ k ih =>
    rw [ball, mem_insert, mem_biUnion] at h
    rcases h with rfl | ⟨y,hy,hz⟩
    · exact Or.inl (center ..)
    obtain ⟨hne, hg⟩ := mem_erase.mp (mem_adj.mp hy)
    by_cases hb : edge x y ∈ B
    · rcases ih hz with ha | ⟨u,hu,hh⟩
      · exact Or.inl (extend (mem_adj.mpr (mem_erase.mpr ⟨hne,hb⟩)) ha)
      · exact Or.inr ⟨u,hu,extend (mem_adj.mpr hg) hh⟩
    · exact Or.inr ⟨x,in_ends (mem_sdiff.mpr ⟨hg,hb⟩),center ..⟩

def near (G F : Graph V) (k : ℕ) := (ends F).biUnion (ball G k)

def incident (G : Graph V) (S : Finset V) := S.biUnion fun x => (adj G x).image (edge x)

theorem incident_size {G : Graph V} {d : ℕ} (hd : Bounded G d) (S : Finset V) :
    (incident G S).card ≤ S.card * d := by
  exact card_biUnion_le.trans (sum_le_card_nsmul _ _ _ (fun x _ => card_image_le.trans (hd x)))

theorem localized {G B : Graph V} {s : ℕ} (hg : Simple G) (hb : High B s) :
    short G s ⊆ incident G (near G (G \ B) (s/2)) := by
  intro e he
  obtain ⟨he,hz⟩ := mem_filter.mp he
  have heq : edge e.1 e.2 = e := canonical (hg e he)
  have ha : e.2 ∈ adj G e.1 := mem_adj.mpr (heq.symm ▸ he)
  have hl : e.1 ∈ near G (G \ B) (s/2) → e ∈ incident G (near G (G \ B) (s/2)) :=
    fun h => mem_biUnion.mpr ⟨_, h, mem_image.mpr ⟨_,ha,heq⟩⟩
  by_cases h : e ∈ B
  · obtain ⟨z,hz⟩ := hz
    obtain ⟨hx,hy⟩ := mem_inter.mp hz
    rcases hit_or_preserve (B := B) hx with hx' | ⟨u,hu,hv⟩
    · rcases hit_or_preserve (B := B) hy with hy' | ⟨u,hu,hv⟩
      · exact (hb e h ((hits_iff ..).mp ⟨z,mem_inter.mpr ⟨hx',hy'⟩⟩)).elim
      · exact mem_biUnion.mpr ⟨e.2,mem_biUnion.mpr ⟨u,hu,ball_symm hv⟩,
          mem_image.mpr ⟨e.1,reverse_adj ha,(edge_comm ..).trans heq⟩⟩
    · exact hl (mem_biUnion.mpr ⟨u,hu,ball_mono (by omega) (ball_symm hv)⟩)
  · exact hl (mem_biUnion.mpr ⟨e.1,mem_union_left _ (mem_image.mpr
      ⟨e,mem_sdiff.mpr ⟨he,h⟩,rfl⟩),center ..⟩)

theorem near_size {G : Graph V} {D : ℕ} (hd : 2 ≤ D) (hg : Bounded G (D+1))
    (F : Graph V) (k : ℕ) : (near G F k).card ≤ 2 * F.card * volume D k := by
  apply card_biUnion_le.trans
  apply (sum_le_card_nsmul _ _ _ (fun x _ => ball_size hd hg k x)).trans
  exact Nat.mul_le_mul_right _ (ends_size _)

theorem short_size {G B : Graph V} {D s : ℕ} (hd : 2 ≤ D) (hg : Bounded G (D+1))
    (hs : Simple G) (hb : High B s) :
    (short G s).card ≤ 2 * (G \ B).card * volume D (s/2) * (D+1) :=
  (card_le_card (localized hs hb)).trans
    ((incident_size hg _).trans (Nat.mul_le_mul_right _ (near_size hd hg _ _)))

def anchored (G : Graph V) (s i : ℕ) :=
  ((anchor G s ∩ short G s).toList).flatMap fun e =>
    (shortlist ((short G s).erase e) (i-1)).map (insert e)

theorem anchor_hit {G B : Graph V} {s : ℕ} (hs : 1 ≤ s) (hb : High B s)
    (hn : (short G s).Nonempty) : ∃ e ∈ anchor G s, e ∈ G \ B := by
  obtain ⟨ha,_,hx⟩ := anchor_spec hs hn
  by_contra! h
  exact hx B hb (fun e he => by
    have := h e he
    simpa [ha he] using this)

theorem anchored_mem {G B : Graph V} {s : ℕ} (hs : 1 ≤ s) (hb : High B s)
    (hi : (G \ B).Nonempty) (hw : ∀ e ∈ G \ B, Detour G s e) :
    G \ B ∈ anchored G s (G \ B).card := by
  have sub : G \ B ⊆ short G s :=
    fun e he => short_iff.mpr ⟨(mem_sdiff.mp he).1,hw e he⟩
  obtain ⟨e,ha,he⟩ := anchor_hit hs hb (hi.mono sub)
  apply List.mem_flatMap.mpr
  refine ⟨e,mem_toList.mpr (mem_inter.mpr ⟨ha,sub he⟩),List.mem_map.mpr
    ⟨(G \ B).erase e,?_,insert_erase he⟩⟩
  rw [← card_erase_of_mem he]
  exact shortlist_mem (erase_subset_erase _ sub)

theorem anchored_width (G : Graph V) (s : ℕ) {i : ℕ} (hi : 0 < i) :
    ∀ I ∈ anchored G s i, I.card ≤ i := by
  intro I h
  obtain ⟨e,_,h⟩ := List.mem_flatMap.mp h
  obtain ⟨F,hf,rfl⟩ := List.mem_map.mp h
  have hle := shortlist_width _ _ _ hf
  exact (card_insert_le ..).trans (by omega)

theorem flat_bound {α β : Type*} {L : List α} {f : α → List β} {n : ℕ}
    (h : ∀ x ∈ L, (f x).length ≤ n) : (L.flatMap f).length ≤ L.length*n := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
    rw [add_comm _ n]
    exact Nat.add_le_add (h x (by simp)) (ih (fun y hy => h y (List.mem_cons_of_mem _ hy)))

theorem anchored_size (G : Graph V) {s : ℕ} (hs : 1 ≤ s) (i : ℕ) :
    (anchored G s i).length ≤ s * ((short G s).card-1).choose (i-1) := by
  by_cases hn : (short G s).Nonempty
  · have hc := (anchor_spec hs hn).2.1
    apply le_trans (flat_bound ?_) (Nat.mul_le_mul_right _ (by
      rw [length_toList]; exact (card_le_card inter_subset_left).trans hc))
    intro e he
    rw [List.length_map, shortlist_size, card_erase_of_mem (mem_inter.mp (mem_toList.mp he)).2]
  · simp [anchored, anchor, hn]

end
end SparseEdit
