import MathProofs.SparseEditRootedTraces.Witness

/-! Independent witnesses permit repeated branching on arbitrary short
detours. This saves the large binomial factor for growing witness lengths. -/
namespace SparseEdit
open Finset
noncomputable section
variable {V : Type*} [LinearOrder V] [Fintype V]

def Independent (G B : Graph V) (s : ℕ) :=
  ∀ e ∈ G \ B, e.2 ∈ ball (G ∩ B) (s-1) e.1

theorem ball_inclusion {G A : Graph V} (h : G ⊆ A) (k : ℕ) (x : V) :
    ball G k x ⊆ ball A k x := by
  induction k generalizing x with
  | zero => simp [ball]
  | succ k ih =>
    intro z hz
    rw [ball, mem_insert, mem_biUnion] at hz
    rcases hz with rfl | ⟨w,hw,he⟩
    · exact center ..
    · exact extend (adj_mono h _ hw) (ih _ he)

theorem Independent.witness {G B : Graph V} {s : ℕ} (hw : Independent G B s)
    {e : Dart V} (he : e ∈ G \ B) : e ∈ short G s := by
  refine short_iff.mpr ⟨(mem_sdiff.mp he).1,ball_inclusion ?_ _ _ (hw e he)⟩
  intro f hf
  obtain ⟨hg,hb⟩ := mem_inter.mp hf
  exact mem_erase.mpr ⟨fun h => (mem_sdiff.mp he).2 (h ▸ hb),hg⟩

theorem Independent.erase {G B : Graph V} {s : ℕ} (hw : Independent G B s)
    {e : Dart V} (he : e ∈ G \ B) : Independent (G.erase e) B s := by
  have hi : G.erase e ∩ B = G ∩ B := by
    ext f
    simp only [mem_inter,mem_erase]
    have := (mem_sdiff.mp he).2
    grind
  intro f hf
  rw [hi]
  exact hw f (sdiff_subset_sdiff (erase_subset ..) (Subset.refl _) hf)

def search (s : ℕ) : ℕ → Graph V → List (Graph V)
  | 0, _ => [∅]
  | i+1, G => (anchor G s).toList.flatMap fun e =>
      (search s i (G.erase e)).map (insert e)

theorem search_mem {G B : Graph V} {s : ℕ} (hs : 1 ≤ s) (hb : High B s)
    (hw : Independent G B s) {i : ℕ} (hi : (G \ B).card = i) :
    G \ B ∈ search s i G := by
  induction i generalizing G with
  | zero => simp [search, card_eq_zero.mp hi]
  | succ i ih =>
    have hn := card_pos.mp (show 0 < (G \ B).card by omega)
    have hu : (short G s).Nonempty := hn.mono (fun _ => hw.witness)
    obtain ⟨e,ha,he⟩ := anchor_hit hs hb hu
    have hid : G.erase e \ B = (G \ B).erase e := by ext; simp; tauto
    have hc : (G.erase e \ B).card = i := by rw [hid,card_erase_of_mem he,hi]; rfl
    rw [search]
    exact List.mem_flatMap.mpr ⟨e,mem_toList.mpr ha,
      List.mem_map.mpr ⟨_, ih (hw.erase he) hc,by rw [hid,insert_erase he]⟩⟩

theorem search_width (G : Graph V) (s i : ℕ) :
    ∀ I ∈ search s i G, I.card ≤ i := by
  induction i generalizing G with
  | zero => simp [search]
  | succ i ih =>
    intro I h
    rw [search] at h
    obtain ⟨e,_,hm⟩ := List.mem_flatMap.mp h
    obtain ⟨J,hj,rfl⟩ := List.mem_map.mp hm
    exact (card_insert_le ..).trans (Nat.succ_le_succ (ih _ _ hj))

theorem anchor_size (G : Graph V) {s : ℕ} (hs : 1 ≤ s) : (anchor G s).card ≤ s := by
  by_cases hn : (short G s).Nonempty
  · exact (anchor_spec hs hn).2.1
  · simp [anchor, hn]

theorem search_size (G : Graph V) {s : ℕ} (hs : 1 ≤ s) (i : ℕ) :
    (search s i G).length ≤ s^i := by
  induction i generalizing G with
  | zero => simp [search]
  | succ i ih =>
    rw [search, pow_succ']
    apply le_trans (flat_bound ?_) (Nat.mul_le_mul_right _ (by
      rw [length_toList]; exact anchor_size G hs))
    intro e _
    rw [List.length_map]
    exact ih _

end
end SparseEdit
