import MathProofs.SparseEditRootedTraces.Balls

/-! An edge is on a cycle of length at most s exactly when, after erasing
it, its endpoints are joined in at most s-1 steps. We recover a small
hitting set by tracing one such walk through the two search trees. -/
namespace SparseEdit
open Finset
variable {V : Type*} [LinearOrder V] [Fintype V]

theorem ball_mono {G : Graph V} {x : V} {i j : ℕ} (h : i ≤ j) :
    ball G i x ⊆ ball G j x := by
  rw [ball_eq_branch, ball_eq_branch]
  exact branch_mono h

theorem ball_split (G : Graph V) (i j : ℕ) (x y : V) :
    y ∈ ball G (i+j) x ↔ ∃ z ∈ ball G i x, z ∈ ball G j y := by
  induction i generalizing x with
  | zero => simp only [zero_add, ball, mem_singleton, exists_eq_left]
            exact ⟨ball_symm, ball_symm⟩
  | succ i ih =>
    rw [Nat.succ_add]
    constructor
    · intro h
      rw [ball, mem_insert, mem_biUnion] at h
      rcases h with rfl | ⟨w,hw,he⟩
      · exact ⟨_, center .., center ..⟩
      obtain ⟨z,hz,hy⟩ := (ih w).mp he
      exact ⟨z, extend hw hz, hy⟩
    · rintro ⟨z,hz,hy⟩
      rw [ball, mem_insert, mem_biUnion] at hz
      rcases hz with rfl | ⟨w,hw,he⟩
      · exact ball_mono (by omega : j ≤ i+j+1) (ball_symm hy)
      · exact extend hw ((ih w).mpr ⟨z,he,hy⟩)

def Detour (G : Graph V) (s : ℕ) (e : Dart V) :=
  e.2 ∈ ball (G.erase e) (s-1) e.1

def hits (G : Graph V) (s : ℕ) (e : Dart V) :=
  ball (G.erase e) ((s-1)/2) e.1 ∩ ball (G.erase e) (s/2) e.2

theorem hits_iff (G : Graph V) (s : ℕ) (e : Dart V) :
    (hits G s e).Nonempty ↔ Detour G s e := by
  unfold Detour
  rw [show s-1 = (s-1)/2 + s/2 by omega, ball_split]
  simp [hits, Finset.Nonempty]

def short (G : Graph V) (s : ℕ) := G.filter fun e => (hits G s e).Nonempty

theorem short_iff {G : Graph V} {s : ℕ} {e : Dart V} :
    e ∈ short G s ↔ e ∈ G ∧ Detour G s e := by rw [short, mem_filter, hits_iff]

/-- Backtrack one path, recording edges without multiplicity. -/
def route (G : Graph V) : ℕ → V → V → Graph V
  | 0, _, _ => ∅
  | k+1, x, z =>
    let t := (adj G x).filter fun w => z ∈ ball G k w
    if x = z then ∅ else if h : t.Nonempty then
      let w := t.min' h
      insert (edge x w) (route G k w z)
    else ∅

theorem route_spec {G : Graph V} {k : ℕ} {x z : V} (h : z ∈ ball G k x) :
    route G k x z ⊆ G ∧ (route G k x z).card ≤ k ∧
    ∀ B, route G k x z ⊆ B → z ∈ ball B k x := by
  induction k generalizing x with
  | zero =>
    simp only [ball, mem_singleton] at h
    simp [route, ball, h]
  | succ k ih =>
    by_cases he : x = z
    · subst z; simp [route, center]
    rw [ball, mem_insert, mem_biUnion] at h
    obtain ⟨w, hw, hz⟩ := h.resolve_left (Ne.symm he)
    let t := (adj G x).filter fun y => z ∈ ball G k y
    have ht : t.Nonempty := ⟨w, mem_filter.mpr ⟨hw, hz⟩⟩
    obtain ⟨ha,hb⟩ := mem_filter.mp (min'_mem t ht)
    obtain ⟨hs,hc,hm⟩ := ih hb
    unfold t at ht
    simp only [route, he, ↓reduceIte, ht, ↓reduceDIte]
    refine ⟨insert_subset (mem_adj.mp ha) hs, (card_insert_le ..).trans
      (Nat.succ_le_succ hc), fun B hB => ?_⟩
    rw [insert_subset_iff] at hB
    exact extend (mem_adj.mpr hB.1) (hm B hB.2)

noncomputable def anchor (G : Graph V) (s : ℕ) : Graph V :=
  if h : (short G s).Nonempty then
    let e := Classical.choose h
    let z := (hits G s e).min' (mem_filter.mp (Classical.choose_spec h)).2
    insert e (route (G.erase e) ((s-1)/2) e.1 z ∪ route (G.erase e) (s/2) e.2 z)
  else ∅

def High (B : Graph V) (s : ℕ) := ∀ e ∈ B, ¬Detour B s e

theorem anchor_spec {G : Graph V} {s : ℕ} (hs : 1 ≤ s) (hn : (short G s).Nonempty) :
    anchor G s ⊆ G ∧ (anchor G s).card ≤ s ∧ ∀ B, High B s → ¬anchor G s ⊆ B := by
  let e := Classical.choose hn
  obtain ⟨he,hz⟩ := mem_filter.mp (Classical.choose_spec hn)
  let z := (hits G s e).min' hz
  obtain ⟨hl,hr⟩ := mem_inter.mp (min'_mem (hits G s e) hz)
  obtain ⟨ls,lc,lm⟩ := route_spec hl
  obtain ⟨rs,rc,rm⟩ := route_spec hr
  simp only [anchor, hn, ↓reduceDIte]
  refine ⟨insert_subset he ((union_subset ls rs).trans (erase_subset ..)), ?_, ?_⟩
  · apply (card_insert_le ..).trans
    have ht := (card_union_le _ _).trans (Nat.add_le_add lc rc)
    exact (Nat.succ_le_succ ht).trans (by omega)
  · intro B hb ha
    rw [insert_subset_iff, union_subset_iff] at ha
    apply hb e ha.1
    apply (hits_iff ..).mp
    refine ⟨z, mem_inter.mpr ⟨lm _ ?_, rm _ ?_⟩⟩
    · exact fun a h => mem_erase.mpr ⟨(mem_erase.mp (ls h)).1, ha.2.1 h⟩
    · exact fun a h => mem_erase.mpr ⟨(mem_erase.mp (rs h)).1, ha.2.2 h⟩

end SparseEdit
