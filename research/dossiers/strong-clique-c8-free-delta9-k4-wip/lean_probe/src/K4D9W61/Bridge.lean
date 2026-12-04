module

public import K4D9U6.Sound
public import K4D9X.Graph
public import K4D9P.Cell43.Setup
public import K4D9P.Cell43.Count
public import K4D9W61.Comp

/-!
K4D9W61.Bridge — cell (6,1) at Δ = 9, bands E = 2, 3: from the KGen cell setting to `K4D9U6.Hyp` (native, Neon review
pending). `wset_le3`: T = 1 ⇒ at most 3 non-isolated vertices in H − U. `tri3` / `p3`: with E = 3 (E = 2) exterior
C-edges these are 3 vertices `e 0, e 1, e 2` spanning a C-triangle (a C-path e0 – e1 – e2). `hyp_of`: the `Hyp` of a
genU(6) job (F, m) from the bit facts `bInd G u i j = bitF F i j` and `m ≤ n`.
-/

@[expose] public section
namespace K4D9W61
open SimpleGraph KGen K4D9C6 K4D10M

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- the non-edge bit of a job's `F` -/
def bitF (F : List (Nat × Nat)) (i j : Nat) : Nat := if isF F i j then 1 else 0

theorem isF_comm (F : List (Nat × Nat)) (x y : Nat) : isF F x y = isF F y x := by
  unfold isF; congr 1; funext e; exact Bool.or_comm _ _

theorem bitF_comm (F : List (Nat × Nat)) (x y : Nat) : bitF F x y = bitF F y x := by
  unfold bitF; rw [isF_comm]

/-- the 15 pair facts give all ordered pairs -/
theorem bits_all (b : Fin 6 → Fin 6 → ℕ) (hs : ∀ i j, b i j = b j i) (F : List (Nat × Nat))
    (h01 : b 0 1 = bitF F 0 1) (h02 : b 0 2 = bitF F 0 2) (h03 : b 0 3 = bitF F 0 3) (h04 : b 0 4 = bitF F 0 4)
    (h05 : b 0 5 = bitF F 0 5) (h12 : b 1 2 = bitF F 1 2) (h13 : b 1 3 = bitF F 1 3) (h14 : b 1 4 = bitF F 1 4)
    (h15 : b 1 5 = bitF F 1 5) (h23 : b 2 3 = bitF F 2 3) (h24 : b 2 4 = bitF F 2 4) (h25 : b 2 5 = bitF F 2 5)
    (h34 : b 3 4 = bitF F 3 4) (h35 : b 3 5 = bitF F 3 5) (h45 : b 4 5 = bitF F 4 5) :
    ∀ i j : Fin 6, i ≠ j → b i j = bitF F i.1 j.1 := by
  have key : ∀ i j : Fin 6, i < j → b i j = bitF F i.1 j.1 := by
    intro i j h
    have e6 : ∀ x : Fin 6, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 := by decide
    rcases e6 i with rfl | rfl | rfl | rfl | rfl | rfl <;> rcases e6 j with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact absurd h (by decide) | simpa using h01 | simpa using h02 | simpa using h03 | simpa using h04 |
      simpa using h05 | simpa using h12 | simpa using h13 | simpa using h14 | simpa using h15 | simpa using h23 |
      simpa using h24 | simpa using h25 | simpa using h34 | simpa using h35 | simpa using h45
  intro i j hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact key i j h
  · rw [hs, key j i h, bitF_comm]

/-- `Fin 6` labelling as a `Nat`-indexed one -/
def uu6 (u : Fin 6 → V) : Nat → V := fun x => if h : x < 6 then u ⟨x, h⟩ else u 0

theorem uu6_lt (u : Fin 6 → V) (x : Nat) (hx : x < 6) : uu6 u x = u ⟨x, hx⟩ := by simp [uu6, hx]

theorem uset6 (u : Fin 6 → V) (U : Finset V) (hUimg : Finset.univ.image u = U) : K4D9U6.Uset (uu6 u) = U := by
  ext v; unfold K4D9U6.Uset; rw [Finset.mem_image, ← hUimg, Finset.mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hx' := Finset.mem_range.1 hx
    exact ⟨⟨x, hx'⟩, Finset.mem_univ _, (uu6_lt u x hx').symm⟩
  · rintro ⟨i, -, rfl⟩
    exact ⟨i.1, Finset.mem_range.2 i.2, uu6_lt u i.1 i.2⟩

theorem gU_of (G : SimpleGraph V) [DecidableRel G.Adj] (u : Fin 6 → V) (F : List (Nat × Nat))
    (hbits : ∀ i j : Fin 6, i ≠ j → K4D9X.bInd G u i j = bitF F i.1 j.1) :
    ∀ x < 6, ∀ y < 6, x ≠ y → (G.Adj (uu6 u x) (uu6 u y) ↔ isF F x y = false) := by
  intro x hx y hy hxy
  have h := hbits ⟨x, hx⟩ ⟨y, hy⟩ (fun e => hxy (congrArg Fin.val e))
  rw [uu6_lt u x hx, uu6_lt u y hy]
  unfold K4D9X.bInd bitF at h
  by_cases ha : G.Adj (u ⟨x, hx⟩) (u ⟨y, hy⟩) <;> cases hf : isF F x y <;> simp_all

section
variable (G : SimpleGraph V) [DecidableRel G.Adj] (C : Finset (Sym2 V)) (hC : ∀ e ∈ C, e ∈ G.edgeSet) (U : Finset V)

theorem nb_eq [DecidableRel (edgeInducedGraph G C hC).Adj] (u : Fin 6 → V) (hUimg : Finset.univ.image u = U)
    (x : Nat) (hx : x < 6) :
    (((edgeInducedGraph G C hC).neighborFinset (uu6 u x)) \ K4D9U6.Uset (uu6 u)) = extNbrs C U (u ⟨x, hx⟩) := by
  rw [uset6 u U hUimg, uu6_lt u x hx]
  ext w
  simp only [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset, extNbrs, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩

/-- T = 1 ⇒ `|W| ≤ 3` (W = non-isolated vertices of H − U; `K4D9W61.Comp.wset_le3`, classical-instance setting) -/
theorem wset_le3 (hT : compHalfSum (edgeInducedGraph G C hC) U = 1) : (K4D9P.Cell43.Wset C U).card ≤ 3 :=
  K4D9W61.Comp.wset_le3 G C hC U hT

end

/-- the three exterior vertices -/
theorem tri_core (C : Finset (Sym2 V)) (U : Finset V) (hloop : ∀ v, s(v, v) ∉ C)
    (hW : (K4D9P.Cell43.Wset C U).card ≤ 3) (hE : 2 ≤ (C.filter fun e => ∀ v ∈ e, v ∉ U).card) :
    ∃ e : Nat → V, (∀ a < 3, ∀ b < 3, e a = e b → a = b) ∧ (∀ a < 3, e a ∉ U) ∧
      ∀ x ∈ C.filter (fun e => ∀ v ∈ e, v ∉ U), x = s(e 0, e 1) ∨ x = s(e 0, e 2) ∨ x = s(e 1, e 2) := by
  have hch := K4D9P.Cell43.avoid_le_choose (C := C) (U := U) hloop
  have hW3 : (K4D9P.Cell43.Wset C U).card = 3 := by
    rcases (by omega : (K4D9P.Cell43.Wset C U).card ≤ 2 ∨ (K4D9P.Cell43.Wset C U).card = 3) with h | h
    · have : (K4D9P.Cell43.Wset C U).card.choose 2 ≤ 1 := by
        rcases (by omega : (K4D9P.Cell43.Wset C U).card = 0 ∨ (K4D9P.Cell43.Wset C U).card = 1 ∨
          (K4D9P.Cell43.Wset C U).card = 2) with h | h | h <;> rw [h] <;> decide
      omega
    · exact h
  obtain ⟨e, einj, eW, We⟩ := K4D9P.Cell43.label (K4D9P.Cell43.Wset C U) 3 hW3 (by decide)
  refine ⟨e, einj, fun a ha => K4D9P.Cell43.wset_notU C U (eW a ha), ?_⟩
  intro x hx
  obtain ⟨hxC, hall⟩ := Finset.mem_filter.1 hx
  induction x using Sym2.ind with
  | _ v w =>
    have hv := hall v (Sym2.mem_mk_left v w)
    have hw := hall w (Sym2.mem_mk_right v w)
    obtain ⟨a, ha, rfl⟩ := We v (K4D9P.Cell43.wset_cover C U v w hxC hv hw)
    obtain ⟨b, hb, rfl⟩ := We w (K4D9P.Cell43.wset_cover C U w (e a) (by rwa [Sym2.eq_swap]) hw hv)
    have hab : a ≠ b := fun h => by subst h; exact hloop _ hxC
    rcases (by omega : a = 0 ∨ a = 1 ∨ a = 2) with rfl | rfl | rfl <;>
      rcases (by omega : b = 0 ∨ b = 1 ∨ b = 2) with rfl | rfl | rfl <;>
      first | exact absurd rfl hab | simp [Sym2.eq_swap]

theorem s_ne (e : Nat → V) (einj : ∀ a < 3, ∀ b < 3, e a = e b → a = b) :
    s(e 0, e 1) ≠ s(e 0, e 2) ∧ s(e 0, e 1) ≠ s(e 1, e 2) ∧ s(e 0, e 2) ≠ s(e 1, e 2) := by
  have n01 : e 0 ≠ e 1 := fun h => absurd (einj 0 (by decide) 1 (by decide) h) (by decide)
  have n02 : e 0 ≠ e 2 := fun h => absurd (einj 0 (by decide) 2 (by decide) h) (by decide)
  have n12 : e 1 ≠ e 2 := fun h => absurd (einj 1 (by decide) 2 (by decide) h) (by decide)
  refine ⟨?_, ?_, ?_⟩ <;> intro h <;> rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp_all

/-- the edge count of the triangle pattern -/
theorem tri_count (C : Finset (Sym2 V)) (U : Finset V) (e : Nat → V) (einj : ∀ a < 3, ∀ b < 3, e a = e b → a = b)
    (eU : ∀ a < 3, e a ∉ U)
    (hcov : ∀ x ∈ C.filter (fun e => ∀ v ∈ e, v ∉ U), x = s(e 0, e 1) ∨ x = s(e 0, e 2) ∨ x = s(e 1, e 2)) :
    (C.filter fun e => ∀ v ∈ e, v ∉ U) = ({s(e 0, e 1), s(e 0, e 2), s(e 1, e 2)} : Finset (Sym2 V)).filter (· ∈ C) := by
  ext x
  simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro h; exact ⟨hcov x (Finset.mem_filter.2 h), h.1⟩
  · rintro ⟨h | h | h, hx⟩ <;> subst h <;> refine ⟨hx, ?_⟩ <;> intro v hv <;> rcases Sym2.mem_iff.1 hv with rfl | rfl <;>
      exact eU _ (by decide)

theorem perm_inj (e : Nat → V) (einj : ∀ a < 3, ∀ b < 3, e a = e b → a = b) (σ : Nat → Nat)
    (hσ : σ 0 < 3 ∧ σ 1 < 3 ∧ σ 2 < 3) (hd : σ 0 ≠ σ 1 ∧ σ 0 ≠ σ 2 ∧ σ 1 ≠ σ 2) :
    ∀ a < 3, ∀ b < 3, e (σ a) = e (σ b) → a = b := by
  obtain ⟨h0, h1, h2⟩ := hσ; obtain ⟨d01, d02, d12⟩ := hd
  intro a ha b hb h
  rcases (by omega : a = 0 ∨ a = 1 ∨ a = 2) with rfl | rfl | rfl <;>
    rcases (by omega : b = 0 ∨ b = 1 ∨ b = 2) with rfl | rfl | rfl <;>
    first | rfl | (have := einj _ (by assumption) _ (by assumption) h; omega)

section
variable (C : Finset (Sym2 V)) (U : Finset V) (hloop : ∀ v, s(v, v) ∉ C)
  (hW : (K4D9P.Cell43.Wset C U).card ≤ 3)

include hloop hW in
/-- E = 3: a C-triangle -/
theorem k3_label (hE : (C.filter fun e => ∀ v ∈ e, v ∉ U).card = 3) :
    ∃ e : Nat → V, (∀ a < 3, ∀ b < 3, e a = e b → a = b) ∧ (∀ a < 3, e a ∉ U) ∧
      s(e 0, e 1) ∈ C ∧ s(e 0, e 2) ∈ C ∧ s(e 1, e 2) ∈ C := by
  obtain ⟨e, einj, eU, hcov⟩ := tri_core C U hloop hW (by omega)
  have hcnt := tri_count C U e einj eU hcov
  obtain ⟨n01, n02, n12⟩ := s_ne e einj
  refine ⟨e, einj, eU, ?_, ?_, ?_⟩ <;> by_contra h <;> rw [hcnt] at hE
  · have hs : ({s(e 0, e 1), s(e 0, e 2), s(e 1, e 2)} : Finset (Sym2 V)).filter (· ∈ C) ⊆ {s(e 0, e 2), s(e 1, e 2)} := by
      intro x hx; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
      rcases hx with ⟨rfl | rfl | rfl, hx⟩ <;> simp_all
    have := Finset.card_le_card hs; have := Finset.card_le_two (a := s(e 0, e 2)) (b := s(e 1, e 2)); omega
  · have hs : ({s(e 0, e 1), s(e 0, e 2), s(e 1, e 2)} : Finset (Sym2 V)).filter (· ∈ C) ⊆ {s(e 0, e 1), s(e 1, e 2)} := by
      intro x hx; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
      rcases hx with ⟨rfl | rfl | rfl, hx⟩ <;> simp_all
    have := Finset.card_le_card hs; have := Finset.card_le_two (a := s(e 0, e 1)) (b := s(e 1, e 2)); omega
  · have hs : ({s(e 0, e 1), s(e 0, e 2), s(e 1, e 2)} : Finset (Sym2 V)).filter (· ∈ C) ⊆ {s(e 0, e 1), s(e 0, e 2)} := by
      intro x hx; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
      rcases hx with ⟨rfl | rfl | rfl, hx⟩ <;> simp_all
    have := Finset.card_le_card hs; have := Finset.card_le_two (a := s(e 0, e 1)) (b := s(e 0, e 2)); omega

include hloop hW in
/-- E = 2: a C-path e0 – e1 – e2 -/
theorem p3_label (hE : (C.filter fun e => ∀ v ∈ e, v ∉ U).card = 2) :
    ∃ e : Nat → V, (∀ a < 3, ∀ b < 3, e a = e b → a = b) ∧ (∀ a < 3, e a ∉ U) ∧
      s(e 0, e 1) ∈ C ∧ s(e 1, e 2) ∈ C ∧ s(e 0, e 2) ∉ C := by
  obtain ⟨e, einj, eU, hcov⟩ := tri_core C U hloop hW (by omega)
  have hcnt := tri_count C U e einj eU hcov
  obtain ⟨n01, n02, n12⟩ := s_ne e einj
  rw [hcnt] at hE
  have one : ∀ x y z : Sym2 V, x ∉ C → y ∉ C →
      ({s(e 0, e 1), s(e 0, e 2), s(e 1, e 2)} : Finset (Sym2 V)).filter (· ∈ C) ⊆ {x, y, z} →
      ({s(e 0, e 1), s(e 0, e 2), s(e 1, e 2)} : Finset (Sym2 V)).filter (· ∈ C) ⊆ {z} := by
    intro x y z hx hy hs w hw
    have hwC := (Finset.mem_filter.1 hw).2
    have := hs hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
    rcases this with rfl | rfl | rfl
    · exact absurd hwC hx
    · exact absurd hwC hy
    · rfl
  have tri : ({s(e 0, e 1), s(e 0, e 2), s(e 1, e 2)} : Finset (Sym2 V)).filter (· ∈ C) ⊆
      {s(e 0, e 1), s(e 0, e 2), s(e 1, e 2)} := Finset.filter_subset _ _
  have hp : ∀ x y z : Sym2 V, x ∉ C → y ∉ C →
      ({s(e 0, e 1), s(e 0, e 2), s(e 1, e 2)} : Finset (Sym2 V)).filter (· ∈ C) ⊆ {x, y, z} → False := by
    intro x y z hx hy hs
    have := Finset.card_le_card (one x y z hx hy hs); rw [Finset.card_singleton] at this; omega
  by_cases a01 : s(e 0, e 1) ∈ C <;> by_cases a02 : s(e 0, e 2) ∈ C <;> by_cases a12 : s(e 1, e 2) ∈ C
  · exfalso
    rw [Finset.filter_true_of_mem (fun x hx => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl | rfl <;> assumption),
      Finset.card_insert_of_notMem (by simp [n01, n02]), Finset.card_pair n12] at hE
    omega
  · -- missing s12: middle e0, relabel [e1, e0, e2]
    refine ⟨fun a => e (if a = 0 then 1 else if a = 1 then 0 else a), perm_inj e einj _ (by decide) (by decide),
      fun a ha => eU _ (by split_ifs <;> omega), ?_, ?_, ?_⟩
    · simp only [if_pos rfl, show (1 : Nat) ≠ 0 from by decide, if_false]; rw [Sym2.eq_swap]; exact a01
    · simpa using a02
    · simpa using a12
  · -- missing s02: as is
    exact ⟨e, einj, eU, a01, a12, a02⟩
  · exact (hp _ _ _ a02 a12 (by
      intro w hw; have := tri hw; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢; tauto)).elim
  · -- missing s01: middle e2, relabel [e0, e2, e1]
    refine ⟨fun a => e (if a = 1 then 2 else if a = 2 then 1 else a), perm_inj e einj _ (by decide) (by decide),
      fun a ha => eU _ (by split_ifs <;> omega), ?_, ?_, ?_⟩
    · simpa using a02
    · simp only [if_pos rfl, show (2 : Nat) ≠ 1 from by decide, if_false]; rw [Sym2.eq_swap]; exact a12
    · simpa using a01
  · exact (hp _ _ _ a01 a12 (by
      intro w hw; have := tri hw; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢; tauto)).elim
  · exact (hp _ _ _ a01 a02 (by
      intro w hw; have := tri hw; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢; tauto)).elim
  · exfalso
    rw [Finset.filter_false_of_mem (fun x hx => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl | rfl <;> assumption)] at hE
    simp at hE
end

/-- C-adjacency on the triple, P3 pattern -/
theorem cQ_p3 {Cs : SimpleGraph V} (C : Finset (Sym2 V)) (hadj : ∀ x y, Cs.Adj x y ↔ s(x, y) ∈ C)
    (hloop : ∀ v, s(v, v) ∉ C) (e : Nat → V) (i01 : s(e 0, e 1) ∈ C) (i12 : s(e 1, e 2) ∈ C) (n02 : s(e 0, e 2) ∉ C) :
    ∀ a < 3, ∀ b < 3, (Cs.Adj (e a) (e b) ↔ adjQ [(0, 1), (1, 2)] a b = true) := by
  have i10 : s(e 1, e 0) ∈ C := by rwa [Sym2.eq_swap]
  have i21 : s(e 2, e 1) ∈ C := by rwa [Sym2.eq_swap]
  have n20 : s(e 2, e 0) ∉ C := by rwa [Sym2.eq_swap]
  intro a ha b hb
  rw [hadj]
  rcases (by omega : a = 0 ∨ a = 1 ∨ a = 2) with rfl | rfl | rfl <;>
    rcases (by omega : b = 0 ∨ b = 1 ∨ b = 2) with rfl | rfl | rfl <;> simp [adjQ, i01, i12, n02, i10, i21, n20, hloop]

/-- C-adjacency on the triple, K3 pattern -/
theorem cQ_k3 {Cs : SimpleGraph V} (C : Finset (Sym2 V)) (hadj : ∀ x y, Cs.Adj x y ↔ s(x, y) ∈ C)
    (hloop : ∀ v, s(v, v) ∉ C) (e : Nat → V) (i01 : s(e 0, e 1) ∈ C) (i02 : s(e 0, e 2) ∈ C) (i12 : s(e 1, e 2) ∈ C) :
    ∀ a < 3, ∀ b < 3, (Cs.Adj (e a) (e b) ↔ adjQ [(0, 1), (0, 2), (1, 2)] a b = true) := by
  have i10 : s(e 1, e 0) ∈ C := by rwa [Sym2.eq_swap]
  have i21 : s(e 2, e 1) ∈ C := by rwa [Sym2.eq_swap]
  have i20 : s(e 2, e 0) ∈ C := by rwa [Sym2.eq_swap]
  intro a ha b hb
  rw [hadj]
  rcases (by omega : a = 0 ∨ a = 1 ∨ a = 2) with rfl | rfl | rfl <;>
    rcases (by omega : b = 0 ∨ b = 1 ∨ b = 2) with rfl | rfl | rfl <;> simp [adjQ, i01, i02, i12, i10, i21, i20, hloop]

/-- the `Hyp` of a genU(6) job -/
theorem hyp_of (G : SimpleGraph V) [DecidableRel G.Adj] (hC8 : IsC2kFree G 4) (C : Finset (Sym2 V))
    (hC : CCKP43M.IsStrongCliqueSet G C) (hdeg : ∀ v, G.degree v ≤ 9) (U : Finset V) (u : Fin 6 → V)
    (hu_mem : ∀ i, u i ∈ U) (hu_inj : Function.Injective u) (hUimg : Finset.univ.image u = U)
    [DecidableRel (edgeInducedGraph G C hC.1).Adj] (e : Nat → V) (q : Nat) (cq : List (Nat × Nat))
    (einj : ∀ a < q, ∀ b < q, e a = e b → a = b) (eU : ∀ a < q, e a ∉ U)
    (cQ : ∀ a < q, ∀ b < q, ((edgeInducedGraph G C hC.1).Adj (e a) (e b) ↔ adjQ cq a b = true))
    (cqlt : ∀ p ∈ cq, p.1 < q ∧ p.2 < q) (F : List (Nat × Nat)) (m : List Nat)
    (hbits : ∀ i j : Fin 6, i ≠ j → K4D9X.bInd G u i j = bitF F i.1 j.1)
    (hFd : ∀ v < 6, dF F v = ((List.range 6).filter fun w => w != v && isF F v w).length)
    (hm : ∀ x (hx : x < 6), m.getD x 0 ≤ (extNbrs C U (u ⟨x, hx⟩)).card) :
    K4D9U6.Hyp G (edgeInducedGraph G C hC.1) (uu6 u) e q cq F m := by
  refine ⟨K4D9P.Cell43.sc_of G C hC, K4D9P.Cell43.free_of G hC8, hdeg, ?_, einj, ?_, gU_of G u F hbits, cQ, cqlt, hFd, ?_⟩
  · intro x hx y hy h
    rw [uu6_lt u x hx, uu6_lt u y hy] at h
    exact congrArg Fin.val (hu_inj h)
  · intro x hx a ha h
    rw [uu6_lt u x hx] at h
    exact eU a ha (h ▸ hu_mem _)
  · intro x hx
    rw [nb_eq G C hC.1 U u hUimg x hx]
    exact hm x hx

end K4D9W61
end
