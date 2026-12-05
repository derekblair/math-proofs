module

public import K4D9B.SCCut
public import K4D9B.SCD

/-!
K4D9B.SCB — Bool leaf checkers for the gate-0B SC-cut and Deg9SatEdge certificates, with soundness
(native, Neon review pending).
Checkers are defined in K4D9B.SCD.
* `scOK N A Am Bm tA tB pA pB`: `Am`, `Bm` disjoint vertex lists of the `N`-vertex Bool graph `A`, `tA`/`tB` are
  τ ≥ 2 witnesses (for every v of the side an A-edge of that side avoiding v), `pA`/`pB` are A-paths inside the sides,
  and every ordered pair of distinct ends has complementary paths with 8 vertices in total.
  `scOK_sound`: if `A`'s edges are C-edges under an injective `e`, then `cycleGraph 8 ⊑ G` (via `sc_cut`).
* `aboundM N R M a`: every `R`-free vertex set inside the mask `M` has ≤ `a` vertices; `aboundM_sound`.
* `deg9OK`: the Deg9SatEdge leaf test (GATE0B), `deg9OK_sound` unpacks it.
-/

@[expose] public section
namespace K4D9B
open SimpleGraph K4D10M K4D10S.CS

variable {V : Type*} [DecidableEq V] {G C : SimpleGraph V} {N A : Nat} {e : Nat → V}

theorem nodupB_nodup : ∀ l : List Nat, nodupB l = true → l.Nodup
  | [], _ => List.nodup_nil
  | x :: t, h => by
    simp only [nodupB, Bool.and_eq_true] at h
    refine List.nodup_cons.2 ⟨fun hx => ?_, nodupB_nodup t h.2⟩
    have hc : t.contains x = true := List.contains_iff_mem.2 hx
    rw [hc] at h
    exact absurd h.1 (by decide)

theorem walk_map (hsc : SC G C) (hA : ∀ x < N, ∀ y < N, has A x y = true → C.Adj (e x) (e y)) :
    ∀ p : List Nat, (∀ z ∈ p, z < N) → walkB A p = true → WalkL G (p.map e)
  | [], _, _ => trivial
  | [_], _, _ => trivial
  | a :: b :: l, hz, hw => by
    simp only [walkB, Bool.and_eq_true] at hw
    refine ⟨hsc.1 (hA a (hz a (by simp)) b (hz b (by simp)) hw.1), ?_⟩
    have := walk_map hsc hA (b :: l) (fun z hz' => hz z (List.mem_cons_of_mem _ hz')) hw.2
    simpa using this

theorem tau_of (he : ∀ x < N, ∀ y < N, e x = e y → x = y)
    (hA : ∀ x < N, ∀ y < N, has A x y = true → C.Adj (e x) (e y)) {S : List Nat} {t : List (Nat × Nat × Nat)}
    (hS : ∀ v ∈ S, v < N) (ht : tauB S A t = true) : Tau2 C (S.toFinset.image e) := by
  simp only [tauB, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, Bool.not_eq_true',
    List.isEmpty_eq_false_iff, List.contains_iff_mem, bne_iff_ne, ne_eq, beq_iff_eq] at ht
  obtain ⟨⟨h1, h2⟩, h3⟩ := ht
  intro x
  by_cases hx : ∃ v ∈ S, e v = x
  · obtain ⟨v, hv, rfl⟩ := hx
    obtain ⟨y, hy, hyv⟩ := h2 v hv
    obtain ⟨⟨⟨⟨ha, ha'⟩, hh⟩, n1⟩, n2⟩ := h1 y hy
    rw [hyv] at n1 n2
    refine ⟨e y.2.1, Finset.mem_image_of_mem _ (List.mem_toFinset.2 ha), e y.2.2,
      Finset.mem_image_of_mem _ (List.mem_toFinset.2 ha'), hA _ (hS _ ha) _ (hS _ ha') hh, ?_, ?_⟩
    · exact fun h => n1 (he _ (hS _ ha) _ (hS _ hv) h)
    · exact fun h => n2 (he _ (hS _ ha') _ (hS _ hv) h)
  · obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil t h3
    obtain ⟨⟨⟨⟨ha, ha'⟩, hh⟩, -⟩, -⟩ := h1 y hy
    refine ⟨e y.2.1, Finset.mem_image_of_mem _ (List.mem_toFinset.2 ha), e y.2.2,
      Finset.mem_image_of_mem _ (List.mem_toFinset.2 ha'), hA _ (hS _ ha) _ (hS _ ha') hh, ?_, ?_⟩
    · exact fun h => hx ⟨_, ha, h⟩
    · exact fun h => hx ⟨_, ha', h⟩

theorem path_of (hsc : SC G C) (he : ∀ x < N, ∀ y < N, e x = e y → x = y)
    (hA : ∀ x < N, ∀ y < N, has A x y = true → C.Adj (e x) (e y)) {S : List Nat} (hS : ∀ v ∈ S, v < N)
    {p : List Nat} (hp : pinB S A p = true) {x y : Nat} (h0 : p.head? = some x) (h1 : p.getLast? = some y) :
    PathIn G (S.toFinset.image e) p.length (e x) (e y) (p.map e) := by
  simp only [pinB, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at hp
  obtain ⟨⟨hnd0, hw⟩, hin⟩ := hp
  have hnd := nodupB_nodup p hnd0
  have hz : ∀ z ∈ p, z < N := fun z hz => hS z (hin z hz)
  refine ⟨by simp, ?_, walk_map hsc hA p hz hw, by simp [h0], by simp [List.getLast?_map, h1], ?_⟩
  · exact hnd.map_on (fun a ha b hb hab => he a (hz a ha) b (hz b hb) hab)
  · intro z hz'
    obtain ⟨w, hw', rfl⟩ := List.mem_map.1 hz'
    exact Finset.mem_image_of_mem _ (List.mem_toFinset.2 (hin w hw'))

/-- **SC-cut leaf soundness** -/
theorem scOK_sound (hsc : SC G C) (he : ∀ x < N, ∀ y < N, e x = e y → x = y)
    (hA : ∀ x < N, ∀ y < N, has A x y = true → C.Adj (e x) (e y)) {Am Bm : List Nat}
    {tA tB : List (Nat × Nat × Nat)} {pA pB : List (List Nat)} (h : scOK N A Am Bm tA tB pA pB = true) :
    cycleGraph 8 ⊑ G := by
  unfold scOK at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hAN, hBN⟩, hdis⟩, htA⟩, htB⟩, hpA⟩, hpB⟩, hc⟩ := h
  have hAN' : ∀ v ∈ Am, v < N := fun v hv => by simpa using (List.all_eq_true.1 hAN) v hv
  have hBN' : ∀ v ∈ Bm, v < N := fun v hv => by simpa using (List.all_eq_true.1 hBN) v hv
  have hd : ∀ a ∈ Am, a ∉ Bm := fun a ha hb => by
    have := (List.all_eq_true.1 hdis) a ha; simp [List.contains_iff_mem, hb] at this
  refine sc_cut hsc (Am.toFinset.image e) (Bm.toFinset.image e) ?_ (e 0) (tau_of he hA hAN' htA)
    (tau_of he hA hBN' htB) ?_
  · rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨b, hb, hab⟩ := Finset.mem_image.1 hx'
    rw [List.mem_toFinset] at ha hb
    have := he b (hBN' b hb) a (hAN' a ha) hab
    subst this
    exact hd _ ha hb
  · intro x1 hx1 x2 hx2 hne y1 hy1 y2 hy2 hne'
    obtain ⟨a1, ha1, rfl⟩ := Finset.mem_image.1 hx1
    obtain ⟨a2, ha2, rfl⟩ := Finset.mem_image.1 hx2
    obtain ⟨b1, hb1, rfl⟩ := Finset.mem_image.1 hy1
    obtain ⟨b2, hb2, rfl⟩ := Finset.mem_image.1 hy2
    rw [List.mem_toFinset] at ha1 ha2 hb1 hb2
    have n1 : a1 ≠ a2 := fun h => hne (h ▸ rfl)
    have n2 : b1 ≠ b2 := fun h => hne' (h ▸ rfl)
    unfold compB at hc
    simp only [List.all_eq_true, Bool.or_eq_true, beq_iff_eq, List.any_eq_true, Bool.and_eq_true] at hc
    rcases hc a1 ha1 a2 ha2 with h | h
    · exact absurd h n1
    rcases h b1 hb1 b2 hb2 with h | h
    · exact absurd h n2
    obtain ⟨p, hp, ⟨hp0, hp1⟩, q, hq, ⟨⟨hq0, hq1⟩, hl⟩⟩ := h
    exact ⟨p.length, q.length, p.map e, q.map e, hl,
      path_of hsc he hA hAN' ((List.all_eq_true.1 hpA) p hp) hp0 hp1,
      path_of hsc he hA hBN' ((List.all_eq_true.1 hpB) q hq) hq0 hq1⟩

/-! ### masked free-set bound and Deg9SatEdge -/

variable {N : Nat}

theorem aboundM_sound {g : Nat → Nat → Bool} {R : List Nat} {M a : Nat} (hR : Rsound N R g 7)
    (hn : noself N R = true) (hb : aboundM N R M a = true) (S : Nat) (hS : S < 2 ^ N) (hM : (S &&& M) = S)
    (hf : FreeS N g S) : popc N S ≤ a := by
  unfold aboundM at hb
  have h := (List.all_eq_true.1 hb) S (List.mem_range.2 hS)
  rw [freeB_of hR hn hS hf, hM] at h
  simpa using h

theorem deg9OK_sound {g : Nat → Nat → Bool} {A h0 h1 : Nat} {S9 : List Nat} {w7 : List (List Nat)} {a e : Nat}
    (hN16 : N ≤ 16) (hI : Inv g A 0) (h : deg9OK N A h0 h1 S9 w7 a e = true) :
    h0 < N ∧ h1 < N ∧ h0 ≠ h1 ∧ has A h0 h1 = true ∧ h0 ∈ S9 ∧ h1 ∈ S9 ∧ (∀ v ∈ S9, v < N ∧ degA N A v = 9) ∧
      ecount N A = e ∧ 2 * a < 43 - (if e ≤ 25 then 0 else 1) - e ∧
      ∀ S, S < 2 ^ N → (S &&& (2 ^ N - 1 - maskOf S9)) = S → FreeS N g S → popc N S ≤ a := by
  unfold deg9OK at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, List.contains_iff_mem, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0N, h1N⟩, hne⟩, hh⟩, -⟩, hm0⟩, hm1⟩, hS9⟩, hec⟩, hmin⟩, hw⟩, hns⟩, hab⟩ := h
  refine ⟨h0N, h1N, hne, hh, hm0, hm1, fun v hv => ?_, hec, hmin,
    aboundM_sound (masks_sound hN16 w7 hI hw) hns hab⟩
  have := (List.all_eq_true.1 hS9) v hv
  simpa using this

end K4D9B
end
