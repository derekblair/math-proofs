module

public import K4D9U5.Count

/-!
K4D9U5.Sound — graph-level soundness of check43 (LEAN_PLAN rev 3.3 item 2 / rev 16, item S8; Δ=9 port of K4D10G (only the Δ constants changed); native, Neon review
pending). Mathlib.
`check43_sound`: in the (4,3) cell setting `Hyp` (G ⊇ C strong clique, G C8-free, Δ ≤ 9, G[U] = K4 − F, C[Q] = cq,
n ≥ m), the labelling search accepts the actual labelling lam(a) = N_U(e a), so `check43 q cq F m = true`.
`not_hyp_of_closed`: hence a vector with `check43 … = false` (K4D9U5.V.V<i>.closed) admits no such configuration.
-/

@[expose] public section
namespace K4D9U5
open SimpleGraph K4D9C5 K4D10M Finset

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G C : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel C.Adj] {uu e : Nat → V} {q : Nat}
  {cq F : List (Nat × Nat)} {m : List Nat}

theorem mkCtx_F : (mkCtx q cq F m).F = F := rfl
theorem mkCtx_m : (mkCtx q cq F m).m = m := rfl

theorem free_eq (asg : List (Nat × Nat)) (hlk : ∀ a < q, lookup asg a = lamN G uu e a) :
    (List.range q).foldl (fun s b => s + (9 - popc 5 (lookup asg b) - getL (mkCtx q cq F m).degQ b)) 0 =
      ∑ b ∈ Finset.range q, (9 - popc 5 (lamN G uu e b) - degQb q cq b) := by
  rw [foldl_sum, Nat.zero_add]
  apply Finset.sum_congr rfl
  intro b hb
  have hb' := mem_range.1 hb
  rw [hlk b hb', getL_degQ b hb']

theorem nwc_pos (H : Hyp G C uu e q cq F m) (u : Nat) (hu : u < 5)
    (h : 0 < m.getD u 0 - ((List.range q).filter fun a => mem (lamN G uu e a) u).length) :
    ∃ t, t ∈ NWC C uu e q u := by
  have := nW_le H u hu
  exact Finset.card_pos.1 (by omega)

theorem wcheck_true (H : Hyp G C uu e q cq F m) (v0 : V) (asg : List (Nat × Nat))
    (hlk : ∀ a < q, lookup asg a = lamN G uu e a) : (mkCtx q cq F m).wcheck asg = true := by
  have hcnt : ∀ u, ((List.range (mkCtx q cq F m).q).filter fun a => mem (lookup asg a) u).length =
      ((List.range q).filter fun a => mem (lamN G uu e a) u).length := fun u => by rw [mkCtx_q, cnt_eq asg hlk u]
  have hfree := free_eq (cq := cq) (F := F) (m := m) asg hlk
  unfold Ctx.wcheck
  dsimp only
  simp only [hcnt, mkCtx_F, mkCtx_m, mkCtx_q] at *
  rw [hfree]
  split
  · rename_i h
    exfalso
    obtain ⟨u, hu, hgt⟩ := List.any_eq_true.1 h
    have := cnt_cap H u (List.mem_range.1 hu)
    simp only [decide_eq_true_eq] at hgt; omega
  · split
    · rename_i _ h
      exfalso
      obtain ⟨u, hu, hc⟩ := List.any_eq_true.1 h
      have hu4 := List.mem_range.1 hu
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true] at hc
      obtain ⟨hpos, hc⟩ := hc
      obtain ⟨t, ht⟩ := nwc_pos H u hu4 hpos
      obtain ⟨T, hT, _⟩ := adm_sub H v0 asg hlk hu4 ht
      rcases hc with hc | hc
      · rw [List.isEmpty_iff] at hc; rw [hc] at hT; simp at hT
      · obtain ⟨W0, hW0, hcard⟩ := Finset.exists_subset_card_eq (nW_le H u hu4)
        have := r5 H v0 asg hlk u hu4 W0 hW0
        rw [hcard] at this; omega
    · rw [List.all_eq_true]
      intro u hu
      rw [List.all_eq_true]
      intro v hv
      have hu4 := List.mem_range.1 hu
      have hv4 := List.mem_range.1 hv
      have hNu := nW_le H u hu4
      have hNv := nW_le H v hv4
      split
      · rfl
      · rename_i h1
        split
        · rfl
        · rename_i h2
          split
          · rfl
          · rename_i h3
            simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, not_or] at h1
            simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, not_and, Nat.not_lt] at h2
            simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq, not_and, Nat.not_lt] at h3
            obtain ⟨⟨_, hu0⟩, hv0⟩ := h1
            have hex : ∃ t ∈ NWC C uu e q u, ∃ t' ∈ NWC C uu e q v, t ≠ t' := by
              by_cases huv : u = v
              · subst huv
                have h2' := h2 rfl
                obtain ⟨t, ht, t', ht', hne⟩ := Finset.one_lt_card.1 (by omega : 1 < (NWC C uu e q u).card)
                exact ⟨t, ht, t', ht', hne⟩
              · have h3' := h3 huv
                by_cases hbig : 2 ≤ m.getD u 0 - ((List.range q).filter fun a => mem (lamN G uu e a) u).length
                · obtain ⟨t', ht'⟩ := Finset.card_pos.1 (by omega : 0 < (NWC C uu e q v).card)
                  obtain ⟨t, ht, hne⟩ := Finset.exists_mem_ne (by omega : 1 < (NWC C uu e q u).card) t'
                  exact ⟨t, ht, t', ht', hne⟩
                · have : 2 ≤ m.getD v 0 - ((List.range q).filter fun a => mem (lamN G uu e a) v).length := by
                    have := Nat.le_max_left (m.getD u 0 - ((List.range q).filter fun a => mem (lamN G uu e a) u).length)
                      (m.getD v 0 - ((List.range q).filter fun a => mem (lamN G uu e a) v).length)
                    have := Nat.le_max_right (m.getD u 0 - ((List.range q).filter fun a => mem (lamN G uu e a) u).length)
                      (m.getD v 0 - ((List.range q).filter fun a => mem (lamN G uu e a) v).length)
                    rcases Nat.le_total (m.getD u 0 - ((List.range q).filter fun a => mem (lamN G uu e a) u).length)
                      (m.getD v 0 - ((List.range q).filter fun a => mem (lamN G uu e a) v).length) with hle | hle
                    · rw [Nat.max_eq_right hle] at h3'; exact h3'
                    · rw [Nat.max_eq_left hle] at h3'; omega
                  obtain ⟨t, ht⟩ := Finset.card_pos.1 (by omega : 0 < (NWC C uu e q u).card)
                  obtain ⟨t', ht', hne⟩ := Finset.exists_mem_ne (by omega : 1 < (NWC C uu e q v).card) t
                  exact ⟨t, ht, t', ht', Ne.symm hne⟩
            obtain ⟨t, ht, t', ht', hne⟩ := hex
            obtain ⟨S, hS, hSs⟩ := adm_sub H v0 asg hlk hu4 ht
            obtain ⟨T, hT, hTs⟩ := adm_sub H v0 asg hlk hv4 ht'
            exact List.any_eq_true.2 ⟨S, hS, List.any_eq_true.2 ⟨T, hT, St_compat H v0 ht ht' hne hSs hTs⟩⟩

theorem lookup_eq (asg : List (Nat × Nat)) (hasg : ∀ p ∈ asg, p.2 = lamN G uu e p.1) (a : Nat)
    (ha : ∃ p ∈ asg, p.1 = a) : lookup asg a = lamN G uu e a := by
  unfold lookup
  cases hf : asg.find? (·.1 == a) with
  | none =>
    obtain ⟨p, hp, rfl⟩ := ha
    have := List.find?_eq_none.1 hf p hp
    simp at this
  | some p =>
    have h1 := List.find?_some hf
    have h2 := List.mem_of_find?_eq_some hf
    simp only [beq_iff_eq] at h1
    simp only
    rw [hasg p h2, h1]

theorem lamN_lt (a : Nat) : lamN G uu e a < 32 := maskOf_lt _ 5

theorem recL_true (H : Hyp G C uu e q cq F m) (v0 : V) : ∀ (rest : List Nat) (asg : List (Nat × Nat)),
    (∀ p ∈ asg, p.2 = lamN G uu e p.1) → (∀ a ∈ rest, a < q) → (∀ a < q, a ∈ rest ∨ ∃ p ∈ asg, p.1 = a) →
    (mkCtx q cq F m).recL rest asg = true := by
  intro rest
  induction rest with
  | nil =>
    intro asg hasg _ hcov
    unfold Ctx.recL
    refine wcheck_true H v0 asg (fun a ha => lookup_eq asg hasg a ?_)
    rcases hcov a ha with h | h
    · simp at h
    · exact h
  | cons a rest ih =>
    intro asg hasg hrest hcov
    unfold Ctx.recL
    have ha := hrest a (by simp)
    refine List.any_eq_true.2 ⟨lamN G uu e a, List.mem_range.2 (lamN_lt a), ?_⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨⟨deg_ok H a ha, r1_ok H v0 a a⟩, ?_⟩, ?_⟩
    · rw [List.all_eq_true]
      intro p hp
      rw [hasg p hp]; exact r1_ok H v0 a p.1
    · apply ih
      · intro p hp
        rcases List.mem_cons.1 hp with rfl | hp
        · rfl
        · exact hasg p hp
      · exact fun x hx => hrest x (List.mem_cons_of_mem _ hx)
      · intro x hx
        rcases hcov x hx with h | ⟨p, hp, hpx⟩
        · rcases List.mem_cons.1 h with rfl | h
          · exact Or.inr ⟨(x, lamN G uu e x), by simp, rfl⟩
          · exact Or.inl h
        · exact Or.inr ⟨p, List.mem_cons_of_mem _ hp, hpx⟩

theorem mem_insD (c : Ctx) (x z : Nat) : ∀ l : List Nat, z ∈ insD c x l ↔ z = x ∨ z ∈ l := by
  intro l
  induction l with
  | nil => simp [insD]
  | cons y ys ih =>
    simp only [insD]
    split
    · simp
    · simp only [List.mem_cons, ih]; tauto

theorem mem_orderQ (c : Ctx) (z : Nat) : z ∈ orderQ c ↔ z < c.q := by
  unfold orderQ
  have : ∀ l : List Nat, z ∈ l.foldr (fun a acc => insD c a acc) [] ↔ z ∈ l := by
    intro l
    induction l with
    | nil => simp
    | cons y ys ih => simp only [List.foldr_cons, mem_insD, ih, List.mem_cons]
  rw [this, List.mem_range]

/-- **Soundness of check43**: the actual configuration is accepted -/
theorem check43_sound (H : Hyp G C uu e q cq F m) : check43 q cq F m = true := by
  unfold check43
  dsimp only
  apply recL_true H (uu 0)
  · intro p hp; simp at hp
  · intro a ha; have := (mem_orderQ _ a).1 ha; rwa [mkCtx_q] at this
  · intro a ha; left; rw [mem_orderQ, mkCtx_q]; exact ha

/-- a closed vector admits no (4,3) configuration -/
theorem not_hyp_of_closed (h : check43 q cq F m = false) : ¬ Hyp G C uu e q cq F m := by
  intro H
  rw [check43_sound H] at h
  exact absurd h (by decide)

end K4D9U5
end
