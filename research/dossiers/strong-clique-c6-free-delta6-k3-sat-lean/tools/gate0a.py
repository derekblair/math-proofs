#!/usr/bin/env python3
"""Gate 0A: Realistic ~300-LOC module+--setup calibration (PLAN_D6_v2 §7.2 + E3/E5)."""

import os
import sys

sys.path.insert(0, "/workspace/research/STRC6/d6sat/tools")
from gen_setup import write_setup_json
from lean_build import build_lean_env, run_lean_once

PILOT_DIR = "/tmp/D6PILOT"
SRC_DIR = os.path.join(PILOT_DIR, "src")
OLEAN_DIR = os.path.join(PILOT_DIR, "olean")
SETUP_DIR = os.path.join(PILOT_DIR, "setup")

PROBE_A_SRC = r"""module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Data.Sym.Sym2
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify
import Mathlib.Tactic.Linarith

namespace Gate0A

open scoped Classical
open SimpleGraph Finset

@[expose] public section

def StrongAdj {V : Type*} (G : SimpleGraph V) (e₁ e₂ : Sym2 V) : Prop :=
  ∃ a b : V, a ∈ e₁ ∧ b ∈ e₂ ∧ (a = b ∨ G.Adj a b)

structure IsStrongClique {V : Type*} (G : SimpleGraph V) (C : Finset (Sym2 V)) (T : ℕ) : Prop where
  card_ge : T ≤ C.card
  subset_edges : ∀ e ∈ C, e ∈ G.edgeSet
  pairwise_strong : ∀ e₁ ∈ C, ∀ e₂ ∈ C, StrongAdj G e₁ e₂

def MaxDegreeLe {V : Type*} [Fintype V] (G : SimpleGraph V) (Δ : ℕ) : Prop :=
  ∀ v : V, G.degree v ≤ Δ

structure ReducedWitness (Δ T : ℕ) where
  n' : ℕ
  r₀ : ℕ
  G' : SimpleGraph (Fin n')
  C' : Finset (Sym2 (Fin n'))
  hr₀_ge : 2 ≤ r₀
  hr₀_le_n' : r₀ ≤ n'
  hr₀_le_two_Δ : r₀ ≤ 2 * Δ
  hT_tight : T ≤ Δ * (r₀ - 2) + 1
  hT_bound : T ≤ (Δ - 1) * r₀ + 1
  hn'_bound : n' ≤ r₀ + (Δ - 1) * (r₀ - 2)
  hhandshaking : 2 * T ≤ n' * Δ
  hmaxDeg : MaxDegreeLe G' Δ
  hclique : IsStrongClique G' C' T
  hseed_mem : s(⟨0, by omega⟩, ⟨1, by omega⟩) ∈ C'
  hR₀_in : ∀ v : Fin n', 2 ≤ v.1 → v.1 < r₀ →
    G'.Adj ⟨0, by omega⟩ v ∨ G'.Adj ⟨1, by omega⟩ v
  hR₀_out : ∀ v : Fin n', r₀ ≤ v.1 →
    ¬ G'.Adj ⟨0, by omega⟩ v ∧ ¬ G'.Adj ⟨1, by omega⟩ v
  hall_meet_R₀ : ∀ e ∈ C', ∃ u ∈ e, u.1 < r₀
  hvertex_min : ∀ v : Fin n', ∃ e ∈ C', v ∈ e
  houtside_to_S : ∀ o : Fin n', r₀ ≤ o.1 →
    ∃ s : Fin n', 2 ≤ s.1 ∧ s.1 < r₀ ∧ s(s, o) ∈ C'
  hmin_nbhd : ∀ u v : Fin n', s(u, v) ∈ C' →
    r₀ ≤ (G'.neighborFinset u ∪ G'.neighborFinset v).card

noncomputable def S_set {Δ T : ℕ} (w : ReducedWitness Δ T) : Finset (Fin w.n') :=
  Finset.univ.filter fun s => 2 ≤ s.1 ∧ s.1 < w.r₀

noncomputable def O_set {Δ T : ℕ} (w : ReducedWitness Δ T) : Finset (Fin w.n') :=
  Finset.univ.filter fun o => w.r₀ ≤ o.1

noncomputable def a_S {Δ T : ℕ} (w : ReducedWitness Δ T) : ℕ :=
  (w.G'.edgeFinset.filter fun e => ∀ v ∈ e, v ∈ S_set w).card

noncomputable def s_S (Δ : ℕ) {T : ℕ} (w : ReducedWitness Δ T) : ℕ :=
  ∑ s ∈ S_set w, (Δ - w.G'.degree s)

noncomputable def edgesMeetR0 {Δ T : ℕ} (w : ReducedWitness Δ T) : Finset (Sym2 (Fin w.n')) :=
  w.G'.edgeFinset.filter fun e => ∃ v ∈ e, v.1 < w.r₀

noncomputable def nonCliqueR0 {Δ T : ℕ} (w : ReducedWitness Δ T) : ℕ :=
  (edgesMeetR0 w \ w.C').card

noncomputable def k11_count {Δ T : ℕ} (w : ReducedWitness Δ T) : ℕ :=
  (w.G'.neighborFinset ⟨0, by have := w.hr₀_ge; have := w.hr₀_le_n'; omega⟩ ∩
   w.G'.neighborFinset ⟨1, by have := w.hr₀_ge; have := w.hr₀_le_n'; omega⟩).card

noncomputable def b_all {Δ T : ℕ} (w : ReducedWitness Δ T) : ℕ :=
  (w.G'.edgeFinset.filter fun e => (∃ s ∈ S_set w, s ∈ e) ∧ (∃ o ∈ O_set w, o ∈ e)).card

lemma sym2_exists_pair {V : Type*} (e : Sym2 V) : ∃ u v : V, e = s(u, v) := by
  induction e using Sym2.ind with
  | _ u v => exact ⟨u, v, rfl⟩

lemma defect_bound_of_union_ge {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {Δ r₀ : ℕ}
    (hΔ : MaxDegreeLe G Δ) {u v : V}
    (hr : r₀ ≤ (G.neighborFinset u ∪ G.neighborFinset v).card) :
    (Δ - G.degree u) + (Δ - G.degree v) + (G.neighborFinset u ∩ G.neighborFinset v).card ≤
      2 * Δ - r₀ := by
  have hu : G.degree u ≤ Δ := hΔ u
  have hv : G.degree v ≤ Δ := hΔ v
  have hie := Finset.card_union_add_card_inter (G.neighborFinset u) (G.neighborFinset v)
  rw [G.card_neighborFinset_eq_degree, G.card_neighborFinset_eq_degree] at hie
  have hle_2d : r₀ ≤ 2 * Δ := by omega
  zify [hu, hv, hle_2d]
  zify at hie hr
  linarith

theorem reduced_defect_inequality {Δ T : ℕ} (w : ReducedWitness Δ T)
    {u v : Fin w.n'} (huv : s(u, v) ∈ w.C') :
    (Δ - w.G'.degree u) + (Δ - w.G'.degree v) +
      (w.G'.neighborFinset u ∩ w.G'.neighborFinset v).card ≤ 2 * Δ - w.r₀ :=
  defect_bound_of_union_ge w.G' w.hmaxDeg (w.hmin_nbhd u v huv)

theorem reduced_min_degree {Δ T : ℕ} (w : ReducedWitness Δ T) (v : Fin w.n') :
    w.r₀ - Δ ≤ w.G'.degree v := by
  rcases w.hvertex_min v with ⟨e, he, hve⟩
  obtain ⟨x, y, rfl⟩ := sym2_exists_pair e
  have hdef := reduced_defect_inequality w he
  have hx := w.hmaxDeg x
  have hy := w.hmaxDeg y
  have hr2 := w.hr₀_le_two_Δ
  simp only [Sym2.mem_iff] at hve
  rcases hve with rfl | rfl <;> omega

lemma S_set_card {Δ T : ℕ} (w : ReducedWitness Δ T) :
    (S_set w).card = w.r₀ - 2 := by
  have hr₀_ge := w.hr₀_ge
  have hr₀_le := w.hr₀_le_n'
  unfold S_set
  rw [← Fintype.card_fin (w.r₀ - 2), ← Finset.card_univ]
  refine Finset.card_bij
    (fun (s : Fin w.n') (hs : s ∈ Finset.univ.filter fun s : Fin w.n' => 2 ≤ s.1 ∧ s.1 < w.r₀) =>
      (⟨s.1 - 2, by have := (Finset.mem_filter.mp hs).2; omega⟩ : Fin (w.r₀ - 2)))
    ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro s₁ hs₁ s₂ hs₂ h
    have h1 := (Finset.mem_filter.mp hs₁).2
    have h2 := (Finset.mem_filter.mp hs₂).2
    have hv := congrArg Fin.val h
    dsimp at hv
    exact Fin.ext (by omega)
  · intro j _
    refine ⟨⟨j.1 + 2, by omega⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega⟩, ?_⟩
    exact Fin.ext (by dsimp; omega)

lemma O_set_card {Δ T : ℕ} (w : ReducedWitness Δ T) :
    (O_set w).card = w.n' - w.r₀ := by
  have hr₀_le := w.hr₀_le_n'
  unfold O_set
  rw [← Fintype.card_fin (w.n' - w.r₀), ← Finset.card_univ]
  refine Finset.card_bij
    (fun (o : Fin w.n') (ho : o ∈ Finset.univ.filter fun o : Fin w.n' => w.r₀ ≤ o.1) =>
      (⟨o.1 - w.r₀, by have := (Finset.mem_filter.mp ho).2; omega⟩ : Fin (w.n' - w.r₀)))
    ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro o₁ ho₁ o₂ ho₂ h
    have h1 := (Finset.mem_filter.mp ho₁).2
    have h2 := (Finset.mem_filter.mp ho₂).2
    have hv := congrArg Fin.val h
    dsimp at hv
    exact Fin.ext (by omega)
  · intro j _
    refine ⟨⟨j.1 + w.r₀, by omega⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, ?_⟩
    exact Fin.ext (by dsimp; omega)

private lemma clique_sub_edgesMeetR0 {Δ T : ℕ} (w : ReducedWitness Δ T) :
    w.C' ⊆ edgesMeetR0 w := by
  intro e he
  refine Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr (w.hclique.subset_edges e he), ?_⟩
  exact w.hall_meet_R₀ e he

private lemma degree_eq_card_edgeFinset_filter {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (v : V) :
    G.degree v = (G.edgeFinset.filter fun e => v ∈ e).card := by
  rw [← G.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun u _ => s(v, u)) ?_ ?_ ?_
  · intro u hu
    rw [SimpleGraph.mem_neighborFinset] at hu
    exact Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr hu, by simp⟩
  · intro u₁ _ u₂ _ h
    rw [Sym2.eq_iff] at h
    rcases h with ⟨_, h2⟩ | ⟨h1, h2⟩
    · exact h2
    · exact h2.trans h1
  · intro e he
    rcases Finset.mem_filter.mp he with ⟨heG, hve⟩
    obtain ⟨x, y, rfl⟩ := sym2_exists_pair e
    have hadj : G.Adj x y := (G.mem_edgeSet).mp (SimpleGraph.mem_edgeFinset.mp heG)
    simp only [Sym2.mem_iff] at hve
    rcases hve with rfl | rfl
    · exact ⟨y, (G.mem_neighborFinset v y).mpr hadj, rfl⟩
    · exact ⟨x, (G.mem_neighborFinset v x).mpr hadj.symm, Sym2.eq_swap⟩

private lemma double_count_bipartite {α β : Type*} (A : Finset α) (B : Finset β)
    (R : α → β → Prop) [DecidablePred (fun p : α × β => R p.1 p.2)]
    [∀ a, DecidablePred (R a)] [∀ b, DecidablePred (fun a => R a b)] (f : α → ℕ) :
    ∑ a ∈ A, ∑ _b ∈ B.filter (R a), f a = ∑ b ∈ B, ∑ a ∈ A.filter (fun a => R a b), f a := by
  calc ∑ a ∈ A, ∑ _b ∈ B.filter (R a), f a
      = ∑ a ∈ A, ∑ b ∈ B, if R a b then f a else 0 := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_filter]
    _ = ∑ b ∈ B, ∑ a ∈ A, if R a b then f a else 0 := Finset.sum_comm
    _ = ∑ b ∈ B, ∑ a ∈ A.filter (fun a => R a b), f a := by
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [← Finset.sum_filter]

theorem lemma3_budget_eq {Δ T : ℕ} (w : ReducedWitness Δ T) :
    a_S w + s_S Δ w + nonCliqueR0 w + w.C'.card = Δ * (w.r₀ - 2) + 1 := by
  have h0_lt : 0 < w.n' := by have := w.hr₀_ge; have := w.hr₀_le_n'; omega
  have h1_lt : 1 < w.n' := by have := w.hr₀_ge; have := w.hr₀_le_n'; omega
  let seed : Sym2 (Fin w.n') := s(⟨0, h0_lt⟩, ⟨1, h1_lt⟩)
  have hseed_mem : seed ∈ edgesMeetR0 w := clique_sub_edgesMeetR0 w w.hseed_mem
  have hsum_deg :
      ∑ s ∈ S_set w, w.G'.degree s =
        ∑ e ∈ edgesMeetR0 w, ((S_set w).filter fun s => s ∈ e).card := by
    calc ∑ s ∈ S_set w, w.G'.degree s
        = ∑ s ∈ S_set w, ((edgesMeetR0 w).filter fun e => s ∈ e).card := by
            refine Finset.sum_congr rfl fun s hs => ?_
            rw [degree_eq_card_edgeFinset_filter]
            congr 1
            ext e
            simp only [Finset.mem_filter, edgesMeetR0]
            constructor
            · rintro ⟨he, hse⟩; exact ⟨⟨he, ⟨s, hse, (Finset.mem_filter.mp hs).2.2⟩⟩, hse⟩
            · rintro ⟨⟨he, _⟩, hse⟩; exact ⟨he, hse⟩
      _ = ∑ s ∈ S_set w, ∑ _e ∈ (edgesMeetR0 w).filter (fun e => s ∈ e), 1 := by simp
      _ = ∑ e ∈ edgesMeetR0 w, ∑ _s ∈ (S_set w).filter (fun s => s ∈ e), 1 :=
            double_count_bipartite (S_set w) (edgesMeetR0 w) (fun s e => s ∈ e) (fun _ => 1)
      _ = ∑ e ∈ edgesMeetR0 w, ((S_set w).filter fun s => s ∈ e).card := by simp
  have hpt : ∀ e ∈ edgesMeetR0 w,
      ((S_set w).filter fun s => s ∈ e).card + (if e = seed then 1 else 0) =
        1 + (if ∀ v ∈ e, v ∈ S_set w then 1 else 0) := by
    intro e he
    have heG : e ∈ w.G'.edgeSet := SimpleGraph.mem_edgeFinset.mp (Finset.mem_filter.mp he).1
    have hmeet : ∃ v ∈ e, v.1 < w.r₀ := (Finset.mem_filter.mp he).2
    obtain ⟨u, v, rfl⟩ := sym2_exists_pair e
    have hadj : w.G'.Adj u v := (w.G'.mem_edgeSet).mp heG
    have huv : u ≠ v := w.G'.ne_of_adj hadj
    have hcard_S :
        ((S_set w).filter fun s => s ∈ s(u, v)).card =
          (if u ∈ S_set w then 1 else 0) + (if v ∈ S_set w then 1 else 0) := by
      have hset : (S_set w).filter (fun s => s ∈ s(u, v)) =
          ({u, v} : Finset (Fin w.n')).filter (fun s => s ∈ S_set w) := by
        ext s; simp [Sym2.mem_iff, and_comm]
      rw [hset]
      by_cases hu : u ∈ S_set w <;> by_cases hv : v ∈ S_set w
      · have : ({u, v} : Finset (Fin w.n')).filter (fun s => s ∈ S_set w) = {u, v} := by
          ext s; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
          exact ⟨fun h => h.1, fun h => ⟨h, by rcases h with rfl | rfl <;> assumption⟩⟩
        rw [this, Finset.card_pair huv, if_pos hu, if_pos hv]
      · have : ({u, v} : Finset (Fin w.n')).filter (fun s => s ∈ S_set w) = {u} := by
          ext s; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl, hs⟩; rfl; exact absurd hs hv
          · rintro rfl; exact ⟨Or.inl rfl, hu⟩
        rw [this, Finset.card_singleton, if_pos hu, if_neg hv]
      · have : ({u, v} : Finset (Fin w.n')).filter (fun s => s ∈ S_set w) = {v} := by
          ext s; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl, hs⟩; exact absurd hs hu; rfl
          · rintro rfl; exact ⟨Or.inr rfl, hv⟩
        rw [this, Finset.card_singleton, if_neg hu, if_pos hv]
      · have : ({u, v} : Finset (Fin w.n')).filter (fun s => s ∈ S_set w) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro s hs
          simp only [Finset.mem_insert, Finset.mem_singleton] at hs
          rcases hs with rfl | rfl <;> assumption
        rw [this, Finset.card_empty, if_neg hu, if_neg hv]
    have hforall : (∀ x ∈ s(u, v), x ∈ S_set w) ↔ (u ∈ S_set w ∧ v ∈ S_set w) := by
      simp [Sym2.mem_iff]
    rw [hcard_S]
    by_cases hsd : s(u, v) = seed
    · have hu01 : u.1 < 2 ∧ v.1 < 2 := by
        rw [Sym2.eq_iff] at hsd
        rcases hsd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
      have huS : u ∉ S_set w := by simp [S_set]; omega
      have hvS : v ∉ S_set w := by simp [S_set]; omega
      have hall : ¬ (∀ x ∈ s(u, v), x ∈ S_set w) := by rw [hforall]; exact fun h => huS h.1
      rw [if_pos hsd, if_neg huS, if_neg hvS, if_neg hall]
    · have hnot01 : ¬ (u.1 < 2 ∧ v.1 < 2) := by
        intro ⟨hu2, hv2⟩
        apply hsd
        have hne_val : u.1 ≠ v.1 := fun h => huv (Fin.ext h)
        by_cases hu0 : u.1 = 0
        · have hv1 : v.1 = 1 := by omega
          have : u = ⟨0, h0_lt⟩ := Fin.ext hu0
          have : v = ⟨1, h1_lt⟩ := Fin.ext hv1
          subst_vars; rfl
        · have hu1 : u.1 = 1 := by omega
          have hv0 : v.1 = 0 := by omega
          have : u = ⟨1, h1_lt⟩ := Fin.ext hu1
          have : v = ⟨0, h0_lt⟩ := Fin.ext hv0
          subst_vars; exact Sym2.eq_swap
      have horS : u ∈ S_set w ∨ v ∈ S_set w := by
        rcases hmeet with ⟨z, hz, hz_lt⟩
        simp only [Sym2.mem_iff] at hz
        rcases hz with hzu | hzv
        · rw [hzu] at hz_lt
          by_cases hu2 : 2 ≤ u.1
          · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu2, hz_lt⟩)
          · have hv_lt : v.1 < w.r₀ := by
              by_contra hv_ge
              push Not at hv_ge
              have hno := w.hR₀_out v hv_ge
              by_cases hu0 : u.1 = 0
              · exact hno.1 ((Fin.ext hu0 : u = ⟨0, h0_lt⟩) ▸ hadj)
              · exact hno.2 ((Fin.ext (by dsimp; omega) : u = ⟨1, h1_lt⟩) ▸ hadj)
            exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, hv_lt⟩)
        · rw [hzv] at hz_lt
          by_cases hv2 : 2 ≤ v.1
          · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv2, hz_lt⟩)
          · have hu_lt : u.1 < w.r₀ := by
              by_contra hu_ge
              push Not at hu_ge
              have hno := w.hR₀_out u hu_ge
              by_cases hv0 : v.1 = 0
              · exact hno.1 ((Fin.ext hv0 : v = ⟨0, h0_lt⟩) ▸ hadj.symm)
              · exact hno.2 ((Fin.ext (by dsimp; omega) : v = ⟨1, h1_lt⟩) ▸ hadj.symm)
            exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, hu_lt⟩)
      rw [if_neg hsd]
      by_cases huS : u ∈ S_set w <;> by_cases hvS : v ∈ S_set w
      · have hall : ∀ x ∈ s(u, v), x ∈ S_set w := hforall.mpr ⟨huS, hvS⟩
        rw [if_pos huS, if_pos hvS, if_pos hall]
      · have hall : ¬ (∀ x ∈ s(u, v), x ∈ S_set w) := by rw [hforall]; exact fun h => hvS h.2
        rw [if_pos huS, if_neg hvS, if_neg hall]
      · have hall : ¬ (∀ x ∈ s(u, v), x ∈ S_set w) := by rw [hforall]; exact fun h => huS h.1
        rw [if_neg huS, if_pos hvS, if_neg hall]
      · exfalso; rcases horS with h | h <;> contradiction
  have hsum_pt := Finset.sum_congr rfl hpt
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum_pt
  have hsum_seed : (∑ e ∈ edgesMeetR0 w, if e = seed then 1 else 0) = 1 := by simp [hseed_mem]
  have hsum_one : (∑ _e ∈ edgesMeetR0 w, 1) = (edgesMeetR0 w).card := by simp
  have hsum_aS : (∑ e ∈ edgesMeetR0 w, if ∀ v ∈ e, v ∈ S_set w then 1 else 0) = a_S w := by
    rw [← Finset.sum_filter]
    simp only [Finset.sum_const, smul_eq_mul, mul_one]
    congr 1
    ext e
    simp only [Finset.mem_filter, edgesMeetR0]
    constructor
    · rintro ⟨⟨he, _⟩, hall⟩; exact ⟨he, hall⟩
    · rintro ⟨he, hall⟩
      refine ⟨⟨he, ?_⟩, hall⟩
      obtain ⟨x, y, rfl⟩ := sym2_exists_pair e
      have hx := (Finset.mem_filter.mp (hall x (by simp))).2.2
      exact ⟨x, by simp, hx⟩
  rw [← hsum_deg, hsum_seed, hsum_one, hsum_aS] at hsum_pt
  have hsum_S_deg : ∑ s ∈ S_set w, w.G'.degree s + s_S Δ w = Δ * (w.r₀ - 2) := by
    unfold s_S
    rw [← Finset.sum_add_distrib]
    have hconst : ∀ s ∈ S_set w, w.G'.degree s + (Δ - w.G'.degree s) = Δ := fun s _ => by
      have := w.hmaxDeg s; omega
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, S_set_card, Nat.mul_comm]
  have hmeet_split : (edgesMeetR0 w).card = nonCliqueR0 w + w.C'.card := by
    unfold nonCliqueR0
    have hdisj : Disjoint (edgesMeetR0 w \ w.C') w.C' := Finset.sdiff_disjoint
    have hunion : (edgesMeetR0 w \ w.C') ∪ w.C' = edgesMeetR0 w :=
      Finset.sdiff_union_of_subset (clique_sub_edgesMeetR0 w)
    have hc := Finset.card_union_of_disjoint hdisj
    rw [hunion] at hc
    exact hc
  linarith

theorem ring_zify_probe (a b c d : ℕ) (h : a ≤ b) (h2 : c + b = d + a) :
    (b - a) * 2 + 2 * c = 2 * d := by
  zify [h] at h2 ⊢
  linarith

theorem ring_algebra_probe (Δ r₀ : ℕ) (hΔ : 1 ≤ Δ) :
    (Δ - 1) * r₀ + r₀ = Δ * r₀ := by
  zify [hΔ]
  ring

end

end Gate0A
"""

PROBE_B_SRC = r"""module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Combinatorics.SimpleGraph.LineGraph
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Data.Sym.Sym2
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
public import ProbeA

namespace Gate0A

open SimpleGraph

@[expose] public section

def C6Free {V : Type*} (G : SimpleGraph V) : Prop :=
  ¬ ∃ f : Fin 6 → V, Function.Injective f ∧
    ∀ i : Fin 6, G.Adj (f i) (f ⟨(i.1 + 1) % 6, Nat.mod_lt _ (Fin.pos i)⟩)

lemma strongAdj_of_lineGraph_edist_le_two
    {N : ℕ} (G : SimpleGraph (Fin N))
    {e₁ e₂ : Sym2 (Fin N)} (he₁ : e₁ ∈ G.edgeSet) (he₂ : e₂ ∈ G.edgeSet)
    (hed : G.lineGraph.edist ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ≤ 2) :
    StrongAdj G e₁ e₂ := by
  have hne_top : G.lineGraph.edist ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ≠ ⊤ := by
    intro htop
    rw [htop] at hed
    exact not_le_of_gt (WithTop.coe_lt_top (2 : ℕ)) hed
  rcases SimpleGraph.exists_walk_of_edist_ne_top hne_top with ⟨p, hp_len⟩
  have hlen : p.length ≤ 2 := by
    have : (p.length : ℕ∞) ≤ 2 := hp_len ▸ hed
    exact Nat.cast_le.mp this
  match p with
  | SimpleGraph.Walk.nil =>
    rcases Quot.exists_rep e₁ with ⟨⟨a, b⟩, rfl⟩
    exact ⟨a, a, Sym2.mem_mk_left a b, Sym2.mem_mk_left a b, Or.inl rfl⟩
  | SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil =>
    rcases hadj with ⟨_, x, hx1, hx2⟩
    exact ⟨x, x, hx1, hx2, Or.inl rfl⟩
  | @SimpleGraph.Walk.cons _ _ _ eMid _ h1 (SimpleGraph.Walk.cons h2 SimpleGraph.Walk.nil) =>
    rcases h1 with ⟨_, x, hx1, hxMid⟩
    rcases h2 with ⟨_, y, hyMid, hy2⟩
    by_cases hxy : x = y
    · exact ⟨x, x, hx1, hxy ▸ hy2, Or.inl rfl⟩
    · have hadj_xy : G.Adj x y := by
        have hmem_e : (eMid : Sym2 (Fin N)) ∈ G.edgeSet := eMid.2
        have heq : (eMid : Sym2 (Fin N)) = s(x, y) :=
          (Sym2.mem_and_mem_iff hxy).mp ⟨hxMid, hyMid⟩
        rw [heq] at hmem_e
        exact G.mem_edgeSet.mp hmem_e
      exact ⟨x, y, hx1, hy2, Or.inr hadj_xy⟩
  | SimpleGraph.Walk.cons _ (SimpleGraph.Walk.cons _ (SimpleGraph.Walk.cons _ _)) =>
    simp [SimpleGraph.Walk.length] at hlen

lemma c6Free_of_no_isCycle6
    {N : ℕ} (G : SimpleGraph (Fin N))
    (hC6 : ¬ ∃ (u : Fin N) (p : G.Walk u u), p.IsCycle ∧ p.length = 6) :
    C6Free G := by
  intro ⟨f, hf_inj, hf_adj⟩
  have h01 : G.Adj (f 0) (f 1) := hf_adj 0
  have h12 : G.Adj (f 1) (f 2) := hf_adj 1
  have h23 : G.Adj (f 2) (f 3) := hf_adj 2
  have h34 : G.Adj (f 3) (f 4) := hf_adj 3
  have h45 : G.Adj (f 4) (f 5) := hf_adj 4
  have h50 : G.Adj (f 5) (f 0) := hf_adj 5
  let p : G.Walk (f 0) (f 0) :=
    Walk.cons h01 (Walk.cons h12 (Walk.cons h23 (Walk.cons h34 (Walk.cons h45 (Walk.cons h50 Walk.nil)))))
  apply hC6
  refine ⟨f 0, p, ?_, rfl⟩
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · simp [p, hf_inj.eq_iff]
  · simp [p]
  · simp [p, hf_inj.eq_iff]

theorem probeB_uses_probeA {Δ T : ℕ} (w : ReducedWitness Δ T) :
    (S_set w).card = w.r₀ - 2 :=
  S_set_card w

end

end Gate0A
"""


def main() -> None:
    os.makedirs(SRC_DIR, exist_ok=True)
    os.makedirs(OLEAN_DIR, exist_ok=True)
    os.makedirs(SETUP_DIR, exist_ok=True)

    probe_a_lean = os.path.join(SRC_DIR, "ProbeA.lean")
    probe_b_lean = os.path.join(SRC_DIR, "ProbeB.lean")
    with open(probe_a_lean, "w", encoding="utf-8") as f:
        f.write(PROBE_A_SRC)
    with open(probe_b_lean, "w", encoding="utf-8") as f:
        f.write(PROBE_B_SRC)

    loc_a = len(PROBE_A_SRC.strip().splitlines())
    loc_b = len(PROBE_B_SRC.strip().splitlines())
    print(f"Gate 0A: ProbeA.lean={loc_a} LOC, ProbeB.lean={loc_b} LOC", flush=True)

    with open("/tmp/mlp.txt", "r", encoding="utf-8") as f:
        mlp_roots = [p for p in f.read().strip().split(":") if p]
    olean_roots = [OLEAN_DIR] + mlp_roots

    setup_a = os.path.join(SETUP_DIR, "ProbeA.setup.json")
    n_a = write_setup_json(probe_a_lean, "ProbeA", setup_a, olean_roots, [SRC_DIR], is_module=True)
    print(f"ProbeA setup.json: {n_a} importArts", flush=True)

    env = build_lean_env([OLEAN_DIR])
    res_a = run_lean_once(
        600,
        [
            f"--setup={setup_a}",
            "-j1", "-M", "1400", "-s", "65536", "-DElab.async=false",
            "-R", SRC_DIR,
            "-o", os.path.join(OLEAN_DIR, "ProbeA.olean"),
            probe_a_lean,
        ],
        probe_a_lean,
        env,
        "Gate0A",
        "ProbeA",
        observe_smaps=True,
    )
    print(f"ProbeA result: rc={res_a['rc']} wall={res_a['wall_s']}s VmHWM={res_a['vmhwm_mb']}MB Anon+Shmem={res_a['anon_mb']}MB smaps={res_a['smaps']}", flush=True)
    if res_a["rc"] != 0:
        print("ProbeA stdout:", res_a["stdout"])
        print("ProbeA stderr:", res_a["stderr"])
        sys.exit(1)

    setup_b = os.path.join(SETUP_DIR, "ProbeB.setup.json")
    n_b = write_setup_json(probe_b_lean, "ProbeB", setup_b, olean_roots, [SRC_DIR], is_module=True)
    print(f"ProbeB setup.json: {n_b} importArts", flush=True)

    res_b = run_lean_once(
        600,
        [
            f"--setup={setup_b}",
            "-j1", "-M", "1400", "-s", "65536", "-DElab.async=false",
            "-R", SRC_DIR,
            "-o", os.path.join(OLEAN_DIR, "ProbeB.olean"),
            probe_b_lean,
        ],
        probe_b_lean,
        env,
        "Gate0A",
        "ProbeB",
        observe_smaps=True,
    )
    print(f"ProbeB result: rc={res_b['rc']} wall={res_b['wall_s']}s VmHWM={res_b['vmhwm_mb']}MB Anon+Shmem={res_b['anon_mb']}MB smaps={res_b['smaps']}", flush=True)
    if res_b["rc"] != 0:
        print("ProbeB stdout:", res_b["stdout"])
        print("ProbeB stderr:", res_b["stderr"])
        sys.exit(1)

    hwm_a = res_a["vmhwm_mb"]
    hwm_b = res_b["vmhwm_mb"]
    if hwm_a is None or hwm_b is None or hwm_a > 1000 or hwm_b > 1000 or res_a["over_1gb"] or res_b["over_1gb"]:
        print(f"GATE 0A FAILED MEMORY CAP: ProbeA={hwm_a}MB, ProbeB={hwm_b}MB", flush=True)
        sys.exit(2)
    print(f"GATE 0A PASSED: ProbeA VmHWM={hwm_a}MB <= 1000MB, ProbeB VmHWM={hwm_b}MB <= 1000MB", flush=True)


if __name__ == "__main__":
    main()
