module

public import K4D9P.QGlue
public import K4D9P.QTree
public import K4D9P.Cell43.Pat

/-!
K4D9P.Cell43.BadQ — generic glue for the (4,3) link at Δ = 9 (phase B1; native, Neon review pending).
`BadQ q cq E`: for every F representative r < 11, no configuration satisfies `HypJ … q cq (REPS r) (37 + |F| - E)`
(need = 43 - (6 - |F|) - E). Jobs prove `BadQ` for the listed Q graphs; `BadQ.relabel` transports it along a relabelling
checked by `relabOK` (one kernel `decide` per mask); `close7_of` assembles the 7-vertex case from a Q-list tree (`PQ`), QH
cores (`CoreA`: Lemma QH as the sum bound need ≤ 4A, F-free) and survivor lemmas (`Surv7`).
-/

@[expose] public section
namespace K4D9P
open SimpleGraph K4D9C K4D9P.Cell43

universe u

def BadQ (q : Nat) (cq : List (Nat × Nat)) (E : Nat) : Prop :=
  ∀ (V : Type u) [Fintype V] [DecidableEq V] (G C : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel C.Adj]
    (uu e : Nat → V) (r : Nat), r < 11 →
    HypJ G C uu e q cq (REPS.getD r []) (37 + (REPS.getD r []).length - E) → False

/-- τ (as a list) is a permutation of {0..q-1} with adjQ L a b = adjQ cq (τ a) (τ b), and L lives on {0..q-1} -/
def relabOK (q : Nat) (τ : List Nat) (L cq : List (Nat × Nat)) : Bool :=
  (List.range q).all (fun a => decide (τ.getD a 0 < q)) &&
  (List.range q).all (fun a => (List.range q).all fun b => (τ.getD a 0 != τ.getD b 0) || a == b) &&
  (List.range q).all (fun a => (List.range q).all fun b => adjQ L a b == adjQ cq (τ.getD a 0) (τ.getD b 0)) &&
  L.all (fun p => decide (p.1 < q) && decide (p.2 < q))

theorem relabOK_spec {q : Nat} {τ : List Nat} {L cq : List (Nat × Nat)} (h : relabOK q τ L cq = true) :
    (∀ a < q, τ.getD a 0 < q) ∧ (∀ a < q, ∀ b < q, τ.getD a 0 = τ.getD b 0 → a = b) ∧
    (∀ a < q, ∀ b < q, adjQ L a b = adjQ cq (τ.getD a 0) (τ.getD b 0)) ∧ (∀ p ∈ L, p.1 < q ∧ p.2 < q) := by
  simp only [relabOK, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  refine ⟨fun a ha => by simpa using h1 a ha, fun a ha b hb hab => ?_, fun a ha b hb => by simpa using h3 a ha b hb,
    fun p hp => by simpa using h4 p hp⟩
  have := h2 a ha b hb
  simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at this
  rcases this with h | h
  · exact absurd hab h
  · exact h

theorem BadQ.relabel {q : Nat} {L cq : List (Nat × Nat)} {E : Nat} (h : BadQ.{u} q L E) (τ : List Nat)
    (hok : relabOK q τ L cq = true) : BadQ.{u} q cq E := by
  intro V _ _ G C _ _ uu e r hr H
  obtain ⟨h1, h2, h3, h4⟩ := relabOK_spec hok
  exact h V G C uu (fun a => e (τ.getD a 0)) r hr (H.relabel (fun a => τ.getD a 0) h1 h2 L h3 h4)

/-- Lemma QH as a sum bound: a QH certificate with bound A forces need ≤ 4A -/
theorem HypJ.qh_sum {V : Type*} [Fintype V] [DecidableEq V] {G C : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel C.Adj]
    {uu e : Nat → V} {q : Nat} {cq F : List (Nat × Nat)} {need : Nat} (H : HypJ G C uu e q cq F need)
    {pw : List (List Nat)} {Lf : List Nat} {A : Nat} (hc : qhCert q cq pw Lf A = true) : need ≤ 4 * A := by
  have HH := H.toHyp [nC C uu 0, nC C uu 1, nC C uu 2, nC C uu 3] (fun x hx => by
    rcases (by omega : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3) with rfl | rfl | rfl | rfl <;> exact le_refl _)
  have h0 := qh_bound HH hc 0 (by omega)
  have h1 := qh_bound HH hc 1 (by omega)
  have h2 := qh_bound HH hc 2 (by omega)
  have h3 := qh_bound HH hc 3 (by omega)
  simp only [List.getD_cons_zero, List.getD_cons_succ] at h0 h1 h2 h3
  have := H.big
  omega

/-- a QH core mask c with sum bound A: every job on C[Q] ⊇ c has need ≤ 4A (for every F) -/
def CoreA (A c : Nat) : Prop :=
  ∀ (V : Type u) [Fintype V] [DecidableEq V] (G C : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel C.Adj]
    (uu e : Nat → V) (F : List (Nat × Nat)) (need : Nat), HypJ G C uu e 7 (cqOf c) F need → 4 * A < need → False

theorem CoreA.ofCert {A A' c : Nat} {pw : List (List Nat)} {Lf : List Nat} (hc : qhCert 7 (cqOf c) pw Lf A' = true)
    (hA : A' ≤ A) : CoreA.{u} A c := by
  intro V _ _ G C _ _ uu e F need H hn
  have := H.qh_sum hc
  omega

theorem CoreA.relabel {A c0 c : Nat} (h : CoreA.{u} A c0) (τ : List Nat) (hok : relabOK 7 τ (cqOf c0) (cqOf c) = true) :
    CoreA.{u} A c := by
  intro V _ _ G C _ _ uu e F need H hn
  obtain ⟨h1, h2, h3, h4⟩ := relabOK_spec hok
  exact h V G C uu (fun a => e (τ.getD a 0)) F need (H.relabel (fun a => τ.getD a 0) h1 h2 _ h3 h4) hn

/-- a 7-vertex survivor mask has no configuration (given non-isolated labels) -/
def Surv7 (E qm : Nat) : Prop :=
  ∀ (V : Type u) [Fintype V] [DecidableEq V] (G C : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel C.Adj]
    (uu e : Nat → V) (r : Nat), r < 11 →
    HypJ G C uu e 7 (cqOf qm) (REPS.getD r []) (37 + (REPS.getD r []).length - E) → qmOf C e = qm →
    (∀ a < 7, ∃ b < 7, C.Adj (e a) (e b)) → False

theorem Surv7.ofBad {E qm : Nat} (h : BadQ.{u} 7 (cqOf qm) E) : Surv7.{u} E qm :=
  fun V _ _ G C _ _ uu e r hr H _ _ => h V G C uu e r hr H

theorem Surv7.ofIso {E qm : Nat} (a : Nat) (ha : a < 7) (hno : ∀ b < 7, adjQ (cqOf qm) a b = false) : Surv7.{u} E qm :=
  fun _ _ _ _ C _ _ _ e _ _ _ hq hiso => iso_contra (C := C) (e := e) hq hiso a ha hno

theorem forall_mem_of_append {α : Type*} {P : α → Prop} {l l1 l2 : List α} (h : l = l1 ++ l2) (h1 : ∀ x ∈ l1, P x)
    (h2 : ∀ x ∈ l2, P x) : ∀ x ∈ l, P x := by
  subst h; intro x hx
  rcases List.mem_append.1 hx with hx | hx
  · exact h1 x hx
  · exact h2 x hx

/-- the 7-vertex (4,3) case at e(Q) = E from the tree, the cores, the class certificates and the survivors -/
theorem close7_of {E A : Nat} {cores survs : List Nat} (hroot : PQ E cores survs 0 0)
    (hcores : ∀ c ∈ cores, CoreA.{u} A c) (hA : 4 * A < 37 - E) (hsv : ∀ qm ∈ survs, Surv7.{u} E qm)
    {V : Type u} [Fintype V] [DecidableEq V] {G C : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel C.Adj]
    {uu e : Nat → V} {cq : List (Nat × Nat)} (r : Nat) (hr : r < 11)
    (H : HypJ G C uu e 7 cq (REPS.getD r []) (37 + (REPS.getD r []).length - E)) (hE : popc 21 (qmOf C e) = E)
    (hiso : ∀ a < 7, ∃ b < 7, C.Adj (e a) (e b)) : False := by
  obtain ⟨e', H', hs, hp, hiso'⟩ := sorted_setup H hiso
  rcases hroot (qmOf C e') (maskOf_lt _ _) (fun p hp => absurd hp (Nat.not_lt_zero _)) (hp.trans hE) hs with
    ⟨c, hc, hsub⟩ | hsv'
  · have hmem : cores.getD c 0 ∈ cores := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc]; exact List.getElem_mem hc
    classical
    exact hcores _ hmem V G _ uu e' _ _ (H'.restrict (fun a _ b _ => adjQ_cqOf_sub hsub a b) (cqOf_lt _)) (by omega)
  · exact hsv _ hsv' V G C uu e' r hr H' rfl hiso'

end K4D9P
end
