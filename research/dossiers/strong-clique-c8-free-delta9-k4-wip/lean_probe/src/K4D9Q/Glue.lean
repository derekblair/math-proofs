module

public import K4D9Q.Step
public import K4D9P.QHV

/-!
K4D9Q.Glue — from `Good` for the C-graph on a labelled vertex set to graph facts (native, Neon review pending). Mathlib.
`good_close`: a listed core embedding (each core with a `qhCert` at bound `A`) gives C-degree ≤ A outside the labels
(U-free Lemma QH, `K4D9P.HQ.deg`); an 8-cycle contradicts C₈-freeness; otherwise the graph is a listed class.
-/

@[expose] public section
namespace K4D9Q
open SimpleGraph K4D9C K4D9P K4D10M

variable {V : Type*} [Fintype V] [DecidableEq V] {G C : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel C.Adj]

/-- the C-adjacency on labels -/
def hOf (C : SimpleGraph V) [DecidableRel C.Adj] (e : Nat → V) : Nat → Nat → Bool := fun a b => decide (C.Adj (e a) (e b))

omit [Fintype V] [DecidableEq V] in
theorem hOf_sym (e : Nat → V) (n : Nat) : Sym (hOf C e) n := fun a _ b _ => by
  simp only [hOf]
  by_cases h : C.Adj (e a) (e b)
  · simp [h, h.symm]
  · have h' : ¬ C.Adj (e b) (e a) := fun h' => h h'.symm
    simp [h, h']

omit [Fintype V] [DecidableEq V] in
theorem hOf_irr (e : Nat → V) (n : Nat) : Irr (hOf C e) n := fun a _ => by simp [hOf]

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem no_c8 (hsc : SC G C) (hfree : ¬ cycleGraph 8 ⊑ G) (e : Nat → V) {q : Nat}
    (einj : ∀ a < q, ∀ b < q, e a = e b → a = b) {φ : Nat → Nat} (hφ : Good.Bij' φ 8 q)
    (he : ∀ i < 8, hOf C e (φ i) (φ ((i + 1) % 8)) = true) : False := by
  have hadj : ∀ i < 8, G.Adj (e (φ i)) (e (φ ((i + 1) % 8))) := fun i hi => hsc.1 (by simpa [hOf] using he i hi)
  have hinj : ∀ i < 8, ∀ j < 8, e (φ i) = e (φ j) → i = j := fun i hi j hj h =>
    hφ.2 i hi j hj (einj _ (hφ.1 i hi) _ (hφ.1 j hj) h)
  apply hfree
  have hnd : [e (φ 0), e (φ 1), e (φ 2), e (φ 3), e (φ 4), e (φ 5), e (φ 6), e (φ 7)].Nodup := by
    rw [show [e (φ 0), e (φ 1), e (φ 2), e (φ 3), e (φ 4), e (φ 5), e (φ 6), e (φ 7)] =
      (List.range 8).map (fun i => e (φ i)) from rfl]
    refine List.Nodup.map_on (fun i hi j hj h => hinj i (List.mem_range.1 hi) j (List.mem_range.1 hj) h) List.nodup_range
  exact c8_list G _ _ _ _ _ _ _ _ hnd (hadj 0 (by omega)) (hadj 1 (by omega)) (hadj 2 (by omega)) (hadj 3 (by omega))
    (hadj 4 (by omega)) (hadj 5 (by omega)) (hadj 6 (by omega)) (hadj 7 (by omega))

theorem core_deg (hsc : SC G C) (hfree : ¬ cycleGraph 8 ⊑ G) (e : Nat → V) {q : Nat}
    (einj : ∀ a < q, ∀ b < q, e a = e b → a = b) {k : Nat} {cq : List (Nat × Nat)} {pw : List (List Nat)} {Lf : List Nat}
    {A : Nat} (hc : qhCert k cq pw Lf A = true) (hlt : ∀ p ∈ cq, p.1 < k ∧ p.2 < k) {φ : Nat → Nat}
    (hφ : Good.Bij' φ k q) (he : ∀ p ∈ cq, hOf C e (φ p.1) (φ p.2) = true) :
    ∀ x, (∀ a < q, x ≠ e a) → (C.neighborFinset x).card ≤ A := by
  intro x hx
  have H : HQ G C (fun i => e (φ i)) k cq := by
    refine ⟨hsc, hfree, fun a ha b hb h => hφ.2 a ha b hb (einj _ (hφ.1 a ha) _ (hφ.1 b hb) h), ?_, hlt⟩
    intro a _ b _ hab
    simp only [adjQ, List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hab
    obtain ⟨p, hp, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := hab
    · have := he p hp; rw [h1, h2] at this; simpa [hOf] using this
    · have := he p hp; rw [h1, h2] at this; exact (by simpa [hOf] using this : C.Adj _ _).symm
  exact H.deg hc (fun i hi => hx _ (hφ.1 i hi))

theorem good_close (hsc : SC G C) (hfree : ¬ cycleGraph 8 ⊑ G) (e : Nat → V) {q : Nat}
    (einj : ∀ a < q, ∀ b < q, e a = e b → a = b) {cores : List Core} {L : List (List Nat)} {A : Nat}
    (hcert : ∀ c < cores.length, ∃ pw Lf, qhCert (cores.getD c (0, [])).1 (cores.getD c (0, [])).2 pw Lf A = true)
    (hlt : ∀ c < cores.length, ∀ p ∈ (cores.getD c (0, [])).2,
      p.1 < (cores.getD c (0, [])).1 ∧ p.2 < (cores.getD c (0, [])).1)
    (hg : Good q cores L false (hOf C e)) :
    (∀ x, (∀ a < q, x ≠ e a) → (C.neighborFinset x).card ≤ A) ∨
      ∃ j < L.length, ∃ σ : Nat → Nat, Bij σ q ∧ ∀ a < q, ∀ b < q, adjR (L.getD j []) a b = hOf C e (σ a) (σ b) := by
  rcases hg with ⟨c, hc, φ, hφ, he⟩ | ⟨φ, hφ, he⟩ | ⟨hd, _⟩ | h
  · obtain ⟨pw, Lf, hqc⟩ := hcert c hc
    exact Or.inl (core_deg hsc hfree e einj hqc (hlt c hc) hφ he)
  · exact (no_c8 hsc hfree e einj hφ he).elim
  · exact absurd hd (by decide)
  · exact Or.inr h

end K4D9Q
end
