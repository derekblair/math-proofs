def cqK4E : List (Nat × Nat) := %s
def cqK4 : List (Nat × Nat) := %s
def cqK5 : List (Nat × Nat) := [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4)]

/-- σ realises `cq` (on q vertices) as an induced subgraph of the 5-vertex mask `qm` -/
def emb (qm q : Nat) (cq : List (Nat × Nat)) (σ : List Nat) : Bool :=
  (List.range q).all (fun a => decide (σ.getD a 0 < 5)) &&
  (List.range q).all (fun a => (List.range q).all fun b => a == b || σ.getD a 0 != σ.getD b 0) &&
  (List.range q).all (fun a => (List.range q).all fun b => adjQ cq a b == adjQ (cq5Of qm) (σ.getD a 0) (σ.getD b 0))

/-- shape requirement of a mask: nothing below 7 edges; 7, 8: K4−e or K4 via σ; 9: K4 via σ; 10: K4 and K5 (identity) -/
def okAll (qm : Nat) (σ : List Nat) : Bool :=
  decide (popc 10 qm < 7) ||
    (if popc 10 qm ≤ 8 then (emb qm 4 cqK4E σ || emb qm 4 cqK4 σ)
     else if popc 10 qm = 9 then emb qm 4 cqK4 σ
     else (emb qm 4 cqK4 [0, 1, 2, 3] && emb qm 5 cqK5 [0, 1, 2, 3, 4]))

theorem emb_spec {qm q : Nat} {cq : List (Nat × Nat)} {σ : List Nat} (h : emb qm q cq σ = true) :
    (∀ a < q, σ.getD a 0 < 5) ∧ (∀ a < q, ∀ b < q, σ.getD a 0 = σ.getD b 0 → a = b) ∧
    (∀ a < q, ∀ b < q, adjQ cq a b = adjQ (cq5Of qm) (σ.getD a 0) (σ.getD b 0)) := by
  simp only [emb, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq,
    bne_iff_ne, ne_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨h1, fun a ha b hb hab => ?_, h3⟩
  rcases h2 a ha b hb with h | h
  · exact h
  · exact absurd hab h

/-- an embedding gives the labelled exterior of a `K4D9U5.Hyp` -/
theorem restrict {V : Type*} {Cs : SimpleGraph V} (U : Finset V) (e : Nat → V)
    (einj : ∀ a < 5, ∀ b < 5, e a = e b → a = b) (eU : ∀ a < 5, e a ∉ U) (qm : Nat)
    (hcq : ∀ a < 5, ∀ b < 5, (Cs.Adj (e a) (e b) ↔ adjQ (cq5Of qm) a b = true))
    (q : Nat) (cq : List (Nat × Nat)) (σ : List Nat) (h : emb qm q cq σ = true) :
    (∀ a < q, ∀ b < q, e (σ.getD a 0) = e (σ.getD b 0) → a = b) ∧ (∀ a < q, e (σ.getD a 0) ∉ U) ∧
    (∀ a < q, ∀ b < q, (Cs.Adj (e (σ.getD a 0)) (e (σ.getD b 0)) ↔ K4D9C5.adjQ cq a b = true)) := by
  obtain ⟨h1, h2, h3⟩ := emb_spec h
  refine ⟨fun a ha b hb hab => h2 a ha b hb (einj _ (h1 a ha) _ (h1 b hb) hab), fun a ha => eU _ (h1 a ha),
    fun a ha b hb => ?_⟩
  rw [hcq _ (h1 a ha) _ (h1 b hb), ← h3 a ha b hb]
  exact Iff.rfl

end K4D9W52
end
