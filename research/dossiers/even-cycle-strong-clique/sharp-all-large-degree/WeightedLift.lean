import WeightedCycleDensity

namespace StrongCliqueWeighted

variable {V U : Type*}

def cores : List (V ⊕ U) → List V
  | [] => []
  | Sum.inl x :: l => x :: cores l
  | Sum.inr _ :: l => cores l

def exteriors : List (V ⊕ U) → List U
  | [] => []
  | Sum.inl _ :: l => exteriors l
  | Sum.inr x :: l => x :: exteriors l

theorem inl_mem_iff (x : V) : ∀ l : List (V ⊕ U), Sum.inl x ∈ l ↔ x ∈ cores l
  | [] => by simp [cores]
  | Sum.inl y :: t => by simp [cores, inl_mem_iff x t]
  | Sum.inr y :: t => by simp [cores, inl_mem_iff x t]

theorem inr_mem_iff (x : U) : ∀ l : List (V ⊕ U), Sum.inr x ∈ l ↔ x ∈ exteriors l
  | [] => by simp [exteriors]
  | Sum.inl y :: t => by simp [exteriors, inr_mem_iff x t]
  | Sum.inr y :: t => by simp [exteriors, inr_mem_iff x t]

theorem nodup_of_projections : ∀ l : List (V ⊕ U),
    (cores l).Nodup → (exteriors l).Nodup → l.Nodup
  | [], _, _ => by simp
  | Sum.inl a :: t, hc, he => by
    have hc' : (a :: cores t).Nodup := hc
    rcases List.nodup_cons.mp hc' with ⟨ham, hcn⟩
    exact List.nodup_cons.mpr ⟨fun hm ↦ ham ((inl_mem_iff a t).mp hm),
      nodup_of_projections t hcn he⟩
  | Sum.inr a :: t, hc, he => by
    have he' : (a :: exteriors t).Nodup := he
    rcases List.nodup_cons.mp he' with ⟨ham, hen⟩
    exact List.nodup_cons.mpr ⟨fun hm ↦ ham ((inr_mem_iff a t).mp hm),
      nodup_of_projections t hc hen⟩

theorem nodup_chain_ne : ∀ l : List V, l.Nodup → l.IsChain (· ≠ ·)
  | [], _ => by simp
  | [_], _ => by simp
  | a :: b :: t, h => by
    obtain ⟨ham, hn⟩ := List.nodup_cons.mp h
    exact List.isChain_cons_cons.mpr ⟨fun e ↦ ham (by simp [e]),
      nodup_chain_ne (b :: t) hn⟩

/-- A local budget supplies a new exterior vertex for each doubled edge. -/
def SpareExterior (G : SimpleGraph (V ⊕ U)) (w : V → V → ℕ) (k : ℕ) : Prop :=
  ∀ a b, a ≠ b → w a b = 2 → ∀ seen : List U, seen.length < k →
    ∃ u, u ∉ seen ∧ G.Adj (Sum.inl a) (Sum.inr u) ∧ G.Adj (Sum.inr u) (Sum.inl b)

theorem lift_weighted_walk (G : SimpleGraph (V ⊕ U)) (w : V → V → ℕ) (k : ℕ)
    (hw : ∀ a b, w a b = 1 ∨ w a b = 2)
    (hone : ∀ a b, a ≠ b → w a b = 1 → G.Adj (Sum.inl a) (Sum.inl b))
    (htwo : SpareExterior G w k) :
    ∀ (a : V) (t : List V), (a :: t).IsChain (· ≠ ·) → doubled w (a :: t) ≤ k →
      ∃ p : G.Walk (Sum.inl a) (Sum.inl ((a :: t).getLast (by simp))),
        p.length = pathWeight w (a :: t) ∧
        cores p.support = a :: t ∧ (exteriors p.support).Nodup ∧
        (exteriors p.support).length = doubled w (a :: t)
  | a, [], _, _ => by
    refine ⟨.nil, ?_⟩
    simp [cores, exteriors, doubled]
  | a, b :: t, hchain, hcap => by
    obtain ⟨hne, hchain'⟩ := List.isChain_cons_cons.mp hchain
    rcases hw a b with h1 | h2
    · have hcap' : doubled w (b :: t) ≤ k := by
        simpa [doubled, h1] using hcap
      obtain ⟨p, hlen, hc, hn, ho⟩ :=
        lift_weighted_walk G w k hw hone htwo b t hchain' hcap'
      rw [List.getLast_cons_cons]
      refine ⟨.cons (hone a b hne h1) p, ?_, ?_, ?_, ?_⟩
      · simp [hlen, pathWeight_cons₂, h1, Nat.add_comm]
      · simp [cores, hc]
      · simpa [exteriors] using hn
      · simp [exteriors, ho, doubled, h1]
    · have hcap' : doubled w (b :: t) < k := by
        simp only [doubled, h2, if_true] at hcap
        omega
      obtain ⟨p, hlen, hc, hn, ho⟩ :=
        lift_weighted_walk G w k hw hone htwo b t hchain' (Nat.le_of_lt hcap')
      obtain ⟨u, hu, ha, hb⟩ := htwo a b hne h2 (exteriors p.support) (by omega)
      rw [List.getLast_cons_cons]
      refine ⟨.cons ha (.cons hb p), ?_, ?_, ?_, ?_⟩
      · simp only [SimpleGraph.Walk.length_cons, hlen, pathWeight_cons₂, h2]
        omega
      · simp [cores, hc]
      · simpa [exteriors, List.nodup_cons] using And.intro hu hn
      · simp only [SimpleGraph.Walk.support_cons, exteriors, List.length_cons, ho,
          doubled, h2, if_true]
        omega

theorem cycle_lift [Fintype V] (G : SimpleGraph (V ⊕ U)) (w : V → V → ℕ) (k : ℕ)
    (hk : 3 ≤ k) (hw : ∀ a b, w a b = 1 ∨ w a b = 2)
    (hone : ∀ a b, a ≠ b → w a b = 1 → G.Adj (Sum.inl a) (Sum.inl b))
    (htwo : SpareExterior G w k) (hcycle : HasCycleWeight w (2*k)) :
    ∃ x : V ⊕ U, ∃ p : G.Walk x x, p.IsCycle ∧ p.length = 2*k := by
  obtain ⟨l, hn, hl, hW⟩ := hcycle
  have he : l ≠ [] := by
    intro he
    simp [he] at hl
  obtain ⟨a, t, rfl⟩ := List.exists_cons_of_ne_nil he
  have ht : t ≠ [] := by
    intro he
    simp [he] at hl
  have hW' : pathWeight w ((a :: t) ++ [a]) = 2*k := hW
  have hcap : doubled w ((a :: t) ++ [a]) ≤ k := by
    have h := twice_doubled_le_weight w ((a :: t) ++ [a])
    omega
  have hclose : (a :: (t ++ [a])).IsChain (· ≠ ·) := by
    change ((a :: t) ++ [a]).IsChain (· ≠ ·)
    apply List.IsChain.append (nodup_chain_ne _ hn) (by simp)
    have hm : (a :: t).getLast (by simp) ∈ t := by
      rw [List.getLast_cons ht]
      exact List.getLast_mem ht
    simp only [List.getLast?_eq_some_getLast (by simp : a :: t ≠ []),
      List.head?_cons, Option.mem_def, Option.some.injEq]
    intro x hx y hy
    subst x
    subst y
    intro hh
    exact (List.nodup_cons.mp hn).1 (hh ▸ hm)
  have hLift := lift_weighted_walk G w k hw hone htwo a (t ++ [a]) hclose hcap
  have he' : (a :: (t ++ [a])).getLast (by simp) = a :=
    List.getLast_concat (l := a :: t) (a := a)
  rw [he'] at hLift
  obtain ⟨p, hpL, hpC, hpN, _⟩ := hLift
  have hpLen : p.length = 2*k := hpL.trans hW'
  refine ⟨Sum.inl a, p, ?_, hpLen⟩
  apply SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length.mpr
  refine ⟨?_, by omega⟩
  have hpC' : cores p.support.tail = t ++ [a] := by
    have h := congrArg cores p.cons_tail_support
    rw [hpC] at h
    exact List.cons.inj h |>.2
  have hpE' : (exteriors p.support.tail).Nodup := by
    have h := congrArg exteriors p.cons_tail_support
    exact h.symm ▸ hpN
  have hpD : p.support.tail.Nodup :=
    nodup_of_projections _
      (hpC'.symm ▸ nodup_snoc (List.nodup_cons.mp hn).2 (List.nodup_cons.mp hn).1) hpE'
  rw [SimpleGraph.Walk.isPath_def]
  cases p with
  | nil => simp at hpLen; omega
  | cons h tail =>
    rw [SimpleGraph.Walk.tail_cons]
    simpa using hpD

theorem spareExterior_of_finset (G : SimpleGraph (V ⊕ U)) (w : V → V → ℕ) (k : ℕ)
    (hZ : ∀ a b, a ≠ b → w a b = 2 →
      ∃ s : Finset U, k ≤ s.card ∧
        ∀ u ∈ s, G.Adj (Sum.inl a) (Sum.inr u) ∧ G.Adj (Sum.inr u) (Sum.inl b)) :
    SpareExterior G w k := by
  classical
  intro a b hne hW seen hs
  obtain ⟨s, hc, ha⟩ := hZ a b hne hW
  have hl : seen.toFinset.card < s.card :=
    seen.toFinset_card_le.trans_lt (hs.trans_le hc)
  obtain ⟨u, hu, hu'⟩ := Finset.exists_mem_notMem_of_card_lt_card hl
  exact ⟨u, fun h ↦ hu' (List.mem_toFinset.mpr h), ha u hu⟩

theorem complete_core_of_no_cycle [Fintype V] (G : SimpleGraph (V ⊕ U))
    (w : V → V → ℕ) (k : ℕ) (hk : 3 ≤ k) (hc : Fintype.card V = 2*k-1)
    (hsym : ∀ x y, w x y = w y x) (hw : ∀ a b, w a b = 1 ∨ w a b = 2)
    (hone : ∀ a b, a ≠ b → w a b = 1 → G.Adj (Sum.inl a) (Sum.inl b))
    (htwo : SpareExterior G w k)
    (hno : ¬ ∃ x : V ⊕ U, ∃ p : G.Walk x x, p.IsCycle ∧ p.length = 2*k) :
    ∀ a b, a ≠ b → G.Adj (Sum.inl a) (Sum.inl b) := by
  intro a b hab
  rcases hw a b with h | h
  · exact hone a b hab h
  · exact (hno (cycle_lift G w k hk hw hone htwo
      (exists_weighted_cycle w hsym hw k hk hc a b hab h))).elim

#print axioms lift_weighted_walk
#print axioms cycle_lift
#print axioms complete_core_of_no_cycle

end StrongCliqueWeighted
