import MatchingCycleGlue

namespace StrongCliqueWeighted
variable {V : Type*} [DecidableEq V]

def AnchoredBlock (A : V → V → Prop) (L : Finset V) (p : List V) : Prop :=
  p ≠ [] ∧ p.IsChain A ∧
    (∀ a ∈ p.head?, a ∈ L) ∧ (∀ a ∈ p.getLast?, a ∈ L)

theorem anchored_singleton (A : V → V → Prop) (L : Finset V)
    {v : V} (hv : v ∈ L) : AnchoredBlock A L [v] := by
  simp [AnchoredBlock,hv]

theorem anchored_append (A : V → V → Prop) (L : Finset V)
    (cl : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → A a b)
    {p q : List V} (hp : AnchoredBlock A L p) (hq : AnchoredBlock A L q)
    (hn : (p++q).Nodup) : AnchoredBlock A L (p++q) := by
  have hs : p++q ≠ [] := by simp [hp.1]
  refine ⟨hs,List.IsChain.append hp.2.1 hq.2.1 ?_,?_,?_⟩
  · intro a ha b hb
    have hpa : a ∈ p := by
      have he := List.getLast?_eq_some_getLast hp.1
      rw [he] at ha
      have he' : p.getLast hp.1 = a := by simpa using ha
      exact he' ▸ List.getLast_mem hp.1
    have hqb : b ∈ q := by
      cases q with
      | nil => simp at hb
      | cons c t =>
        have he : c = b := by simpa using hb
        subst b
        simp
    exact cl a (hp.2.2.2 a ha) b (hq.2.2.1 b hb) ((List.nodup_append.mp hn).2.2 a hpa b hqb)
  · intro a ha
    exact hp.2.2.1 a (by simpa [List.head?_append,hp.1] using ha)
  · intro a ha
    exact hq.2.2.2 a (by simpa [List.getLast?_append,hq.1] using ha)

/-- A list of internally disjoint paths can be connected through a clique
whenever the endpoint pair of each path lies in that clique. -/
theorem anchored_flatten (A : V → V → Prop) (L : Finset V)
    (cl : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → A a b) :
    ∀ (P : List (List V)), P ≠ [] →
      (∀ p ∈ P, AnchoredBlock A L p) →
      P.flatten.Nodup → AnchoredBlock A L P.flatten := by
  intro P
  induction P with
  | nil => simp
  | cons p P ih =>
    intro _ hP hN
    have hp := hP p (by simp)
    by_cases hZ : P = []
    · subst P
      simpa using hp
    · have hN' : P.flatten.Nodup := by
        exact (List.nodup_append.mp (by simpa using hN : (p++P.flatten).Nodup)).2.1
      have hP' := ih hZ (fun q hq ↦ hP q (List.mem_cons_of_mem _ hq)) hN'
      exact anchored_append A L cl hp hP' (by simpa using hN)

/-- Expand already certified disjoint blocks, attach them in a clique, and close
the two reserved clique vertices into an actual simple cycle. -/
theorem actual_cycle_from_clique_blocks (G : SimpleGraph V) (L : Finset V)
    (cl : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → G.Adj a b)
    (u v : V) (hu : u ∈ L) (hv : v ∈ L) (huv : u ≠ v)
    (P : List (List V)) (hP : ∀ p ∈ P, AnchoredBlock G.Adj L p)
    (hn : (u::(P.flatten++[v])).Nodup)
    (hlen : 1 ≤ P.flatten.length) :
    ∃ c : G.Walk u u, c.IsCycle ∧ c.length = P.flatten.length+2 := by
  let t := P.flatten++[v]
  have hne : P ≠ [] := by intro h; simp [h] at hlen
  have hPn : P.flatten.Nodup := by
    exact (List.nodup_append.mp (List.nodup_cons.mp hn).2).1
  have hp := anchored_flatten G.Adj L cl P hne hP hPn
  have hpv := anchored_append G.Adj L cl hp (anchored_singleton G.Adj L hv)
    (List.nodup_cons.mp hn).2
  have hall := anchored_append G.Adj L cl (anchored_singleton G.Adj L hu) hpv
    (by change (u::(P.flatten++[v])).Nodup; exact hn : ([u]++t).Nodup)
  have hc : (u::t).IsChain G.Adj := hall.2.1
  have hlast : (u::t).getLast? = some v := by
    rw [List.getLast?_eq_some_getLast (by simp : u::t ≠ [])]
    exact congrArg some (List.getLast_concat (l:=u::P.flatten) (a:=v))
  have hr : (v::([]++[u])).IsChain G.Adj := by
    simpa using cl v hv u hu (Ne.symm huv)
  have htlen : t.length = P.flatten.length+1 := by
    change (P.flatten++[v]).length = _
    simp only [List.length_append,List.length_cons,List.length_nil,Nat.zero_add]
  have h3 : 3 ≤ t.length + ([] : List V).length + 1 := by
    simp only [List.length_nil,Nat.add_zero]
    omega
  obtain ⟨c,hh,hcL⟩ := PairPaths.cycle_of_return G u v t [] hc hn hlast
    hr (by simp) (by simp) h3
  refine ⟨c,hh,?_⟩
  simp only [List.length_nil,Nat.add_zero] at hcL
  omega

#print axioms actual_cycle_from_clique_blocks
end StrongCliqueWeighted
