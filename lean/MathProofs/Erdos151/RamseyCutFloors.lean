import MathProofs.Erdos151.RamseyDualCuts

/-! At 119 and 120 edges there are many first deletions giving
26 vertices and 70 edges. Each has at least four second deletions
giving 20 vertices and 43 edges. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {S : Finset V}

theorem Thin.double_cut (h : Thin G S 8) (n : S.card = 34) (m : mass G S ≤ 240) :
    Descent G S [(10,26,70),(4,20,43)] := by
  have next (T : Finset V) (t : Thin G T 7) (a : T.card = 26) (b : mass G T = 140) :
      Descent G T [(4,20,43)] := by
    refine ⟨_,filter_subset _ _,(t.cuts26 a b).2,?_⟩
    intro v u
    obtain ⟨_,s,e⟩ := mem_filter.mp u
    have q := List.mem_singleton.mp s
    rw [q] at e
    exact ⟨q,e,trivial⟩
  have := h.no118 n
  obtain ⟨_,ev⟩ := mass_even G S
  by_cases eq : mass G S = 238
  · refine ⟨S,Subset.refl _,by omega,?_⟩
    intro v u
    obtain ⟨a,b,_⟩ := h.second119 n eq v u
    exact ⟨a,b,next _ (h.away u) a b⟩
  refine ⟨_,filter_subset _ _,(h.cuts120 n (by omega)).2,?_⟩
  intro v u
  obtain ⟨i,s,e⟩ := mem_filter.mp u
  have q := List.mem_singleton.mp s
  rw [q] at e
  exact ⟨q,e,next _ (h.away i) q e⟩

theorem ResidualGraph.at109 {X : Fin 33 → Finset (Fin 33)} {lo hi}
    (r : ResidualGraph lo hi X) : ResidualGraph 109 hi X := by
  have h : Thin r.graph univ 8 := by
    constructor
    · intro x y z _ _ _ xy xz yz
      exact disjoint_left.mp (r.edge x y xy).2 xz yz
    · intro I _ ind
      exact r.cap I (fun _ m => disjoint_left.mpr fun _ n e => ind m n e)
  have t := h.edges33 (by simp)
  rw [r.mass_eq] at t
  exact ⟨r.loopless,r.edge,t,r.upper,r.cap⟩

theorem no_108 : NoSparse 33 108 108 := by
  intro X r
  have := r.at109.lower
  have := r.upper
  omega

theorem Thin.cut121 {W : Type} [Fintype W] {A : SimpleGraph W} {T : Finset W}
    (h : Thin A T 8) (n : T.card = 34) (f : SixFloor 20 44) : 242 ≤ mass A T := by
  obtain ⟨_,even⟩ := mass_even A T
  by_contra! small
  obtain ⟨B,s,c,t⟩ := h.double_cut n (by omega)
  obtain ⟨v,i⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 10) c)
  obtain ⟨_,_,C,u,d,p⟩ := t v i
  obtain ⟨w,j⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 4) d)
  obtain ⟨q,e,_⟩ := p w j
  have := f ((h.away (s i)).away (u j)) q
  omega

theorem ResidualGraph.cut121 {X : Fin 34 → Finset (Fin 34)} {lo hi : ℕ}
    (r : ResidualGraph lo hi X) (f : SixFloor 20 44) : ResidualGraph 121 hi X := by
  have t := r.thin34.cut121 (by simp) f
  rw [r.mass_eq] at t
  exact ⟨r.loopless,r.edge,t,r.upper,r.cap⟩

end Erdos151
