import MathProofs.C10StrongClique.Density

/-! Successive deletions give sharper bounds at orders 11–13. When the
minimum degree is high, use the degree-sum restriction on every missing
edge of a maximal extension. -/

namespace C10Profile.Middle
open Finset SimpleGraph

variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

private theorem low (free : Free G) (n : 10 ≤ Fintype.card V) :
    ∃ x, G.degree x ≤ Fintype.card V - 6 := by
  obtain ⟨x,y,_,h⟩ := Density.low_pair free n
  by_cases a : G.degree x ≤ Fintype.card V - 6
  · exact ⟨x,a⟩
  · exact ⟨y,by omega⟩

private theorem dense_ten (free : Free G) (n : Fintype.card V = 10)
    (high : ∀ v, 3 ≤ G.degree v) : G.edgeFinset.card ≤ 33 := by
  classical
  obtain ⟨K,_,sub,safe,b⟩ := Density.closure free
  obtain ⟨x,dx⟩ := low safe (by omega)
  have lo : 3 ≤ K.degree x := (high _).trans (G.degree_le_of_le sub)
  let S := K.neighborFinset x
  have c : S.card = K.degree x := K.card_neighborFinset_eq_degree x
  have m : x ∉ S := by simp [S]
  have out (v) (hv : v ∈ (insert x S)ᶜ) : K.degree v ≤ 9 - K.degree x := by
    have l := mem_compl.mp hv
    have g := b x v (fun e => l (by rw [e]; simp))
      (fun e => l (mem_insert_of_mem ((K.mem_neighborFinset _ _).mpr e)))
    omega
  have u := sum_le_sum out
  rw [sum_const,smul_eq_mul,card_compl,card_insert_of_notMem m,c,n] at u
  have cap (v : V) : K.degree v ≤ 9 := by have := K.degree_lt_card_verts v; omega
  have t := sum_le_sum (s := S) (fun v _ => cap v)
  rw [sum_const,smul_eq_mul,c] at t
  have eq := sum_add_sum_compl (insert x S) (fun v => K.degree v)
  rw [sum_insert m,sum_degrees_eq_twice_card_edges] at eq
  have le := card_le_card (edgeFinset_mono sub)
  rcases (show K.degree x = 3 ∨ K.degree x = 4 by omega) with e|e <;> rw [e] at u <;> omega

private theorem cut (free : Free G) (x : V) :
    ∃ (W : Type) (_ : Fintype W) (J : SimpleGraph W) (_ : DecidableRel J.Adj),
      Free J ∧ Fintype.card W = Fintype.card V - 1 ∧
      G.edgeFinset.card ≤ J.edgeFinset.card + G.degree x ∧
      ((∀ v, 4 ≤ G.degree v) → ∀ w, 3 ≤ J.degree w) := by
  classical
  let U := ({x}ᶜ : Set V)
  let K := G.induce U
  have eq : K.edgeFinset.card = G.edgeFinset.card - G.degree x :=
    (card_edgeFinset_induce_compl_singleton G x).trans (card_edgeFinset_deleteIncidenceSet G x)
  refine ⟨U,inferInstance,K,inferInstance,free.pull K (Function.Embedding.subtype _)
    (fun _ _ h => h),?_,by omega,?_⟩
  · unfold U
    rw [Fintype.card_compl_set,@Fintype.card_unique (↥({x} : Set V))]
  intro large w
  have inc : (G.neighborFinset w.val).erase x ⊆
      (K.neighborFinset w).map (Function.Embedding.subtype _) := by
    intro y hy
    obtain ⟨ne,h⟩ := mem_erase.mp hy
    exact mem_map.mpr ⟨⟨y,ne⟩,(K.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp h),rfl⟩
  have le := card_le_card inc
  have hi := large w.val
  rw [card_map,card_neighborFinset_eq_degree] at le
  rw [← card_neighborFinset_eq_degree] at hi
  by_cases h : x ∈ G.neighborFinset w.val
  · rw [card_erase_of_mem h] at le; omega
  · rw [erase_eq_of_notMem h] at le; omega

theorem forty (free : Free G) (n : Fintype.card V = 11) : G.edgeFinset.card ≤ 40 := by
  by_cases high : ∀ v, 4 ≤ G.degree v
  · obtain ⟨x,h⟩ := low free (by omega)
    obtain ⟨W,_,J,_,safe,m,e,l⟩ := cut free x
    have := dense_ten safe (by omega) (l high)
    omega
  push Not at high
  obtain ⟨x,h⟩ := high
  obtain ⟨W,_,J,_,safe,m,e,_⟩ := cut free x
  have := Density.ten safe (by omega)
  omega

theorem forty_six (free : Free G) (n : Fintype.card V = 12) : G.edgeFinset.card ≤ 46 := by
  obtain ⟨x,h⟩ := low free (by omega)
  obtain ⟨W,_,J,_,safe,m,e,_⟩ := cut free x
  have := forty safe (by omega)
  omega

theorem fifty_three (free : Free G) (n : Fintype.card V = 13) : G.edgeFinset.card ≤ 53 := by
  obtain ⟨x,h⟩ := low free (by omega)
  obtain ⟨W,_,J,_,safe,m,e,_⟩ := cut free x
  have := forty_six safe (by omega)
  omega

end C10Profile.Middle
