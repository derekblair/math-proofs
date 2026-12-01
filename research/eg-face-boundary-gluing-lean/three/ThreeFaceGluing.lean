
import FaceGluing

namespace TriangleLift
variable {V : Type*}

theorem join_path (G : SimpleGraph V) {a b c : V} {P Q : List V}
    (hP : IsPathWord G a b P) (hQ : IsPathWord G b c Q)
    (hac : a ≠ c) (haQ : a ∉ Q) (hcP : c ∉ P) (hPQ : P.Disjoint Q) :
    IsPathWord G a c (P ++ [b] ++ Q) := by
  have e : pathWord a c (P ++ [b] ++ Q) = pathWord a b P ++ (Q ++ [c]) := by
    simp [pathWord,List.append_assoc]
  unfold IsPathWord
  rw [e]
  constructor
  · refine List.nodup_append.mpr ⟨hP.1,(List.nodup_cons.mp hQ.1).2,?_⟩
    intro u hu v hv he
    subst v
    change u ∈ a :: (P ++ [b]) at hu
    rcases List.mem_cons.mp hu with rfl | hu
    · exact (List.mem_append.mp hv).elim haQ (fun h => hac (by simpa using h))
    · rcases List.mem_append.mp hu with hu | hu
      · exact (List.mem_append.mp hv).elim (List.disjoint_left.mp hPQ hu) (fun h => by
          have ee : u = c := by simpa using h
          exact hcP (ee ▸ hu))
      · have ee : u = b := by simpa using hu
        exact (List.nodup_cons.mp hQ.1).1 (ee ▸ hv)
  · have h := List.isChain_cons.mp hQ.2
    refine List.isChain_append.mpr ⟨hP.2,h.2,?_⟩
    intro u hu v hv
    have hb : (pathWord a b P).getLast? = some b := by
      change ((a :: P) ++ [b]).getLast? = some b
      exact List.getLast?_concat
    rw [hb] at hu
    have eq : b = u := by simpa using hu
    subst u
    exact h.1 v hv

/-- Outer cycle of a three-face patch whose three boundary pieces are paths a→b,
b→c, and a→c with no shared interior or extra endpoint intersections. -/
theorem triple_outer_cycle (G : SimpleGraph V) {a b c : V} {P Q R : List V}
    (hP : IsPathWord G a b P) (hQ : IsPathWord G b c Q) (hR : IsPathWord G a c R)
    (hac : a ≠ c) (haQ : a ∉ Q) (hcP : c ∉ P) (hbR : b ∉ R)
    (hPQ : P.Disjoint Q) (hPR : P.Disjoint R) (hQR : Q.Disjoint R) :
    CycleWord G.Adj (outerWord a c (P ++ [b] ++ Q) R) := by
  apply outer_cycle G (join_path G hP hQ hac haQ hcP hPQ) hR
  · apply List.disjoint_left.mpr
    intro u hu hv
    simp only [List.mem_append,List.mem_singleton] at hu
    rcases hu with (hu|rfl)|hu
    · exact List.disjoint_left.mp hPR hu hv
    · exact hbR hv
    · exact List.disjoint_left.mp hQR hu hv
  · simp

/-- Actual H0/H0/N1 interface after removing the shared three spokes.
The two hexagonal outer paths have three interior vertices each; the
nonagonal outer path has six. The sole mark is on the latter interior. -/
theorem h0_h0_n1_outer (G : SimpleGraph V) (M : V → Bool)
    {a b c : V} {P Q R : List V}
    (hP : IsPathWord G a b P) (hQ : IsPathWord G b c Q) (hR : IsPathWord G a c R)
    (hac : a ≠ c) (haQ : a ∉ Q) (hcP : c ∉ P) (hbR : b ∉ R)
    (hPQ : P.Disjoint Q) (hPR : P.Disjoint R) (hQR : Q.Disjoint R)
    (hLP : P.length = 3) (hLQ : Q.length = 3) (hLR : R.length = 6)
    (hMP : P.countP M = 0) (hMQ : Q.countP M = 0) (hMR : R.countP M = 1)
    (hma : M a = false) (hmb : M b = false) (hmc : M c = false) :
    let B := outerWord a c (P ++ [b] ++ Q) R
    CycleWord G.Adj B ∧ B.length = 15 ∧ B.countP M = 1 := by
  dsimp only
  refine ⟨triple_outer_cycle G hP hQ hR hac haQ hcP hbR hPQ hPR hQR,?_,?_⟩
  · simp [outerLength,hLP,hLQ,hLR]
  · simp [outerMarks,hMP,hMQ,hMR,hma,hmb,hmc]

#print axioms triple_outer_cycle
#print axioms h0_h0_n1_outer
end TriangleLift

namespace TriangleLift
variable {V : Type*}

theorem word_lift (G : SimpleGraph V) (M : V → Bool) (port : V → V → Fin 3)
    (hmarked : ∀ v, M v = true → ∀ {x y}, G.Adj v x → G.Adj v y →
      port v x = port v y → x = y)
    (hunmarked : ∀ v, M v = false → ∀ {w}, G.Adj v w → port v w = 0)
    {L : List V} (hL : CycleWord G.Adj L) (k : ℕ) (hk : k ≤ L.countP M) :
    ∃ W : List (V × Fin 3), CycleWord (truncatedGraph G M port).Adj W ∧
      W.length = L.length + L.countP M + k := by
  obtain ⟨hLen, hN, hC, hCl⟩ := hL
  let n := L.length - 3
  have he : n+3 = L.length := by dsimp [n]; omega
  let e : Fin (n+3) ↪ V := ⟨fun i => L.get (Fin.cast he i), fun _ _ h =>
    (Fin.cast_injective _ (List.nodup_iff_injective_get.mp hN h))⟩
  have hE : ∀ i, G.Adj (e i) (e (finRotate (n+3) i)) := by
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [finRotate_last]
      have h₁ : e (Fin.last (n+2)) ∈ L.getLast? := by
        rw [List.getLast?_eq_getElem?,List.getElem?_eq_getElem (by omega)]
        simp only [e,Function.Embedding.coeFn_mk,List.get_eq_getElem,Fin.val_cast,Fin.val_last,
          Option.mem_some_iff]
        congr 1
        omega
      have h₂ : e 0 ∈ L.head? := by
        rw [List.head?_eq_getElem?,List.getElem?_eq_getElem (by omega)]
        rfl
      exact hCl _ h₁ _ h₂
    · have h := finRotate_of_lt j.isLt
      change (finRotate (n+3)) j.castSucc = _ at h
      rw [h]
      change G.Adj L[j.val] L[j.val+1]
      exact hC.getElem j.val (by have hj := j.isLt; omega)
  have hmap : (List.finRange (n+3)).map e = L := by
    rw [← List.ofFn_eq_map]
    apply List.ext_getElem
    · simpa using he
    · intro i hi hi'
      rw [List.getElem_ofFn]
      rfl
  have hcount : (List.finRange (n+3)).countP (fun i => M (e i)) = L.countP M := by
    rw [← hmap,List.countP_map]
    rfl
  obtain ⟨W,hW,hWLen⟩ := graph_lift_interval G M port n e hE hmarked hunmarked k (by rwa [hcount])
  rw [hcount,he] at hWLen
  exact ⟨W,hW,hWLen⟩

theorem h0_h0_n1_lift16 (G : SimpleGraph V) (M : V → Bool) (port : V → V → Fin 3)
    (hmarked : ∀ v, M v = true → ∀ {x y}, G.Adj v x → G.Adj v y →
      port v x = port v y → x = y)
    (hunmarked : ∀ v, M v = false → ∀ {w}, G.Adj v w → port v w = 0)
    {a b c : V} {P Q R : List V}
    (hP : IsPathWord G a b P) (hQ : IsPathWord G b c Q) (hR : IsPathWord G a c R)
    (hac : a ≠ c) (haQ : a ∉ Q) (hcP : c ∉ P) (hbR : b ∉ R)
    (hPQ : P.Disjoint Q) (hPR : P.Disjoint R) (hQR : Q.Disjoint R)
    (hLP : P.length = 3) (hLQ : Q.length = 3) (hLR : R.length = 6)
    (hMP : P.countP M = 0) (hMQ : Q.countP M = 0) (hMR : R.countP M = 1)
    (hma : M a = false) (hmb : M b = false) (hmc : M c = false) :
    ∃ W : List (V × Fin 3), CycleWord (truncatedGraph G M port).Adj W ∧ W.length = 16 := by
  obtain ⟨hB,hl,hm⟩ := h0_h0_n1_outer G M hP hQ hR hac haQ hcP hbR hPQ hPR hQR
    hLP hLQ hLR hMP hMQ hMR hma hmb hmc
  obtain ⟨W,hW,hWl⟩ := word_lift G M port hmarked hunmarked hB 0 (by omega)
  exact ⟨W,hW,by rw [hl,hm] at hWl; exact hWl⟩

#print axioms word_lift
#print axioms h0_h0_n1_lift16
end TriangleLift

