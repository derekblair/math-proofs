
import CubicFaceSystem

namespace TriangleLift

variable {V : Type*}

theorem extract_oriented_edge_complement (G : SimpleGraph V) {L : List V} {o a b : V}
    (hL : CycleWord G.Adj L) (hS : OrientedSector L o a b) :
    ∃ P, IsPathWord G a o P ∧ (pathWord a o P).Perm L ∧ 0 < P.length := by
  obtain ⟨U,W,e,hF,hLast⟩ := hS
  obtain ⟨P,hP⟩ := List.head?_eq_some_iff.mp hF
  have hr := rotate_cycle_halves G U (o :: W) (e ▸ hL)
  change CycleWord G.Adj (o :: (W ++ U)) at hr
  rw [hP] at hr
  obtain ⟨hlen, hn, hc, hclose⟩ := hr
  have hseq : (o :: a :: P).Perm L := by
    rw [e,← hP]
    exact List.perm_append_comm (l₁:=o :: W) (l₂:=U)
  have hp : pathWord a o P = (a :: P) ++ [o] := rfl
  have hrot : ((a :: P) ++ [o]).Perm (o :: a :: P) :=
    List.perm_append_comm (l₁:=a :: P) (l₂:=[o])
  have hnd : (pathWord a o P).Nodup := by
    rw [hp]
    exact hrot.nodup_iff.mpr hn
  have hch : (pathWord a o P).IsChain G.Adj := by
    rw [hp,List.isChain_append]
    refine ⟨(List.isChain_cons.mp hc).2,by simp,?_⟩
    rw [← List.getLast?_cons_cons (a:=o) (b:=a) (l:=P)]
    exact hclose
  refine ⟨P,⟨hnd,hch⟩,?_,?_⟩
  · rw [hp]
    exact hrot.trans hseq
  · simp only [List.length_cons] at hlen
    omega

/-- Remove the edge o--a from the facial word, without supplying its complement. -/
theorem extract_edge_complement (G : SimpleGraph V) {L : List V} {o a : V}
    (hL : CycleWord G.Adj L) (h : faceUses L o a) :
    ∃ P, IsPathWord G a o P ∧ (pathWord a o P).Perm L ∧ 0 < P.length := by
  obtain ⟨b,hb|hb⟩ := h
  · exact extract_oriented_edge_complement G hL hb
  · obtain ⟨P,hP,hpl,hlen⟩ :=
      extract_oriented_edge_complement G (reverse_cycle_word G hL) hb
    exact ⟨P,hP,hpl.trans (List.reverse_perm L),hlen⟩

theorem edge_pair_outer (G : SimpleGraph V) (M : V → Bool) {L K : List V} {o a : V}
    (hl : CycleWord G.Adj L) (hk : CycleWord G.Adj K)
    (hlu : faceUses L o a) (hku : faceUses K o a)
    (hMeet : meetExactly L K o a) :
    ∃ B, CycleWord G.Adj B ∧
      B.length + 2 = L.length + K.length ∧
      B.countP M + (if M o then 1 else 0) + (if M a then 1 else 0) =
        L.countP M + K.countP M ∧
      (∀ v, v ∈ B ↔ v ∈ L ∨ v ∈ K) := by
  obtain ⟨P,hP,hPL,hPpos⟩ := extract_edge_complement G hl hlu
  obtain ⟨Q,hQ,hQK,hQpos⟩ := extract_edge_complement G hk hku
  have hPQ : P.Disjoint Q := by
    apply List.disjoint_left.mpr
    intro x hx hy
    have ml : x ∈ L := hPL.mem_iff.mp (List.mem_cons_of_mem _ (List.mem_append_left _ hx))
    have mk : x ∈ K := hQK.mem_iff.mp (List.mem_cons_of_mem _ (List.mem_append_left _ hy))
    rcases (hMeet x).mp ⟨ml,mk⟩ with rfl|rfl
    · exact (pathWord_interior_avoids G hP).2 hx
    · exact (pathWord_interior_avoids G hP).1 hx
  let B := outerWord a o P Q
  refine ⟨B, outer_cycle G hP hQ hPQ (by omega), ?_, ?_, ?_⟩
  · rw [← hPL.length_eq,← hQK.length_eq,outerLength]
    simp [pathWord]
    omega
  · rw [← hPL.countP_eq,← hQK.countP_eq,outerMarks]
    unfold pathWord
    rw [List.countP_cons,List.countP_append,List.countP_cons,
        List.countP_cons,List.countP_append,List.countP_cons]
    simp only [List.countP_nil]
    omega
  · intro v
    rw [← hPL.mem_iff,← hQK.mem_iff]
    simp only [B,outerWord,pathWord,List.mem_append,List.mem_reverse,List.mem_cons ]
    tauto

theorem CubicFaceSystem.edge_outer (F : CubicFaceSystem G ι) (M : V → Bool)
    {f g : ι} {o a : V} (hfg : f ≠ g)
    (hf : faceUses (F.word f) o a) (hg : faceUses (F.word g) o a) :
    ∃ B, CycleWord G.Adj B ∧
      B.length + 2 = (F.word f).length + (F.word g).length ∧
      B.countP M + (if M o then 1 else 0) + (if M a then 1 else 0) =
        (F.word f).countP M + (F.word g).countP M ∧
      (∀ v, v ∈ B ↔ v ∈ F.word f ∨ v ∈ F.word g) :=
  edge_pair_outer G M (F.cycle f) (F.cycle g) hf hg (F.shared_edge_intersection hfg hf hg)

theorem CubicFaceSystem.edge_outer_lift (F : CubicFaceSystem G ι)
    (M : V → Bool) (port : V → V → Fin 3)
    (hmarked : ∀ v, M v = true → ∀ {x y}, G.Adj v x → G.Adj v y →
      port v x = port v y → x = y)
    (hunmarked : ∀ v, M v = false → ∀ {w}, G.Adj v w → port v w = 0)
    {f g : ι} {o a : V} (hfg : f ≠ g)
    (hf : faceUses (F.word f) o a) (hg : faceUses (F.word g) o a)
    (k : ℕ)
    (hk : k ≤ (F.word f).countP M + (F.word g).countP M
      - (if M o then 1 else 0) - (if M a then 1 else 0)) :
    ∃ W : List (V × Fin 3), CycleWord (truncatedGraph G M port).Adj W ∧
      W.length = (F.word f).length + (F.word g).length - 2
        + ((F.word f).countP M + (F.word g).countP M
          - (if M o then 1 else 0) - (if M a then 1 else 0)) + k := by
  obtain ⟨B,hB,hl,hm,_⟩ := F.edge_outer M hfg hf hg
  obtain ⟨W,hW,hWLen⟩ := word_lift G M port hmarked hunmarked hB k (by omega)
  exact ⟨W,hW,by omega⟩

#print axioms extract_edge_complement
#print axioms CubicFaceSystem.edge_outer
#print axioms CubicFaceSystem.edge_outer_lift
end TriangleLift

