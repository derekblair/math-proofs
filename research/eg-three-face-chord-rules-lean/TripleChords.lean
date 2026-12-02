
import LongB0Bridge
namespace TriangleLift
variable {V ι : Type*} {G : SimpleGraph V}

/-- Exact simple boundary of an induced triple, when each shared edge has
an unmarked incident face. Nonconsecutive faces cannot meet at a vertex. -/
theorem induced_triple_outer_sum [DecidableEq V] (F : CubicFaceSystem G ι)
    (M : V → Bool) {a b c : ι}
    (hab : F.DualAdjacent a b) (hbc : F.DualAdjacent b c)
    (hac : a ≠ c) (hch : ¬ F.DualAdjacent a c)
    (hMab : (F.word a).countP M=0 ∨ (F.word b).countP M=0)
    (hMbc : (F.word b).countP M=0 ∨ (F.word c).countP M=0) :
    ∃ W : List V, CycleWord G.Adj W ∧
      W.length+4=(F.word a).length+(F.word b).length+(F.word c).length ∧
      W.countP M=(F.word a).countP M+(F.word b).countP M+(F.word c).countP M := by
  let fs := [a,b,c]
  have hd : fs.Nodup := by
    simp [fs,hab.1,hbc.1,hac]
  have hchain : fs.IsChain F.DualAdjacent := by simp [fs,hab,hbc]
  have hNo : NoDualChords F fs := by
    intro i j hi hj hgap
    have ei : i=0 := by simp [fs] at hi hj; omega
    have ej : j=2 := by simp [fs] at hj; omega
    subst i; subst j
    exact hch
  have sep : SeparatedMarks F M fs := by
    apply separated_of_no_adjacent_marked F M fs
    intro f hf g hg hfg
    change f ∈ [a,b,c] at hf
    change g ∈ [a,b,c] at hg
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf hg
    rcases hf with e|e|e <;> rcases hg with e'|e'|e' <;> subst f <;> subst g
    · exact False.elim (hfg.1 rfl)
    · exact hMab
    · exact False.elim (hch hfg)
    · exact hMab.symm
    · exact False.elim (hfg.1 rfl)
    · exact hMbc
    · exact False.elim (hch hfg.symm)
    · exact hMbc.symm
    · exact False.elim (hfg.1 rfl)
  obtain ⟨W,hW,hLen,hm,_⟩ := induced_face_path_outer F M fs (by simp [fs]) hd hchain hNo
  rw [markedUnion_eq_sum F M hd sep] at hm
  simp only [fs,List.length_cons,List.length_nil,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at hLen hm
  exact ⟨W,hW,by omega,by omega⟩

/-- Under avoidance of length 16, low-charge consecutive interfaces force
the endpoints of the triple to be dual-neighbors whenever the lift interval
of the induced triple would contain 16. -/
theorem triple_forces_chord16 [DecidableEq V] (F : CubicFaceSystem G ι)
    (M : V → Bool) (port : V → V → Fin 3)
    (hmarked : ∀ v, M v = true → ∀ {x y}, G.Adj v x → G.Adj v y →
      port v x = port v y → x = y)
    (hunmarked : ∀ v, M v = false → ∀ {w}, G.Adj v w → port v w = 0)
    (avoid : ¬ ∃ U : List (V × Fin 3),
      CycleWord (truncatedGraph G M port).Adj U ∧ U.length=16)
    {a b c : ι}
    (hab : F.DualAdjacent a b) (hbc : F.DualAdjacent b c) (hac : a ≠ c)
    (hMab : (F.word a).countP M=0 ∨ (F.word b).countP M=0)
    (hMbc : (F.word b).countP M=0 ∨ (F.word c).countP M=0)
    (hInterval :
      let d := (F.word a).length+(F.word b).length+(F.word c).length-4
      let m := (F.word a).countP M+(F.word b).countP M+(F.word c).countP M
      d+m ≤ 16 ∧ 16 ≤ d+2*m) :
    F.DualAdjacent a c := by
  by_contra h
  obtain ⟨W,hW,hD,hM⟩ := induced_triple_outer_sum F M hab hbc hac h hMab hMbc
  dsimp only at hInterval
  let k := 16-(W.length+W.countP M)
  have hk : k ≤ W.countP M := by dsimp [k]; omega
  obtain ⟨U,hU,hLen⟩ := word_lift G M port hmarked hunmarked hW k hk
  exact avoid ⟨U,hU,by dsimp [k] at hLen; omega⟩

end TriangleLift

namespace TriangleLift
variable {V ι : Type*} {G : SimpleGraph V}

structure Avoids16 (G : SimpleGraph V) (M : V → Bool) (port : V → V → Fin 3) : Prop where
  marked : ∀ v, M v = true → ∀ {x y}, G.Adj v x → G.Adj v y →
    port v x = port v y → x = y
  unmarked : ∀ v, M v = false → ∀ {w}, G.Adj v w → port v w = 0
  noCycle : ¬ ∃ U : List (V × Fin 3),
    CycleWord (truncatedGraph G M port).Adj U ∧ U.length=16

/-- P0--N0--P1 or P0--N0--H0: endpoints must touch by a dual edge. -/
theorem p0_n0_p1_or_h0_chord [DecidableEq V] (F : CubicFaceSystem G ι)
    (M : V → Bool) (port : V → V → Fin 3) (H : Avoids16 G M port)
    {p n q : ι} (hpn : F.DualAdjacent p n) (hnq : F.DualAdjacent n q)
    (hpL : (F.word p).length=5) (hpM : (F.word p).countP M=0)
    (hnL : (F.word n).length=9) (hnM : (F.word n).countP M=0)
    (hq : ((F.word q).length=5 ∧ (F.word q).countP M=1) ∨
      ((F.word q).length=6 ∧ (F.word q).countP M=0)) :
    F.DualAdjacent p q := by
  have hne : p≠q := by
    intro e
    subst q
    rcases hq with ⟨hL,hM⟩|⟨hL,hM⟩ <;> omega
  exact triple_forces_chord16 F M port H.marked H.unmarked H.noCycle
    hpn hnq hne (Or.inl hpM) (Or.inl hnM) (by
      dsimp only
      rcases hq with ⟨hL,hM⟩|⟨hL,hM⟩ <;> omega)

/-- Two distinct P0 neighbors at an N1 must be dual-adjacent. -/
theorem p0_n1_p0_chord [DecidableEq V] (F : CubicFaceSystem G ι)
    (M : V → Bool) (port : V → V → Fin 3) (H : Avoids16 G M port)
    {p n q : ι} (hpn : F.DualAdjacent p n) (hnq : F.DualAdjacent n q) (hne : p≠q)
    (hpL : (F.word p).length=5) (hpM : (F.word p).countP M=0)
    (hnL : (F.word n).length=9) (hnM : (F.word n).countP M=1)
    (hqL : (F.word q).length=5) (hqM : (F.word q).countP M=0) :
    F.DualAdjacent p q := by
  exact triple_forces_chord16 F M port H.marked H.unmarked H.noCycle
    hpn hnq hne (Or.inl hpM) (Or.inr hqM) (by dsimp only; omega)

/-- P1--B0--B0 or H0--B0--B0: endpoints must touch by a dual edge. -/
theorem p1_or_h0_b0_b0_chord [DecidableEq V] (F : CubicFaceSystem G ι)
    (M : V → Bool) (port : V → V → Fin 3) (H : Avoids16 G M port)
    {q b c : ι} (hqb : F.DualAdjacent q b) (hbc : F.DualAdjacent b c)
    (hq : ((F.word q).length=5 ∧ (F.word q).countP M=1) ∨
      ((F.word q).length=6 ∧ (F.word q).countP M=0))
    (hbL : (F.word b).length=7) (hbM : (F.word b).countP M=0)
    (hcL : (F.word c).length=7) (hcM : (F.word c).countP M=0) :
    F.DualAdjacent q c := by
  have hne : q≠c := by
    intro e
    subst c
    rcases hq with ⟨hL,hM⟩|⟨hL,hM⟩ <;> omega
  exact triple_forces_chord16 F M port H.marked H.unmarked H.noCycle
    hqb hbc hne (Or.inr hbM) (Or.inl hbM) (by
      dsimp only
      rcases hq with ⟨hL,hM⟩|⟨hL,hM⟩ <;> omega)

#print axioms induced_triple_outer_sum
#print axioms triple_forces_chord16
#print axioms p0_n0_p1_or_h0_chord
#print axioms p0_n1_p0_chord
#print axioms p1_or_h0_b0_b0_chord
end TriangleLift

