
import PathAttachment
namespace TriangleLift
variable {V : Type*}

theorem edge_path_occurs {L : List V} {a b : V} (hLen : 3 ≤ L.length)
    (h : cyclicEdge L (Sym2.mk a b)) : PathOccursIn L [a,b] := by
  have lin {K : List V} {x y : V} {U T : List V}
      (hK : K = L ∨ K = L.reverse)
      (hk : K = U ++ x::y::T) (he : Sym2.mk x y = Sym2.mk a b) :
      PathOccursIn L [a,b] := by
    rcases Sym2.eq_iff.mp he with ⟨ex,ey⟩|⟨ex,ey⟩ <;> subst x <;> subst y
    · exact ⟨U,a::b::T,T++U,hK.elim (fun e => Or.inl (e.symm.trans hk))
        (fun e => Or.inr (e.symm.trans hk)),rfl⟩
    · have hr : K.reverse = T.reverse ++ a::b::U.reverse := by
        rw [hk,List.reverse_append]
        simp [List.reverse_cons,List.append_assoc]
      refine ⟨T.reverse,a::b::U.reverse,U.reverse++T.reverse,?_,rfl⟩
      rcases hK with e|e
      · exact Or.inr (e ▸ hr)
      · exact Or.inl (by simpa [e] using hr)
  rcases h with h|h
  · obtain ⟨U,T,x,y,e,he⟩ := walkEdge_split_witness h
    exact lin (Or.inl rfl) e he
  · obtain ⟨x,hx,y,hy,he⟩ := h
    obtain ⟨T,hT⟩ := List.head?_eq_some_iff.mp (show L.head? = some y by simpa using hy)
    have hn : T ≠ [] := by
      intro ht
      rw [hT,ht] at hLen
      simp at hLen
    have hl : T.getLast? = some x := by
      have hx' : L.getLast? = some x := by simpa using hx
      rw [hT] at hx'
      cases T with
      | nil => exact False.elim (hn rfl)
      | cons z S => exact hx'
    obtain ⟨P,hP⟩ := List.getLast?_eq_some_iff.mp hl
    have hf : L = (y::P)++[x] := by rw [hT,hP]; rfl
    rcases Sym2.eq_iff.mp he with ⟨ex,ey⟩|⟨ex,ey⟩ <;> subst x <;> subst y
    · exact ⟨b::P,[a],P,Or.inl hf,rfl⟩
    · have hR : L.reverse = (b::P.reverse) ++ [a] := by
        simp [hf,List.reverse_append,List.reverse_cons]
      exact ⟨b::P.reverse,[a],P.reverse,Or.inr hR,rfl⟩

end TriangleLift

namespace TriangleLift
variable {V : Type*}

theorem prefix_extend_if_edge {A R : List V} {x : V}
    (hA : 2 ≤ A.length) (hN : (A++R).Nodup) (hx : x ∉ A)
    (h : ∃ a ∈ A.getLast?, cyclicEdge (A++R) (Sym2.mk a x)) :
    ∃ T, R = x::T := by
  obtain ⟨a,ha,he⟩ := h
  have haA : a ∈ A := List.mem_of_mem_getLast? ha
  have haR : a ∉ R := fun hm => (List.nodup_append.mp hN).2.2 a haA a hm rfl
  have hn : A ≠ [] := by intro hn; simp [hn] at hA
  have hR : R ≠ [] := by
    intro hr
    subst R
    simp only [List.append_nil] at he
    rcases he with he|he
    · obtain ⟨p,q,hp,hq,e⟩ := walkEdge_vertices he
      rcases Sym2.eq_iff.mp e with h|h
      · exact hx (h.2 ▸ hq)
      · exact hx (h.1 ▸ hp)
    · obtain ⟨p,hp,q,hq,e⟩ := he
      have hp' := List.mem_of_mem_getLast? hp
      have hq' := List.mem_of_mem_head? hq
      rcases Sym2.eq_iff.mp e with h|h
      · exact hx (h.2 ▸ hq')
      · exact hx (h.1 ▸ hp')
  rw [cyclicEdge_split A R hn hR] at he
  rcases he with he|he|he|he
  · obtain ⟨p,q,hp,hq,e⟩ := walkEdge_vertices he
    rcases Sym2.eq_iff.mp e with h|h
    · exact False.elim (hx (h.2 ▸ hq))
    · exact False.elim (hx (h.1 ▸ hp))
  · obtain ⟨p,q,hp,hq,e⟩ := walkEdge_vertices he
    rcases Sym2.eq_iff.mp e with h|h
    · exact False.elim (haR (h.1 ▸ hp))
    · exact False.elim (haR (h.2 ▸ hq))
  · obtain ⟨p,hp,q,hq,e⟩ := he
    rcases Sym2.eq_iff.mp e with h|h
    · apply List.head?_eq_some_iff.mp
      have hqo : R.head? = some q := by simpa using hq
      rw [hqo,h.2]
    · exact False.elim (hx (h.1 ▸ List.mem_of_mem_getLast? hp))
  · obtain ⟨p,hp,q,hq,e⟩ := he
    rcases Sym2.eq_iff.mp e with h|h
    · exact False.elim (haR (h.1 ▸ List.mem_of_mem_getLast? hp))
    · have haa : q = a := h.2
      subst q
      have hstart : A.head? = some a := by simpa using hq
      have hend : A.getLast? = some a := by simpa using ha
      obtain ⟨T,hT⟩ := List.head?_eq_some_iff.mp hstart
      have hTne : T ≠ [] := by intro e; simp [hT,e] at hA
      have hlast : T.getLast? = some a := by
        rw [hT] at hend
        cases T with
        | nil => exact False.elim (hTne rfl)
        | cons v W => exact hend
      have hnd : A.Nodup := hN.of_append_left
      rw [hT] at hnd
      have hm : a ∈ T.getLast? := by simp [hlast]
      exact False.elim ((List.nodup_cons.mp hnd).1 (List.mem_of_mem_getLast? hm))

theorem path_occurs_extend (G : SimpleGraph V) {L A : List V} {x : V}
    (hL : CycleWord G.Adj L) (hA : 2 ≤ A.length) (hx : x ∉ A)
    (hOcc : PathOccursIn L A)
    (hEdge : ∃ a ∈ A.getLast?, cyclicEdge L (Sym2.mk a x)) :
    PathOccursIn L (A++[x]) := by
  obtain ⟨U,W,R,hOri,hRot⟩ := hOcc
  have helper {K : List V} (hK : CycleWord G.Adj K) (hKW : K = U++W)
      (hEd : ∃ a ∈ A.getLast?, cyclicEdge K (Sym2.mk a x)) :
      ∃ T, W++U=(A++[x])++T := by
    obtain ⟨q,hq,hqE⟩ := hEd
    rw [hKW] at hK hqE
    have hN := (rotate_cycle_halves G U W hK).2.1
    have hehe := (cyclicEdge_rotate U W _).mp hqE
    rw [hRot] at hN hehe
    obtain ⟨T,hR⟩ := prefix_extend_if_edge hA hN hx ⟨q,hq,hehe⟩
    exact ⟨T,by rw [hRot,hR]; simp [List.append_assoc]⟩
  rcases hOri with h|h
  · obtain ⟨T,hh⟩ := helper hL h hEdge
    exact ⟨U,W,T,Or.inl h,hh⟩
  · have hr : ∃ a ∈ A.getLast?, cyclicEdge L.reverse (Sym2.mk a x) := by
      obtain ⟨q,hq,he⟩ := hEdge
      exact ⟨q,hq,(cyclicEdge_reverse L _).mpr he⟩
    obtain ⟨T,hh⟩ := helper (reverse_cycle_word G hL) h hr
    exact ⟨U,W,T,Or.inr h,hh⟩

/-- A nontrivial simple path all of whose unordered edges are cycle edges
must be a contiguous cyclic segment. No properness condition is needed. -/
theorem contained_simple_path_occurs (G : SimpleGraph V) {L A : List V}
    (hL : CycleWord G.Adj L) (hA : 2 ≤ A.length) (hND : A.Nodup)
    (hed : ∀ e, walkEdge A e → cyclicEdge L e) : PathOccursIn L A := by
  induction A using List.reverseRecOn with
  | nil => simp at hA
  | append_singleton A x ih =>
    have hin : x ∉ A := by
      intro he
      exact (List.nodup_append.mp hND).2.2 x he x (by simp) rfl
    have hg : ∀ e, walkEdge A e → cyclicEdge L e := fun e h =>
      hed e ((walkEdge_append A [x] e).mpr (Or.inl h))
    by_cases hh : 2 ≤ A.length
    · have hOcc := ih hh hND.of_append_left hg
      have hn : A ≠ [] := by intro hh'; simp [hh'] at hh
      obtain ⟨q,hq⟩ := Option.ne_none_iff_exists'.mp (mt List.getLast?_eq_none_iff.mp hn)
      have hhq : q ∈ A.getLast? := by simp [hq]
      have hSeam : seam A [x] (Sym2.mk q x) := ⟨q,hhq,x,by simp,rfl⟩
      exact path_occurs_extend G hL hh hin hOcc ⟨q,hhq,
        hed _ ((walkEdge_append A [x] _).mpr (Or.inr (Or.inr hSeam)))⟩
    · have he : A.length = 1 := by simp at hA; omega
      cases A with
      | nil => simp at he
      | cons a T =>
        have hlenT : T.length + 1 = 1 := he
        have hhT : T = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst T
        exact edge_path_occurs hL.1 (hed _ (Or.inl rfl))

#print axioms contained_simple_path_occurs
end TriangleLift

namespace TriangleLift
variable {V : Type*}

/-- Abstract finite path attachment certificate. The prior state consists of
its boundary vertex/edge sets and counts, not a previously supplied cycle word.
The new cycle's exact intersections are certified by the given simple path. -/
inductive PathPatch (G : SimpleGraph V) (M : V → Bool) :
    Set V → Set (Sym2 V) → ℕ → ℕ → Prop where
  | single (K : List V) (hK : CycleWord G.Adj K) :
      PathPatch G M {v | v ∈ K} {e | cyclicEdge K e} K.length (K.countP M)
  | glue {U : Set V} {E : Set (Sym2 V)} {d m : ℕ}
      (prev : PathPatch G M U E d m)
      (K : List V) (hK : CycleWord G.Adj K) (a o : V) (P : List V)
      (hP : (pathWord a o P).Nodup)
      (hV : ∀ v, (v ∈ U ∧ v ∈ K) ↔ v ∈ pathWord a o P)
      (hE : ∀ e, (e ∈ E ∧ cyclicEdge K e) ↔ walkEdge (pathWord a o P) e) :
      PathPatch G M
        {v | (v ∈ U ∨ v ∈ K) ∧ v ∉ P}
        {e | (e ∈ E ∨ cyclicEdge K e) ∧ ¬ walkEdge (pathWord a o P) e}
        (d+K.length-2*(P.length+1))
        (m+K.countP M - 2*P.countP M - (if M a then 1 else 0) - (if M o then 1 else 0))

theorem PathPatch.realize {G : SimpleGraph V} {M : V → Bool}
    {U : Set V} {E : Set (Sym2 V)} {d m : ℕ}
    (P : PathPatch G M U E d m) :
    ∃ B, CycleWord G.Adj B ∧ B.length=d ∧ B.countP M=m ∧
      (∀ v, v ∈ B ↔ v ∈ U) ∧ (∀ e, cyclicEdge B e ↔ e ∈ E) := by
  induction P with
  | single K hK => exact ⟨K,hK,rfl,rfl,fun _ => Iff.rfl,fun _ => Iff.rfl⟩
  | glue prev K hK a o P hP hV hE ih =>
    obtain ⟨L,hL,hLlen,hLmarks,hLverts,hLedges⟩ := ih
    have pathLength : 2 ≤ (pathWord a o P).length := by simp [pathWord]
    have hLP : PathOccursIn L (pathWord a o P) :=
      contained_simple_path_occurs G hL pathLength hP
        (fun e he => (hLedges e).mpr ((hE e).mpr he).1)
    have hKP : PathOccursIn K (pathWord a o P) :=
      contained_simple_path_occurs G hK pathLength hP
        (fun e he => ((hE e).mpr he).2)
    obtain ⟨B,hB,hBlen,hBmarks,hBV,hBE⟩ := attach_path_exact G M hL hK hLP hKP
      (by intro v; rw [hLverts]; exact hV v)
      (by intro e; rw [hLedges]; exact hE e)
    refine ⟨B,hB,by omega,by omega,?_,?_⟩
    · intro v
      exact (hBV v).trans (and_congr (or_congr (hLverts v) Iff.rfl) Iff.rfl)
    · intro e
      exact (hBE e).trans (and_congr (or_congr (hLedges e) Iff.rfl) Iff.rfl)

theorem PathPatch.lift {G : SimpleGraph V} {M : V → Bool}
    {U : Set V} {E : Set (Sym2 V)} {d m : ℕ}
    (P : PathPatch G M U E d m) (port : V → V → Fin 3)
    (hmarked : ∀ v, M v = true → ∀ {x y}, G.Adj v x → G.Adj v y →
      port v x = port v y → x = y)
    (hunmarked : ∀ v, M v = false → ∀ {w}, G.Adj v w → port v w = 0)
    (k : ℕ) (hk : k ≤ m) :
    ∃ W : List (V × Fin 3), CycleWord (truncatedGraph G M port).Adj W ∧ W.length=d+m+k := by
  obtain ⟨B,hB,hD,hM,_,_⟩ := P.realize
  obtain ⟨W,hW,hl⟩ := word_lift G M port hmarked hunmarked hB k (by omega)
  exact ⟨W,hW,by omega⟩

#print axioms PathPatch.realize
#print axioms PathPatch.lift
end TriangleLift

