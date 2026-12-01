
import ThreeFaceGluing

namespace TriangleLift

variable {V : Type*}

/-- The two cyclic neighbors of a face occurrence, specified without fixing a
starting vertex of its word. Half of this split may be empty. -/
def OrientedSector (L : List V) (o a b : V) : Prop :=
  ∃ U W, L = U ++ o :: W ∧ (W ++ U).head? = some a ∧ (W ++ U).getLast? = some b

/-- Facial cycle words may originally be listed in either direction. -/
def Sector (L : List V) (o a b : V) : Prop :=
  OrientedSector L o a b ∨ OrientedSector L.reverse o a b

theorem rotate_cycle_halves (G : SimpleGraph V) (U W : List V)
    (h : CycleWord G.Adj (U++W)) : CycleWord G.Adj (W++U) := by
  by_cases hU : U = []
  · subst U; simpa using h
  by_cases hW : W = []
  · subst W; simpa using h
  obtain ⟨u,hu⟩ := Option.ne_none_iff_exists'.mp (mt List.head?_eq_none_iff.mp hU)
  obtain ⟨w,hw⟩ := Option.ne_none_iff_exists'.mp (mt List.getLast?_eq_none_iff.mp hW)
  obtain ⟨l,hn,hc,hl⟩ := h
  obtain ⟨hUc,hWc,hUW⟩ := List.isChain_append.mp hc
  have hWU : ∀ x ∈ W.getLast?, ∀ y ∈ U.head?, G.Adj x y := by
    simpa only [List.getLast?_append,List.head?_append,hw,hu,Option.some_or] using hl
  refine ⟨?_,List.perm_append_comm.nodup_iff.mp hn,
    List.isChain_append.mpr ⟨hWc,hUc,hWU⟩,?_⟩
  · simpa [List.length_append,Nat.add_comm] using l
  · have h₁ : (U.getLast?).or W.getLast? = U.getLast? := by
      cases h : U.getLast?
      · exact False.elim (hU (List.getLast?_eq_none_iff.mp h))
      · rfl
    have h₂ : (W.head?).or U.head? = W.head? := by
      cases h : W.head?
      · exact False.elim (hW (List.head?_eq_none_iff.mp h))
      · rfl
    rwa [List.getLast?_append,List.head?_append,h₁,h₂]

theorem reverse_cycle_word (G : SimpleGraph V) {L : List V}
    (h : CycleWord G.Adj L) : CycleWord G.Adj L.reverse := by
  obtain ⟨hl,hn,hc,hcl⟩ := h
  refine ⟨by simpa using hl,List.nodup_reverse.mpr hn,
    List.isChain_reverse.mpr (hc.imp (fun {_ _} h => h.symm)),?_⟩
  rw [List.getLast?_reverse,List.head?_reverse]
  intro x hx y hy
  exact (hcl y hy x hx).symm

theorem extract_oriented_sector (G : SimpleGraph V) {L : List V} {o a b : V}
    (h : CycleWord G.Adj L) (hs : OrientedSector L o a b) :
    ∃ P, IsPathWord G a b P ∧ ¬ o ∈ pathWord a b P ∧ (o :: pathWord a b P).Perm L := by
  obtain ⟨U,W,e,hFirst,hLast⟩ := hs
  rw [e] at h ⊢
  have hr := rotate_cycle_halves G U (o :: W) h
  obtain ⟨T,hT⟩ := List.head?_eq_some_iff.mp hFirst
  have hTnz : T ≠ [] := by
    intro he
    have hl := hr.1
    change 3 ≤ (o :: (W ++ U)).length at hl
    rw [hT,he] at hl
    simp at hl
  have hTL : T.getLast? = some b := by
    rw [hT] at hLast
    cases T with
    | nil => exact False.elim (hTnz rfl)
    | cons t ts => exact hLast
  obtain ⟨P,hP⟩ := List.getLast?_eq_some_iff.mp hTL
  have hh : W ++ U = pathWord a b P := by
    rw [hT,hP]
    rfl
  change CycleWord G.Adj (o :: (W ++ U)) at hr
  rw [hh] at hr
  have hnp := List.nodup_cons.mp hr.2.1
  have hcp := List.isChain_cons.mp hr.2.2.1
  refine ⟨P,⟨hnp.2,hcp.2⟩,hnp.1,?_⟩
  rw [← hh]
  exact List.perm_append_comm (l₁:=o :: W) (l₂:=U)

theorem extract_sector (G : SimpleGraph V) {L : List V} {o a b : V}
    (h : CycleWord G.Adj L) (hs : Sector L o a b) :
    ∃ P, IsPathWord G a b P ∧ ¬ o ∈ pathWord a b P ∧ (o :: pathWord a b P).Perm L := by
  rcases hs with hs|hs
  · exact extract_oriented_sector G h hs
  · obtain ⟨P,hP,hO,hL⟩ := extract_oriented_sector G (reverse_cycle_word G h) hs
    exact ⟨P,hP,hO,hL.trans (List.reverse_perm L)⟩

end TriangleLift

namespace TriangleLift
variable {V : Type*}

def meetExactly (L K : List V) (o v : V) : Prop :=
  ∀ x, (x ∈ L ∧ x ∈ K) ↔ (x = o ∨ x = v)

/-- Local data of a cubic polyhedral combinatorial face system.
Faces are unrooted up to cyclic rotation and reversal. The cyclic sector law
records which of the three facial cycles occupies each pair of spokes.
Polyhedrality is the exact pairwise facial intersection on vertex sets. -/
structure LocalPolyhedralStar (G : SimpleGraph V) (o : V) where
  a : V
  b : V
  c : V
  F₁₂ : List V
  F₂₃ : List V
  F₁₃ : List V
  cubic : ∀ x, G.Adj o x ↔ x = a ∨ x = b ∨ x = c
  cycle₁₂ : CycleWord G.Adj F₁₂
  cycle₂₃ : CycleWord G.Adj F₂₃
  cycle₁₃ : CycleWord G.Adj F₁₃
  sector₁₂ : Sector F₁₂ o a b
  sector₂₃ : Sector F₂₃ o b c
  sector₁₃ : Sector F₁₃ o a c
  meet₁₂₂₃ : meetExactly F₁₂ F₂₃ o b
  meet₁₂₁₃ : meetExactly F₁₂ F₁₃ o a
  meet₂₃₁₃ : meetExactly F₂₃ F₁₃ o c

theorem pathWord_endpoints_ne (G : SimpleGraph V) {a b : V} {P : List V}
    (h : IsPathWord G a b P) : a ≠ b := by
  intro e
  have hn := (List.nodup_cons.mp h.1).1
  exact hn (List.mem_append_right _ (by simp [e]))

theorem pathWord_interior_avoids (G : SimpleGraph V) {a b : V} {P : List V}
    (h : IsPathWord G a b P) : a ∉ P ∧ b ∉ P := by
  obtain ⟨ha,hn⟩ := List.nodup_cons.mp h.1
  obtain ⟨_,_,hd⟩ := List.nodup_append.mp hn
  exact ⟨fun e => ha (List.mem_append_left _ e),fun e => hd b e b (by simp) rfl⟩

theorem face_member_of_interior {L : List V} {o a b v : V} {P : List V}
    (h : (o :: pathWord a b P).Perm L) (hv : v ∈ P) : v ∈ L :=
  h.mem_iff.mp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ hv)))

theorem face_member_start {L : List V} {o a b : V} {P : List V}
    (h : (o :: pathWord a b P).Perm L) : a ∈ L :=
  h.mem_iff.mp (List.mem_cons_of_mem _ (List.mem_cons_self ..))

theorem face_member_end {L : List V} {o a b : V} {P : List V}
    (h : (o :: pathWord a b P).Perm L) : b ∈ L :=
  h.mem_iff.mp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ (by simp))))

theorem face_interior_disjoint (G : SimpleGraph V) {L K : List V} {o a b c d v : V}
    {P Q : List V} (hMeet : meetExactly L K o v)
    (hP : IsPathWord G a b P) (hO : o ∉ pathWord a b P)
    (hL : (o :: pathWord a b P).Perm L) (hK : (o :: pathWord c d Q).Perm K)
    (hv : v = a ∨ v = b) : P.Disjoint Q := by
  apply List.disjoint_left.mpr
  intro x hx hq
  have he := (hMeet x).mp ⟨face_member_of_interior hL hx,face_member_of_interior hK hq⟩
  rcases he with e|e
  · subst x
    exact hO (List.mem_cons_of_mem _ (List.mem_append_left _ hx))
  · subst x
    rcases hv with rfl|rfl
    · exact (pathWord_interior_avoids G hP).1 hx
    · exact (pathWord_interior_avoids G hP).2 hx

theorem marked_face_count (M : V → Bool) {L : List V} {o a b : V} {P : List V}
    (h : (o :: pathWord a b P).Perm L) :
    L.countP M = P.countP M + (if M o then 1 else 0) + (if M a then 1 else 0)
      + (if M b then 1 else 0) := by
  rw [← h.countP_eq]
  unfold pathWord
  rw [List.countP_cons,List.countP_cons,List.countP_append,List.countP_cons]
  simp only [List.countP_nil]
  omega

theorem face_length {L : List V} {o a b : V} {P : List V}
    (h : (o :: pathWord a b P).Perm L) : L.length = P.length+3 := by
  rw [← h.length_eq]
  simp [pathWord]

end TriangleLift

namespace TriangleLift
variable {V : Type*}

/-- The three outward paths are derived from facial words plus sector and
pairwise face-intersection laws, not supplied by the caller. -/
theorem polyhedral_h0_h0_n1_lift16 (G : SimpleGraph V) (M : V → Bool)
    (port : V → V → Fin 3) {o : V}
    (F : LocalPolyhedralStar G o)
    (hmarked : ∀ v, M v = true → ∀ {x y}, G.Adj v x → G.Adj v y →
      port v x = port v y → x = y)
    (hunmarked : ∀ v, M v = false → ∀ {w}, G.Adj v w → port v w = 0)
    (hL₁₂ : F.F₁₂.length = 6) (hL₂₃ : F.F₂₃.length = 6) (hL₁₃ : F.F₁₃.length = 9)
    (hM₁₂ : F.F₁₂.countP M = 0) (hM₂₃ : F.F₂₃.countP M = 0)
    (hM₁₃ : F.F₁₃.countP M = 1) :
    ∃ W : List (V × Fin 3), CycleWord (truncatedGraph G M port).Adj W ∧ W.length = 16 := by
  obtain ⟨P,hP,hPO,pP⟩ := extract_sector G F.cycle₁₂ F.sector₁₂
  obtain ⟨Q,hQ,hQO,pQ⟩ := extract_sector G F.cycle₂₃ F.sector₂₃
  obtain ⟨R,hR,hRO,pR⟩ := extract_sector G F.cycle₁₃ F.sector₁₃
  have hPQ := face_interior_disjoint G F.meet₁₂₂₃ hP hPO pP pQ (Or.inr rfl)
  have hPR := face_interior_disjoint G F.meet₁₂₁₃ hP hPO pP pR (Or.inl rfl)
  have hQR := face_interior_disjoint G F.meet₂₃₁₃ hQ hQO pQ pR (Or.inr rfl)
  have ao : F.a ≠ o := fun e => G.loopless.irrefl o ((F.cubic o).mpr (Or.inl e.symm))
  have bo : F.b ≠ o := fun e => G.loopless.irrefl o ((F.cubic o).mpr (Or.inr (Or.inl e.symm)))
  have co : F.c ≠ o := fun e => G.loopless.irrefl o ((F.cubic o).mpr (Or.inr (Or.inr e.symm)))
  have ab := pathWord_endpoints_ne G hP
  have bc := pathWord_endpoints_ne G hQ
  have ac := pathWord_endpoints_ne G hR
  have aQ : F.a ∉ Q := by
    intro ha
    rcases (F.meet₁₂₂₃ _).mp ⟨face_member_start pP,face_member_of_interior pQ ha⟩ with e|e
    · exact ao e
    · exact ab e
  have cP : F.c ∉ P := by
    intro hc
    rcases (F.meet₁₂₂₃ _).mp ⟨face_member_of_interior pP hc,face_member_end pQ⟩ with e|e
    · exact co e
    · exact bc e.symm
  have bR : F.b ∉ R := by
    intro hb
    rcases (F.meet₁₂₁₃ _).mp ⟨face_member_end pP,face_member_of_interior pR hb⟩ with e|e
    · exact bo e
    · exact ab e.symm
  have hpL := face_length pP
  have hqL := face_length pQ
  have hrL := face_length pR
  have hpM := marked_face_count M pP
  have hqM := marked_face_count M pQ
  have hrM := marked_face_count M pR
  have hoM : M o = false := by
    cases e : M o <;> simp [e] at hpM ⊢
    omega
  have haM : M F.a = false := by
    cases e : M F.a <;> simp [e] at hpM ⊢
    omega
  have hbM : M F.b = false := by
    cases e : M F.b <;> simp [e] at hpM ⊢
    omega
  have hcM : M F.c = false := by
    cases e : M F.c <;> simp [e] at hqM ⊢
    omega
  simp only [hoM,haM,hbM,hcM,Bool.false_eq_true,ite_false,Nat.add_zero] at hpM hqM hrM
  exact h0_h0_n1_lift16 G M port hmarked hunmarked hP hQ hR ac aQ cP bR hPQ hPR hQR
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) haM hbM hcM

#print axioms extract_sector
#print axioms polyhedral_h0_h0_n1_lift16
end TriangleLift

