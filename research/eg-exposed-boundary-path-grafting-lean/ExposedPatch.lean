
import FacialEdgeGluing
namespace TriangleLift
variable {V : Type*}
def seam (A B : List V) (e : Sym2 V) : Prop :=
  ∃ a ∈ A.getLast?, ∃ b ∈ B.head?, Sym2.mk a b = e

def walkEdge : List V → Sym2 V → Prop
  | a::b::L, e => Sym2.mk a b = e ∨ walkEdge (b::L) e
  | _, _ => False

def cyclicEdge (L : List V) (e : Sym2 V) : Prop :=
  walkEdge L e ∨ seam L L e

theorem seam_cons_left {a b : V} {L K : List V} {e : Sym2 V} :
    seam (a::b::L) K e ↔ seam (b::L) K e := by
  unfold seam
  rw [List.getLast?_cons_cons]

theorem seam_single_cons {a b : V} {L : List V} {e : Sym2 V} :
    seam [a] (b::L) e ↔ Sym2.mk a b = e := by
  simp [seam]

theorem walkEdge_append (A B : List V) (e : Sym2 V) :
    walkEdge (A++B) e ↔ walkEdge A e ∨ walkEdge B e ∨ seam A B e := by
  induction A with
  | nil => simp [walkEdge,seam]
  | cons a A ih =>
    cases A with
    | nil =>
      cases B with
      | nil => simp [walkEdge,seam]
      | cons b B =>
        rw [List.cons_append]
        change (Sym2.mk a b = e ∨ walkEdge (b::B) e) ↔
          False ∨ walkEdge (b::B) e ∨ seam [a] (b::B) e
        rw [seam_single_cons]
        tauto
    | cons b A =>
      simp only [List.cons_append,walkEdge]
      rw [← List.cons_append,ih,seam_cons_left]
      tauto

theorem seam_flip (A B : List V) (e : Sym2 V) :
    seam A.reverse B.reverse e ↔ seam B A e := by
  simp only [seam,List.getLast?_reverse,List.head?_reverse]
  constructor <;> rintro ⟨a,ha,b,hb,h⟩
  · exact ⟨b,hb,a,ha,Sym2.eq_swap.trans h⟩
  · exact ⟨b,hb,a,ha,Sym2.eq_swap.trans h⟩

theorem walkEdge_reverse (A : List V) (e : Sym2 V) :
    walkEdge A.reverse e ↔ walkEdge A e := by
  induction A with
  | nil => rfl
  | cons a A ih =>
    rw [List.reverse_cons,walkEdge_append,ih]
    have hs : seam A.reverse [a] e ↔ seam [a] A e := by
      simpa using seam_flip A [a] e
    rw [hs]
    cases A with
    | nil => simp [walkEdge,seam]
    | cons b A =>
      rw [seam_single_cons]
      change (walkEdge (b::A) e ∨ False ∨ Sym2.mk a b = e) ↔
        (Sym2.mk a b = e ∨ walkEdge (b::A) e)
      tauto

theorem cyclicEdge_reverse (A : List V) (e : Sym2 V) :
    cyclicEdge A.reverse e ↔ cyclicEdge A e := by
  rw [cyclicEdge,cyclicEdge,walkEdge_reverse,seam_flip]

theorem cyclicEdge_split (A B : List V) (ha : A ≠ []) (hb : B ≠ []) (e : Sym2 V) :
    cyclicEdge (A++B) e ↔
      walkEdge A e ∨ walkEdge B e ∨ seam A B e ∨ seam B A e := by
  rw [cyclicEdge,walkEdge_append]
  have hh : (A++B).head? = A.head? := by
    rw [List.head?_append]
    cases h : A.head?
    · exact False.elim (ha (List.head?_eq_none_iff.mp h))
    · rfl
  have hl : (A++B).getLast? = B.getLast? := by
    rw [List.getLast?_append]
    cases h : B.getLast?
    · exact False.elim (hb (List.getLast?_eq_none_iff.mp h))
    · rfl
  change ((walkEdge A e ∨ walkEdge B e ∨ seam A B e) ∨ seam (A++B) (A++B) e) ↔ _
  have hs : seam (A++B) (A++B) e ↔ seam B A e := by simp only [seam,hh,hl]
  rw [hs]
  tauto

theorem cyclicEdge_rotate (A B : List V) (e : Sym2 V) :
    cyclicEdge (A++B) e ↔ cyclicEdge (B++A) e := by
  by_cases ha : A=[]
  · subst A; simp
  by_cases hb : B=[]
  · subst B; simp
  rw [cyclicEdge_split A B ha hb,cyclicEdge_split B A hb ha]
  tauto

end TriangleLift

namespace TriangleLift
variable {V : Type*}

theorem walkEdge_split_witness {L : List V} {e : Sym2 V} (h : walkEdge L e) :
    ∃ U T x y, L = U ++ x :: y :: T ∧ Sym2.mk x y = e := by
  induction L with
  | nil => exact False.elim h
  | cons x L ih =>
    cases L with
    | nil => exact False.elim h
    | cons y T =>
      rcases h with h|h
      · exact ⟨[],T,x,y,rfl,h⟩
      · obtain ⟨U,W,a,b,e',he⟩ := ih h
        exact ⟨x::U,W,a,b,congrArg (List.cons x) e',he⟩

theorem walkEdge_vertices {L : List V} {e : Sym2 V} (h : walkEdge L e) :
    ∃ x y, x ∈ L ∧ y ∈ L ∧ Sym2.mk x y = e := by
  obtain ⟨U,T,x,y,rfl,he⟩ := walkEdge_split_witness h
  exact ⟨x,y,by simp,by simp,he⟩

theorem path_cyclic_formula (a o : V) (P : List V) (e : Sym2 V) :
    cyclicEdge (pathWord a o P) e ↔ walkEdge (pathWord a o P) e ∨ Sym2.mk a o = e := by
  have hl : (pathWord a o P).getLast? = some o := by
    change ((a::P)++[o]).getLast? = some o
    exact List.getLast?_concat
  unfold cyclicEdge seam
  rw [hl]
  change (walkEdge (pathWord a o P) e ∨ ∃ x ∈ (some o : Option V),
    ∃ y ∈ (some a : Option V), Sym2.mk x y = e) ↔ _
  simp [Sym2.eq_swap (a:=o) (b:=a)]

theorem path_walk_formula (a o : V) (P : List V) (hP : P ≠ []) (e : Sym2 V) :
    walkEdge (pathWord a o P) e ↔
      walkEdge P e ∨ seam [a] P e ∨ seam P [o] e := by
  change walkEdge (([a]++P)++[o]) e ↔ _
  rw [walkEdge_append,walkEdge_append]
  have hlast : ([a]++P).getLast? = P.getLast? := by
    rw [List.getLast?_append]
    cases h : P.getLast?
    · exact False.elim (hP (List.getLast?_eq_none_iff.mp h))
    · rfl
  have he : seam ([a]++P) [o] e ↔ seam P [o] e := by simp only [seam,hlast]
  rw [he]
  change ((False ∨ walkEdge P e ∨ seam [a] P e) ∨ False ∨ seam P [o] e) ↔ _
  tauto

theorem path_walk_not_glue (G : SimpleGraph V) {a o : V} {P : List V}
    (hP : IsPathWord G a o P) (hPn : P ≠ []) :
    ¬ walkEdge (pathWord a o P) (Sym2.mk a o) := by
  rw [path_walk_formula a o P hPn]
  obtain ⟨ha,ho⟩ := pathWord_interior_avoids G hP
  rintro (h|h|h)
  · obtain ⟨x,y,hx,_,he⟩ := walkEdge_vertices h
    rcases Sym2.eq_iff.mp he with h|h
    · exact ha (h.1 ▸ hx)
    · exact ho (h.1 ▸ hx)
  · obtain ⟨x,hx,y,hy,he⟩ := h
    have hm : y ∈ P := List.mem_of_mem_head? hy
    rcases Sym2.eq_iff.mp he with h|h
    · exact ho (h.2 ▸ hm)
    · exact ha (h.2 ▸ hm)
  · obtain ⟨x,hx,y,hy,he⟩ := h
    have hm : x ∈ P := List.mem_of_mem_getLast? hx
    rcases Sym2.eq_iff.mp he with h|h
    · exact ha (h.1 ▸ hm)
    · exact ho (h.1 ▸ hm)

theorem outer_walk_formula (a o : V) (P Q : List V) (hQ : Q ≠ []) (e : Sym2 V) :
    cyclicEdge (outerWord a o P Q) e ↔
      walkEdge (pathWord a o P) e ∨ walkEdge (pathWord a o Q) e := by
  have hQr : Q.reverse ≠ [] := mt List.reverse_eq_nil_iff.mp hQ
  have hp : pathWord a o P ≠ [] := by simp [pathWord]
  change cyclicEdge (pathWord a o P ++ Q.reverse) e ↔ _
  rw [cyclicEdge_split _ _ hp hQr, walkEdge_reverse,path_walk_formula a o Q hQ]
  have hl : (pathWord a o P).getLast? = some o := by
    change ((a::P)++[o]).getLast? = some o
    exact List.getLast?_concat
  have hh : (pathWord a o P).head? = some a := rfl
  have h₁ : seam (pathWord a o P) Q.reverse e ↔ seam Q [o] e := by
    have e' : seam (pathWord a o P) Q.reverse e ↔ seam [o] Q.reverse e := by
      simp [seam,hl]
    rw [e']
    simpa using seam_flip [o] Q e
  have h₂ : seam Q.reverse (pathWord a o P) e ↔ seam [a] Q e := by
    have e' : seam Q.reverse (pathWord a o P) e ↔ seam Q.reverse [a] e := by
      simp [seam,hh]
    rw [e']
    simpa using seam_flip Q [a] e
  rw [h₁,h₂]
  tauto
end TriangleLift

namespace TriangleLift
variable {V : Type*}

theorem open_edge_complement (G : SimpleGraph V) {L : List V} {a o : V}
    (hL : CycleWord G.Adj L) (he : cyclicEdge L (Sym2.mk a o)) :
    ∃ P, IsPathWord G a o P ∧ P ≠ [] ∧ (pathWord a o P).Perm L ∧
      ∀ e, cyclicEdge L e ↔ walkEdge (pathWord a o P) e ∨ Sym2.mk a o = e := by
  have oriented :
      ∃ x y P, Sym2.mk x y = Sym2.mk a o ∧ CycleWord G.Adj (pathWord x y P) ∧
        (pathWord x y P).Perm L ∧ ∀ e, cyclicEdge L e ↔ cyclicEdge (pathWord x y P) e := by
    rcases he with he|he
    · obtain ⟨U,T,x,y,hE,he⟩ := walkEdge_split_witness he
      rw [hE] at hL
      have hrot := rotate_cycle_halves G U (x::y::T) hL
      have hrot' := rotate_cycle_halves G [x] (y::(T++U)) hrot
      refine ⟨y,x,T++U,Sym2.eq_swap.trans he,hrot',?_,?_⟩
      · rw [hE]
        exact (List.perm_append_comm (l₁:=y::(T++U)) (l₂:=[x])).trans
          (List.perm_append_comm (l₁:=x::y::T) (l₂:=U))
      · intro e
        rw [hE,cyclicEdge_rotate U (x::y::T)]
        exact cyclicEdge_rotate [x] (y::(T++U)) e
    · obtain ⟨y,hy,x,hx,hee⟩ := he
      have hx' : L.head? = some x := by simpa using hx
      have hy' : L.getLast? = some y := by simpa using hy
      obtain ⟨T,hT⟩ := List.head?_eq_some_iff.mp hx'
      have hn : T ≠ [] := by
        intro z
        have ht := hL.1
        rw [hT,z] at ht
        simp at ht
      have hTy : T.getLast? = some y := by
        rw [hT] at hy'
        cases T with
        | nil => exact False.elim (hn rfl)
        | cons b P => exact hy'
      obtain ⟨P,eP⟩ := List.getLast?_eq_some_iff.mp hTy
      have e : L = pathWord x y P := by rw [hT,eP]; rfl
      exact ⟨x,y,P,Sym2.eq_swap.trans hee,e ▸ hL,e.symm ▸ List.Perm.refl L,fun _ => by rw [e]⟩
  obtain ⟨x,y,P,hes,hC,hPerm,hE⟩ := oriented
  have finish {P : List V} (hC : CycleWord G.Adj (pathWord a o P))
      (hPerm : (pathWord a o P).Perm L) (hE : ∀ e, cyclicEdge L e ↔ cyclicEdge (pathWord a o P) e) :
      ∃ P, IsPathWord G a o P ∧ P ≠ [] ∧ (pathWord a o P).Perm L ∧
        ∀ e, cyclicEdge L e ↔ walkEdge (pathWord a o P) e ∨ Sym2.mk a o = e := by
    have hn : P ≠ [] := by
      intro e
      have hlen := hC.1
      rw [e] at hlen
      simp [pathWord] at hlen
    exact ⟨P,⟨hC.2.1,hC.2.2.1⟩,hn,hPerm,
      fun e => (hE e).trans (path_cyclic_formula a o P e)⟩
  rcases Sym2.eq_iff.mp hes with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact finish hC hPerm hE
  · apply finish (P:=P.reverse)
    · rw [←pathWord_reverse]
      exact reverse_cycle_word G hC
    · rw [←pathWord_reverse]
      exact (List.reverse_perm _).trans hPerm
    · intro e
      rw [←pathWord_reverse,cyclicEdge_reverse]
      exact hE e

/-- Attaching a facial cycle across one exposed edge preserves precisely the union
of the two old boundary edge sets with that common edge deleted. -/
theorem attach_boundary_exact (G : SimpleGraph V) (M : V → Bool) {L K : List V} {a o : V}
    (hL : CycleWord G.Adj L) (hK : CycleWord G.Adj K)
    (heL : cyclicEdge L (Sym2.mk a o)) (heK : cyclicEdge K (Sym2.mk a o))
    (hMeet : meetExactly L K o a) :
    ∃ B, CycleWord G.Adj B ∧ B.length+2=L.length+K.length ∧
      B.countP M + (if M a then 1 else 0) + (if M o then 1 else 0) = L.countP M+K.countP M ∧
      (∀ v, v ∈ B ↔ v ∈ L ∨ v ∈ K) ∧
      (∀ e, cyclicEdge B e ↔ (cyclicEdge L e ∨ cyclicEdge K e) ∧ e ≠ Sym2.mk a o) := by
  obtain ⟨P,hP,hPne,hPL,hpe⟩ := open_edge_complement G hL heL
  obtain ⟨Q,hQ,hQne,hQK,hqe⟩ := open_edge_complement G hK heK
  have hPQ : P.Disjoint Q := by
    apply List.disjoint_left.mpr
    intro x hx hy
    have ml : x ∈ L := hPL.mem_iff.mp (List.mem_cons_of_mem _ (List.mem_append_left _ hx))
    have mk : x ∈ K := hQK.mem_iff.mp (List.mem_cons_of_mem _ (List.mem_append_left _ hy))
    rcases (hMeet x).mp ⟨ml,mk⟩ with rfl|rfl
    · exact (pathWord_interior_avoids G hP).2 hx
    · exact (pathWord_interior_avoids G hP).1 hx
  have hsize : 0 < P.length+Q.length := by
    have hp := List.length_pos_iff.mpr hPne
    omega
  let B := outerWord a o P Q
  refine ⟨B,outer_cycle G hP hQ hPQ hsize,?_,?_,?_,?_⟩
  · rw [←hPL.length_eq,←hQK.length_eq,outerLength]
    simp [pathWord]
    omega
  · rw [←hPL.countP_eq,←hQK.countP_eq,outerMarks]
    unfold pathWord
    rw [List.countP_cons,List.countP_append,List.countP_cons,
        List.countP_cons,List.countP_append,List.countP_cons]
    simp only [List.countP_nil]
    omega
  · intro v
    rw [←hPL.mem_iff,←hQK.mem_iff]
    simp only [B,outerWord,pathWord,List.mem_append,List.mem_reverse,List.mem_cons]
    tauto
  · intro e
    rw [show B = outerWord a o P Q from rfl,outer_walk_formula _ _ _ _ hQne,hpe,hqe]
    by_cases h : e = Sym2.mk a o
    · subst e
      simp [path_walk_not_glue G hP hPne,path_walk_not_glue G hQ hQne]
    · have hh : Sym2.mk a o ≠ e := Ne.symm h
      simp [h,hh]

#print axioms attach_boundary_exact
end TriangleLift

namespace TriangleLift
variable {V : Type*}

/-- A face sector supplies an actual unordered edge of the cyclic boundary word. -/
theorem cyclicEdge_of_faceUses {L : List V} {o a : V} (hf : faceUses L o a) :
    cyclicEdge L (Sym2.mk a o) := by
  have help {K : List V} {b : V} (hs : OrientedSector K o a b) :
      cyclicEdge K (Sym2.mk a o) := by
    obtain ⟨U,W,e,hH,_⟩ := hs
    obtain ⟨P,hP⟩ := List.head?_eq_some_iff.mp hH
    rw [e,cyclicEdge_rotate U (o :: W)]
    change cyclicEdge (o :: (W++U)) (Sym2.mk a o)
    rw [hP]
    exact Or.inl (Or.inl Sym2.eq_swap)
  obtain ⟨b,hb|hb⟩ := hf
  · exact help hb
  · exact (cyclicEdge_reverse L (Sym2.mk a o)).mp (help hb)

/-- An abstract finite sequence of leaf attachments. Its fields describe the
vertex union, surviving edge mask, and totals without using a boundary word
of the earlier patch. Each step is certified to meet the existing vertex union
exactly in its exposed attachment edge. -/
inductive ExposedPatch (G : SimpleGraph V) (M : V → Bool) :
    Set V → Set (Sym2 V) → ℕ → ℕ → Prop where
  | single (K : List V) (hK : CycleWord G.Adj K) :
      ExposedPatch G M {v | v ∈ K} {e | cyclicEdge K e} K.length (K.countP M)
  | glue {U : Set V} {E : Set (Sym2 V)} {d m : ℕ}
      (prev : ExposedPatch G M U E d m)
      (K : List V) (hK : CycleWord G.Adj K) (a o : V)
      (hE : Sym2.mk a o ∈ E) (hKe : cyclicEdge K (Sym2.mk a o))
      (hMeet : ∀ v, (v ∈ U ∧ v ∈ K) ↔ v = o ∨ v = a) :
      ExposedPatch G M (U ∪ {v | v ∈ K})
        {e | (e ∈ E ∨ cyclicEdge K e) ∧ e ≠ Sym2.mk a o}
        (d+K.length-2)
        (m+K.countP M - (if M a then 1 else 0) - (if M o then 1 else 0))

/-- Every certified finite exposure sequence really has one simple boundary
cycle, with exactly the vertices, exposed edges, and counts computed abstractly. -/
theorem ExposedPatch.realize {G : SimpleGraph V} {M : V → Bool}
    {U : Set V} {E : Set (Sym2 V)} {d m : ℕ}
    (P : ExposedPatch G M U E d m) :
    ∃ B, CycleWord G.Adj B ∧ B.length=d ∧ B.countP M=m ∧
      (∀ v, v ∈ B ↔ v ∈ U) ∧ (∀ e, cyclicEdge B e ↔ e ∈ E) := by
  induction P with
  | single K hK => exact ⟨K,hK,rfl,rfl,fun _ => Iff.rfl,fun _ => Iff.rfl⟩
  | glue prev K hK a o hE hKe hMeet ih =>
    obtain ⟨L,hL,hd,hm,hU,hEd⟩ := ih
    obtain ⟨B,hB,hDl,hMl,hVu,hEu⟩ := attach_boundary_exact G M hL hK
      ((hEd _).mpr hE) hKe (by intro v; rw [hU]; exact hMeet v)
    refine ⟨B,hB,by omega,by omega,?_,?_⟩
    · intro v
      exact (hVu v).trans (or_congr (hU v) Iff.rfl)
    · intro e
      exact (hEu e).trans (and_congr (or_congr (hEd e) Iff.rfl) Iff.rfl)

theorem ExposedPatch.lift {G : SimpleGraph V} {M : V → Bool}
    {U : Set V} {E : Set (Sym2 V)} {d m : ℕ}
    (P : ExposedPatch G M U E d m) (port : V → V → Fin 3)
    (hmarked : ∀ v, M v = true → ∀ {x y}, G.Adj v x → G.Adj v y →
      port v x = port v y → x = y)
    (hunmarked : ∀ v, M v = false → ∀ {w}, G.Adj v w → port v w = 0)
    (k : ℕ) (hk : k ≤ m) :
    ∃ W : List (V × Fin 3), CycleWord (truncatedGraph G M port).Adj W ∧ W.length=d+m+k := by
  obtain ⟨B,hB,hD,hM,_,_⟩ := P.realize
  obtain ⟨W,hW,hl⟩ := word_lift G M port hmarked hunmarked hB k (by omega)
  exact ⟨W,hW,by omega⟩

#print axioms ExposedPatch.realize
#print axioms ExposedPatch.lift
end TriangleLift

