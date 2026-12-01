import HeptagonTree
namespace TriangleLift
variable {V ι : Type*} {G : SimpleGraph V}
/-- Induced attachment order, newest face first. -/
inductive FaceTree (F : CubicFaceSystem G ι) : List ι → Prop where
  | single (f : ι) : FaceTree F [f]
  | add {fs : List ι} (prev : FaceTree F fs) (f p : ι)
      (fresh : f ∉ fs) (old : p ∈ fs) (adj : F.DualAdjacent p f)
      (only : ∀ g ∈ fs, g ≠ p → ¬ F.DualAdjacent g f) : FaceTree F (f::fs)

theorem FaceTree.exposed (F : CubicFaceSystem G ι) (M : V → Bool) {fs : List ι}
    (h : FaceTree F fs) :
    ∃ (E : Set (Sym2 V)) (d m : ℕ), ExposedPatch G M (FaceUnion F fs) E d m ∧
      d + 2*(fs.length-1) = (fs.map (fun f => (F.word f).length)).sum ∧
      2 ≤ d ∧ fs ≠ [] ∧
      (∀ g ∈ fs, ∀ e, cyclicEdge (F.word g) e →
        (∀ j ∈ fs, j ≠ g → ¬ cyclicEdge (F.word j) e) → e ∈ E) := by
  induction h with
  | single f =>
    let E : Set (Sym2 V) := {e | cyclicEdge (F.word f) e}
    refine ⟨E,(F.word f).length,(F.word f).countP M,?_,by simp,by have h := (F.cycle f).1; omega,by simp,?_⟩
    · have hU : FaceUnion F [f] = {v | v ∈ F.word f} := by
        ext v; simp [FaceUnion]
      rw [hU]
      have hseed := ExposedPatch.single (M:=M) (F.word f) (F.cycle f)
      exact hseed
    · intro g hg e he _
      have eq : g=f := List.mem_singleton.mp hg
      subst g
      exact he
  | add prev f p hnew hp hadj hOnly ih =>
    rename_i fs
    obtain ⟨E,d,m,hE,hLen,h2,hneList,hUnique⟩ := ih
    obtain ⟨hne,a,b,haP,haF⟩ := hadj
    let edge := Sym2.mk b a
    have hpE : cyclicEdge (F.word p) edge := cyclicEdge_of_faceUses haP
    have hfE : cyclicEdge (F.word f) edge := cyclicEdge_of_faceUses haF
    have hEdge : edge ∈ E := by
      apply hUnique p hp edge hpE
      intro j hj hjp hjE
      have hjU : faceUses (F.word j) a b := by
        apply faceUses_of_cyclicEdge (F.cycle j).1
        simpa only [edge,Sym2.eq_swap (a:=a) (b:=b)] using hjE
      exact (F.edge_faces_exhaust hne haP haF hjU).elim hjp (fun e => hnew (e ▸ hj))
    have meet : ∀ v, (v ∈ FaceUnion F fs ∧ v ∈ F.word f) ↔ (v=a ∨ v=b) := by
      intro v
      constructor
      · rintro ⟨⟨j,hj,hv⟩,hvf⟩
        by_cases he : j=p
        · subst j
          exact (F.shared_edge_intersection hne haP haF v).mp ⟨hv,hvf⟩
        · have hjf : j≠f := fun e => hnew (e ▸ hj)
          exact False.elim (hOnly j hj he (F.touch_dual hjf hv hvf))
      · intro hx
        obtain ⟨hv,hvf⟩ := (F.shared_edge_intersection hne haP haF v).mpr hx
        exact ⟨⟨p,hp,hv⟩,hvf⟩
    let NE : Set (Sym2 V) := {e | (e ∈ E ∨ cyclicEdge (F.word f) e) ∧ e ≠ edge}
    have hSet : FaceUnion F (f::fs) = FaceUnion F fs ∪ {v | v ∈ F.word f} := by
      ext v
      change (∃ g ∈ f::fs, v ∈ F.word g) ↔ _
      constructor
      · rintro ⟨g,hg,hv⟩
        rcases List.mem_cons.mp hg with rfl|hg
        · exact Or.inr hv
        · exact Or.inl ⟨g,hg,hv⟩
      · rintro (⟨g,hg,hv⟩|hf)
        · exact ⟨g,List.mem_cons_of_mem _ hg,hv⟩
        · exact ⟨f,List.mem_cons_self ..,hf⟩
    let nd := d+(F.word f).length-2
    let nm := m+(F.word f).countP M - (if M b then 1 else 0) - (if M a then 1 else 0)
    have hfLen := (F.cycle f).1
    refine ⟨NE,nd,nm,?_,?_,by dsimp [nd]; omega,by simp,?_⟩
    · have hg := ExposedPatch.glue hE (F.word f) (F.cycle f) b a hEdge hfE meet
      rw [hSet]
      exact hg
    · have hh : 0 < fs.length := List.length_pos_iff.mpr hneList
      simp only [nd,List.length_cons,List.map_cons,List.sum_cons]
      omega
    · intro g hg e he hOther
      have hne' : e ≠ edge := by
        intro ee
        subst e
        by_cases ge : g=f
        · subst g
          exact hOther p (List.mem_cons_of_mem _ hp) hne hpE
        · exact hOther f (List.mem_cons_self ..) (Ne.symm ge) hfE
      rcases List.mem_cons.mp hg with rfl|hg
      · exact ⟨Or.inr he,hne'⟩
      · exact ⟨Or.inl (hUnique g hg e he
          (fun j hj he' => hOther j (List.mem_cons_of_mem _ hj) he')),hne'⟩

end TriangleLift
namespace TriangleLift
variable {V ι : Type*} {G : SimpleGraph V}
theorem induced_face_path_tree (F : CubicFaceSystem G ι)
    (fs : List ι) (hn : fs ≠ []) (hnd : fs.Nodup)
    (hc : fs.IsChain F.DualAdjacent) (hch : NoDualChords F fs) :
    FaceTree F fs := by
  induction fs with
  | nil => contradiction
  | cons f tail ih =>
    cases tail with
    | nil =>
      exact FaceTree.single f
    | cons p rest =>
      have hnd' := (List.nodup_cons.mp hnd).2
      have hFresh := (List.nodup_cons.mp hnd).1
      obtain ⟨hadj,hTail⟩ := List.isChain_cons_cons.mp hc
      have htCh : NoDualChords F (p::rest) := by
        intro i j hi hj hgap
        have hi' : i+1 < (f::p::rest).length := by simp only [List.length_cons] at hi ⊢; omega
        have hj' : j+1 < (f::p::rest).length := by simp only [List.length_cons] at hj ⊢; omega
        have hh := hch (i+1) (j+1) hi' hj' (by omega)
        simpa only [List.getElem_cons_succ] using hh
      have hlo := ih (by simp) hnd' hTail htCh
      apply FaceTree.add hlo f p hFresh (by simp) hadj.symm
      intro g hg hne hbad
      have hr : g ∈ rest := (List.mem_cons.mp hg).resolve_left hne
      obtain ⟨j,hj,he⟩ := List.getElem_of_mem hr
      have hj' : j+2 < (f::p::rest).length := by simp only [List.length_cons]; omega
      have h := hch 0 (j+2) (by simp) hj' (by omega)
      change ¬ F.DualAdjacent f rest[j] at h
      exact h (he.symm ▸ hbad.symm)


def MarkedUnion (F : CubicFaceSystem G ι) (M : V → Bool) [DecidableEq V] (fs : List ι) :
    Finset V := ((fs.flatMap F.word).toFinset).filter fun v => M v = true

theorem FaceTree.outer [DecidableEq V] (F : CubicFaceSystem G ι) (M : V → Bool)
    {fs : List ι} (h : FaceTree F fs) :
    ∃ W : List V, CycleWord G.Adj W ∧
      W.length + 2*(fs.length-1) = (fs.map (fun f => (F.word f).length)).sum ∧
      W.countP M = (MarkedUnion F M fs).card ∧ (∀ v, v ∈ W ↔ v ∈ FaceUnion F fs) := by
  obtain ⟨E,d,m,hP,hd,_,_,_⟩ := h.exposed F M
  obtain ⟨W,hW,hLen,hMarks,hVerts,_⟩ := hP.realize
  have he : W.toFinset = (fs.flatMap F.word).toFinset := by
    ext v
    rw [List.mem_toFinset,List.mem_toFinset,hVerts,List.mem_flatMap]
    rfl
  refine ⟨W,hW,hLen ▸ hd,?_,hVerts⟩
  rw [countP_eq_card W hW.2.1 M,he]
  rfl

def SeparatedMarks (F : CubicFaceSystem G ι) (M : V → Bool) (fs : List ι) : Prop :=
  ∀ f ∈ fs, ∀ g ∈ fs, f ≠ g →
    ∀ v, v ∈ F.word f → v ∈ F.word g → M v = false

theorem separated_of_no_adjacent_marked (F : CubicFaceSystem G ι) (M : V → Bool) (fs : List ι)
    (hs : ∀ f ∈ fs, ∀ g ∈ fs, F.DualAdjacent f g →
      (F.word f).countP M = 0 ∨ (F.word g).countP M = 0) :
    SeparatedMarks F M fs := by
  intro f hf g hg hn v hv hw
  exact (hs f hf g hg (F.touch_dual hn hv hw)).elim
    (fun h => unmarked_face_member h hv) (fun h => unmarked_face_member h hw)

theorem markedUnion_eq_sum [DecidableEq V] (F : CubicFaceSystem G ι) (M : V → Bool)
    {fs : List ι} (hn : fs.Nodup) (hs : SeparatedMarks F M fs) :
    (MarkedUnion F M fs).card = (fs.map (fun f => (F.word f).countP M)).sum := by
  let L := fs.flatMap (fun f => (F.word f).filter M)
  have hL : L.Nodup := by
    apply List.nodup_flatMap.mpr
    refine ⟨fun f _ => (F.cycle f).2.1.filter M,?_⟩
    apply hn.imp_of_mem
    intro f g hf hg hne
    apply List.disjoint_left.mpr
    intro v hv hw
    obtain ⟨e,hv⟩ := List.mem_filter.mp hv
    obtain ⟨e',_⟩ := List.mem_filter.mp hw
    have h := hs f hf g hg hne v e e'
    rw [h] at hv
    contradiction
  have he : MarkedUnion F M fs = L.toFinset := by
    ext v
    simp only [MarkedUnion,L,Finset.mem_filter,List.mem_toFinset,List.mem_flatMap,List.mem_filter]
    constructor
    · rintro ⟨⟨f,hf,he⟩,hM⟩
      exact ⟨f,hf,he,hM⟩
    · rintro ⟨f,hf,he,hM⟩
      exact ⟨⟨f,hf,he⟩,hM⟩
  rw [he,List.toFinset_card_of_nodup hL,List.length_flatMap]
  simp only [List.countP_eq_length_filter]

/-- Arbitrary induced dual path, arbitrary face lengths and marks. -/
theorem induced_face_path_outer [DecidableEq V] (F : CubicFaceSystem G ι) (M : V → Bool)
    (fs : List ι) (hn : fs ≠ []) (hnd : fs.Nodup) (hc : fs.IsChain F.DualAdjacent)
    (hch : NoDualChords F fs) :
    ∃ W : List V, CycleWord G.Adj W ∧
      W.length + 2*(fs.length-1) = (fs.map (fun f => (F.word f).length)).sum ∧
      W.countP M = (MarkedUnion F M fs).card ∧ (∀ v, v ∈ W ↔ v ∈ FaceUnion F fs) :=
  (induced_face_path_tree F fs hn hnd hc hch).outer F M

end TriangleLift

namespace TriangleLift
variable {V ι : Type*} {G : SimpleGraph V}

/-- An induced five-face path whose first face is N3 and whose three interior
faces are B0. The fifth face is typed in the separate boundary/lift theorem. -/
structure LongB0Bridge (F : CubicFaceSystem G ι) (M : V → Bool)
    (n x y w z : ι) : Prop where
  distinct : ([n,x,y,w,z] : List ι).Nodup
  chain : ([n,x,y,w,z] : List ι).IsChain F.DualAdjacent
  noChords : NoDualChords F [n,x,y,w,z]
  nLen : (F.word n).length = 9
  nMark : (F.word n).countP M = 3
  xLen : (F.word x).length = 7
  xMark : (F.word x).countP M = 0
  yLen : (F.word y).length = 7
  yMark : (F.word y).countP M = 0
  wLen : (F.word w).length = 7
  wMark : (F.word w).countP M = 0

theorem LongB0Bridge.outer [DecidableEq V] {F : CubicFaceSystem G ι} {M : V → Bool}
    {n x y w z : ι} (h : LongB0Bridge F M n x y w z) :
    ∃ W : List V, CycleWord G.Adj W ∧
      W.length = 22+(F.word z).length ∧ W.countP M = 3+(F.word z).countP M := by
  let fs : List ι := [n,x,y,w,z]
  have hNZ : ¬ F.DualAdjacent n z := by
    have H := h.noChords 0 4 (by simp) (by simp) (by decide)
    exact H
  have endpoints : ∀ f ∈ fs, (F.word f).countP M ≠ 0 → f=n ∨ f=z := by
    intro f hf hn
    change f ∈ [n,x,y,w,z] at hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with e|e|e|e|e
    · exact Or.inl e
    · exact False.elim (hn (e.symm ▸ h.xMark))
    · exact False.elim (hn (e.symm ▸ h.yMark))
    · exact False.elim (hn (e.symm ▸ h.wMark))
    · exact Or.inr e
  have dis : SeparatedMarks F M fs := by
    apply separated_of_no_adjacent_marked F M fs
    intro f hf g hg he
    by_contra hn
    push Not at hn
    rcases endpoints f hf hn.1 with e|e <;> rcases endpoints g hg hn.2 with ee|ee
    · exact he.1 (e.trans ee.symm)
    · exact hNZ (e ▸ ee ▸ he)
    · exact hNZ ((e ▸ ee ▸ he).symm)
    · exact he.1 (e.trans ee.symm)
  obtain ⟨W,hW,hlen,hm,_⟩ := induced_face_path_outer F M fs (by simp [fs])
    h.distinct h.chain h.noChords
  rw [markedUnion_eq_sum F M h.distinct dis] at hm
  dsimp [fs] at hlen hm
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,h.nLen,h.xLen,h.yLen,h.wLen] at hlen
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,h.nMark,h.xMark,h.yMark,h.wMark] at hm
  exact ⟨W,hW,by omega,by omega⟩

theorem LongB0Bridge.lift32 [DecidableEq V] {F : CubicFaceSystem G ι} {M : V → Bool}
    {n x y w z : ι} (h : LongB0Bridge F M n x y w z)
    (port : V → V → Fin 3)
    (hmarked : ∀ v, M v = true → ∀ {x y}, G.Adj v x → G.Adj v y →
      port v x = port v y → x = y)
    (hunmarked : ∀ v, M v = false → ∀ {v'}, G.Adj v v' → port v v' = 0)
    (hz : ((F.word z).length=7 ∧ (F.word z).countP M=0) ∨
      ((F.word z).length=5 ∧ ((F.word z).countP M=0 ∨ (F.word z).countP M=1)) ∨
      ((F.word z).length=6 ∧ (F.word z).countP M=0)) :
    ∃ W : List (V × Fin 3), CycleWord (truncatedGraph G M port).Adj W ∧ W.length=32 := by
  obtain ⟨W,hW,d,m⟩ := h.outer
  have hh : W.length+W.countP M ≤ 32 ∧ 32 ≤ W.length+2*W.countP M := by
    rcases hz with ⟨e,g⟩|⟨e,g|g⟩|⟨e,g⟩ <;> omega
  let k := 32-(W.length+W.countP M)
  have hk : k ≤ W.countP M := by dsimp [k]; omega
  obtain ⟨U,hU,hLen⟩ := word_lift G M port hmarked hunmarked hW k hk
  exact ⟨U,hU,by dsimp [k] at hLen; omega⟩

#print axioms induced_face_path_outer
#print axioms LongB0Bridge.outer
#print axioms LongB0Bridge.lift32
end TriangleLift

namespace TriangleLift
variable {V ι : Type*} {G : SimpleGraph V}

theorem induced_face_path_lift [DecidableEq V] (F : CubicFaceSystem G ι) (M : V → Bool)
    (fs : List ι) (hn : fs ≠ []) (hnd : fs.Nodup) (hc : fs.IsChain F.DualAdjacent)
    (hch : NoDualChords F fs) (port : V → V → Fin 3)
    (hmarked : ∀ v, M v = true → ∀ {x y}, G.Adj v x → G.Adj v y →
      port v x = port v y → x = y)
    (hunmarked : ∀ v, M v = false → ∀ {v'}, G.Adj v v' → port v v' = 0) :
    let d := (fs.map (fun f => (F.word f).length)).sum - 2*(fs.length-1)
    let m := (MarkedUnion F M fs).card
    ∀ k ≤ m, ∃ W : List (V × Fin 3),
      CycleWord (truncatedGraph G M port).Adj W ∧ W.length = d+m+k := by
  dsimp only
  intro k hk
  obtain ⟨W,hW,hd,hm,_⟩ := induced_face_path_outer F M fs hn hnd hc hch
  obtain ⟨U,hU,hL⟩ := word_lift G M port hmarked hunmarked hW k (by omega)
  exact ⟨U,hU,by omega⟩

theorem LongB0Bridge.b0_boundary [DecidableEq V] {F : CubicFaceSystem G ι} {M : V → Bool}
    {n x y w z : ι} (h : LongB0Bridge F M n x y w z)
    (hL : (F.word z).length=7) (hm : (F.word z).countP M=0) :
    ∃ W, CycleWord G.Adj W ∧ W.length=29 ∧ W.countP M=3 := by
  obtain ⟨W,hW,hd,hn⟩ := h.outer
  exact ⟨W,hW,by omega,by omega⟩

theorem LongB0Bridge.pentagon_boundary [DecidableEq V] {F : CubicFaceSystem G ι} {M : V → Bool}
    {n x y w z : ι} (h : LongB0Bridge F M n x y w z)
    (hL : (F.word z).length=5) (hm : (F.word z).countP M=0 ∨ (F.word z).countP M=1) :
    ∃ W, CycleWord G.Adj W ∧ W.length=27 ∧
      W.countP M=3+(F.word z).countP M ∧ (W.countP M=3 ∨ W.countP M=4) := by
  obtain ⟨W,hW,hd,hn⟩ := h.outer
  exact ⟨W,hW,by omega,hn,by omega⟩

theorem LongB0Bridge.h0_boundary [DecidableEq V] {F : CubicFaceSystem G ι} {M : V → Bool}
    {n x y w z : ι} (h : LongB0Bridge F M n x y w z)
    (hL : (F.word z).length=6) (hm : (F.word z).countP M=0) :
    ∃ W, CycleWord G.Adj W ∧ W.length=28 ∧ W.countP M=3 := by
  obtain ⟨W,hW,hd,hn⟩ := h.outer
  exact ⟨W,hW,by omega,by omega⟩

#print axioms induced_face_path_lift
end TriangleLift

