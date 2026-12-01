
import PathPatch

namespace TriangleLift
variable {V ι : Type*} {G : SimpleGraph V}

theorem faceUses_of_cyclicEdge {L : List V} {a b : V} (hLen : 3 ≤ L.length)
    (h : cyclicEdge L (Sym2.mk a b)) : faceUses L a b := by
  obtain ⟨U,W,R,he,hr⟩ := edge_path_occurs hLen h
  have helper {K : List V} (hk : K = U++W) : ∃ z, OrientedSector K a b z := by
    cases W with
    | nil =>
      simp only [List.append_nil] at hk
      simp only [List.nil_append] at hr
      refine ⟨(b::R).getLast (by simp),[],b::R,?_,rfl,?_⟩
      · rw [hk,hr]
        rfl
      · simpa using List.getLast?_eq_some_getLast (by simp : b::R ≠ [])
    | cons w W =>
      have wa : w=a := (List.cons.inj hr).1
      have hW : W ++ U = b :: R := (List.cons.inj hr).2
      subst w
      refine ⟨(b::R).getLast (by simp),U,W,hk,?_,?_⟩
      · rw [hW]; rfl
      · rw [hW]
        exact List.getLast?_eq_some_getLast (by simp)
  rcases he with he|he
  · obtain ⟨z,hz⟩ := helper he
    exact ⟨z,Or.inl hz⟩
  · obtain ⟨z,hz⟩ := helper he
    exact ⟨z,Or.inr hz⟩

def CubicFaceSystem.DualAdjacent (F : CubicFaceSystem G ι) (f g : ι) : Prop :=
  f ≠ g ∧ ∃ a b, faceUses (F.word f) a b ∧ faceUses (F.word g) a b

theorem CubicFaceSystem.touch_dual (F : CubicFaceSystem G ι) {f g : ι} {o : V}
    (hne : f ≠ g) (hf : o ∈ F.word f) (hg : o ∈ F.word g) : F.DualAdjacent f g := by
  obtain ⟨i,j,k,S,hij,hik,hjk,hSi,hSj,hSk,hAll⟩ := F.local_star o
  have hi : Sector (F.word i) o S.a S.b := hSi ▸ S.sector₁₂
  have hj : Sector (F.word j) o S.b S.c := hSj ▸ S.sector₂₃
  have hk : Sector (F.word k) o S.a S.c := hSk ▸ S.sector₁₃
  refine ⟨hne,?_⟩
  rcases (hAll f).mp hf with hf|hf|hf <;> rcases (hAll g).mp hg with hg|hg|hg
  · exact False.elim (hne (hf.trans hg.symm))
  · rw [hf,hg]
    exact ⟨o,S.b,⟨S.a,hi.swap⟩,⟨S.c,hj⟩⟩
  · rw [hf,hg]
    exact ⟨o,S.a,⟨S.b,hi⟩,⟨S.c,hk⟩⟩
  · rw [hf,hg]
    exact ⟨o,S.b,⟨S.c,hj⟩,⟨S.a,hi.swap⟩⟩
  · exact False.elim (hne (hf.trans hg.symm))
  · rw [hf,hg]
    exact ⟨o,S.c,⟨S.b,hj.swap⟩,⟨S.a,hk.swap⟩⟩
  · rw [hf,hg]
    exact ⟨o,S.a,⟨S.c,hk⟩,⟨S.b,hi⟩⟩
  · rw [hf,hg]
    exact ⟨o,S.c,⟨S.a,hk.swap⟩,⟨S.b,hj.swap⟩⟩
  · exact False.elim (hne (hf.trans hg.symm))

end TriangleLift

namespace TriangleLift
variable {V ι : Type*} {G : SimpleGraph V}

theorem CubicFaceSystem.edge_faces_exhaust (F : CubicFaceSystem G ι)
    {f g h : ι} {a b : V} (hne : f ≠ g)
    (hf : faceUses (F.word f) a b) (hg : faceUses (F.word g) a b)
    (hh : faceUses (F.word h) a b) : h=f ∨ h=g := by
  obtain ⟨x,hx⟩ := hf
  have hadj := (sector_adjacency G (F.cycle f) hx).1
  obtain ⟨p,q,_,hAll⟩ := F.edge_two_faces hadj
  rcases (hAll f).mp ⟨x,hx⟩ with hf|hf <;> rcases (hAll g).mp hg with hg|hg
  · exact False.elim (hne (hf.trans hg.symm))
  · simpa only [← hf,← hg] using (hAll h).mp hh
  · have he := (hAll h).mp hh
    rw [←hf,←hg] at he
    exact he.symm
  · exact False.elim (hne (hf.trans hg.symm))

/-- Every fresh face has exactly one parent in the existing collection and
no dual edge to any other existing face. The list is in reverse insertion order. -/
inductive HeptagonTree (F : CubicFaceSystem G ι) (M : V → Bool) : List ι → Prop where
  | single (f : ι) (hlen : (F.word f).length=7) (hm : (F.word f).countP M=0) :
      HeptagonTree F M [f]
  | add {fs : List ι} (prev : HeptagonTree F M fs) (f p : ι)
      (fresh : f ∉ fs) (old : p ∈ fs)
      (adj : F.DualAdjacent p f)
      (only : ∀ g ∈ fs, g ≠ p → ¬ F.DualAdjacent g f)
      (hlen : (F.word f).length=7) (hm : (F.word f).countP M=0) :
      HeptagonTree F M (f::fs)

def FaceUnion (F : CubicFaceSystem G ι) (fs : List ι) : Set V :=
  {v | ∃ g ∈ fs, v ∈ F.word g}

theorem unmarked_face_member {M : V → Bool} {L : List V} {v : V}
    (h : L.countP M=0) (hv : v ∈ L) : M v = false := by
  induction L with
  | nil => simp at hv
  | cons a L ih =>
    rw [List.countP_cons] at h
    rcases List.mem_cons.mp hv with e|e
    · subst v
      cases hm : M a <;> simp_all
    · exact ih (by omega) e

theorem HeptagonTree.exposed (F : CubicFaceSystem G ι) (M : V → Bool) {fs : List ι}
    (h : HeptagonTree F M fs) :
    ∃ E : Set (Sym2 V), ExposedPatch G M (FaceUnion F fs) E (5*fs.length+2) 0 ∧
      (∀ g ∈ fs, ∀ e, cyclicEdge (F.word g) e →
        (∀ j ∈ fs, j ≠ g → ¬ cyclicEdge (F.word j) e) → e ∈ E) := by
  induction h with
  | single f hlen hm =>
    let E : Set (Sym2 V) := {e | cyclicEdge (F.word f) e}
    refine ⟨E,?_,?_⟩
    · have hU : FaceUnion F [f] = {v | v ∈ F.word f} := by
        ext v; simp [FaceUnion]
      rw [hU]
      have hseed := ExposedPatch.single (M:=M) (F.word f) (F.cycle f)
      rw [hlen,hm] at hseed
      exact hseed
    · intro g hg e he _
      have eq : g=f := List.mem_singleton.mp hg
      subst g
      exact he
  | add prev f p hnew hp hadj hOnly hlen hm ih =>
    rename_i fs
    obtain ⟨E,hE,hUnique⟩ := ih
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
    refine ⟨NE,?_,?_⟩
    · have hg := ExposedPatch.glue hE (F.word f) (F.cycle f) b a hEdge hfE meet
      have ha : M a = false := unmarked_face_member hm ((meet a).mpr (Or.inl rfl)).2
      have hb : M b = false := unmarked_face_member hm ((meet b).mpr (Or.inr rfl)).2
      rw [hSet]
      have eq : (5 * fs.length + 2 + (F.word f).length - 2) = 5*(f::fs).length+2 := by
        rw [hlen]
        simp only [List.length_cons]
        omega
      rw [←eq]
      simpa [NE,edge,hm,ha,hb] using hg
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

/-- A connected induced six-face heptagon tree with such a leaf order forces
a simple completely unmarked 32-cycle in the core. -/
theorem HeptagonTree.six_cycle32 (F : CubicFaceSystem G ι) (M : V → Bool) {fs : List ι}
    (h : HeptagonTree F M fs) (hlen : fs.length=6) :
    ∃ W : List V, CycleWord G.Adj W ∧ W.length=32 ∧ W.countP M=0 := by
  obtain ⟨E,hP,_⟩ := h.exposed F M
  obtain ⟨W,hW,hd,hm,_,_⟩ := hP.realize
  exact ⟨W,hW,by omega,hm⟩

theorem HeptagonTree.six_lift32 (F : CubicFaceSystem G ι) (M : V → Bool) {fs : List ι}
    (h : HeptagonTree F M fs) (hlen : fs.length=6)
    (port : V → V → Fin 3)
    (hmarked : ∀ v, M v = true → ∀ {x y}, G.Adj v x → G.Adj v y →
      port v x = port v y → x = y)
    (hunmarked : ∀ v, M v = false → ∀ {w}, G.Adj v w → port v w = 0) :
    ∃ W : List (V × Fin 3), CycleWord (truncatedGraph G M port).Adj W ∧ W.length=32 := by
  obtain ⟨E,hP,_⟩ := h.exposed F M
  obtain ⟨W,hW,hLen⟩ := hP.lift port hmarked hunmarked 0 (by omega)
  exact ⟨W,hW,by omega⟩

#print axioms CubicFaceSystem.touch_dual
#print axioms HeptagonTree.six_cycle32
#print axioms HeptagonTree.six_lift32
end TriangleLift

namespace TriangleLift
variable {V ι : Type*} {G : SimpleGraph V}

theorem CubicFaceSystem.DualAdjacent.symm {F : CubicFaceSystem G ι} {f g : ι}
    (h : F.DualAdjacent f g) : F.DualAdjacent g f := by
  obtain ⟨hne,a,b,hf,hg⟩ := h
  exact ⟨hne.symm,a,b,hg,hf⟩

/-- Standard indexed no-chord condition on the actual dual adjacency. -/
def NoDualChords (F : CubicFaceSystem G ι) (fs : List ι) : Prop :=
  ∀ (i j : ℕ) (hi : i < fs.length) (hj : j < fs.length),
    i+1 < j → ¬ F.DualAdjacent fs[i] fs[j]

theorem induced_heptagon_path_tree (F : CubicFaceSystem G ι) (M : V → Bool)
    (fs : List ι) (hn : fs ≠ []) (hnd : fs.Nodup)
    (hc : fs.IsChain F.DualAdjacent) (hch : NoDualChords F fs)
    (hs : ∀ f ∈ fs, (F.word f).length=7 ∧ (F.word f).countP M=0) :
    HeptagonTree F M fs := by
  induction fs with
  | nil => contradiction
  | cons f tail ih =>
    cases tail with
    | nil =>
      have e := hs f (by simp)
      exact HeptagonTree.single f e.1 e.2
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
        (fun g hg => hs g (List.mem_cons_of_mem _ hg))
      have e := hs f (by simp)
      apply HeptagonTree.add hlo f p hFresh (by simp) hadj.symm ?_ e.1 e.2
      intro g hg hne hbad
      have hr : g ∈ rest := (List.mem_cons.mp hg).resolve_left hne
      obtain ⟨j,hj,he⟩ := List.getElem_of_mem hr
      have hj' : j+2 < (f::p::rest).length := by simp only [List.length_cons]; omega
      have h := hch 0 (j+2) (by simp) hj' (by omega)
      change ¬ F.DualAdjacent f rest[j] at h
      exact h (he.symm ▸ hbad.symm)

theorem induced_six_heptagon_path32 (F : CubicFaceSystem G ι) (M : V → Bool)
    (fs : List ι) (hlen : fs.length=6) (hnd : fs.Nodup)
    (hc : fs.IsChain F.DualAdjacent) (hch : NoDualChords F fs)
    (hs : ∀ f ∈ fs, (F.word f).length=7 ∧ (F.word f).countP M=0) :
    ∃ W : List V, CycleWord G.Adj W ∧ W.length=32 ∧ W.countP M=0 := by
  have hn : fs ≠ [] := by intro e; simp [e] at hlen
  exact (induced_heptagon_path_tree F M fs hn hnd hc hch hs).six_cycle32 F M hlen

#print axioms induced_six_heptagon_path32
end TriangleLift

