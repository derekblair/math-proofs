
import ExposedPatch

namespace TriangleLift
variable {V : Type*}

/-- Contiguous cyclic occurrence, in either traversal direction; an occurrence
may cross the original word's last-to-first seam. -/
def PathOccursIn (L A : List V) : Prop :=
  ∃ U W R, (L = U ++ W ∨ L.reverse = U ++ W) ∧ W ++ U = A ++ R

theorem pathOccurs_normalize (G : SimpleGraph V) {L A : List V}
    (hL : CycleWord G.Adj L) (h : PathOccursIn L A) :
    ∃ R, CycleWord G.Adj (A++R) ∧ (A++R).Perm L ∧
      ∀ e, cyclicEdge L e ↔ cyclicEdge (A++R) e := by
  obtain ⟨U,W,R,hE,he⟩ := h
  have f {K : List V} (hK : CycleWord G.Adj K) (e : K = U++W) :
      CycleWord G.Adj (A++R) ∧ (A++R).Perm K ∧
        ∀ x, cyclicEdge K x ↔ cyclicEdge (A++R) x := by
    rw [e] at hK ⊢
    rw [← he]
    exact ⟨rotate_cycle_halves G U W hK,List.perm_append_comm,
      cyclicEdge_rotate U W⟩
  rcases hE with hE|hE
  · exact ⟨R,f hL hE⟩
  · obtain ⟨hC,hP,hEd⟩ := f (reverse_cycle_word G hL) hE
    exact ⟨R,hC,hP.trans (List.reverse_perm L),fun e =>
      (cyclicEdge_reverse L e).symm.trans (hEd e)⟩

theorem outer_walk_formula_all (a o : V) (P Q : List V) (e : Sym2 V) :
    cyclicEdge (outerWord a o P Q) e ↔
      walkEdge (pathWord a o P) e ∨ walkEdge (pathWord a o Q) e := by
  by_cases hQ : Q=[]
  · subst Q
    simp only [outerWord,List.reverse_nil,List.append_nil]
    change cyclicEdge (pathWord a o P) e ↔
      walkEdge (pathWord a o P) e ∨ (Sym2.mk a o=e ∨ False)
    rw [path_cyclic_formula]
    tauto
  · exact outer_walk_formula a o P Q hQ e

theorem reverse_pathWord (G : SimpleGraph V) {a o : V} {P : List V} (h : IsPathWord G a o P) :
    IsPathWord G o a P.reverse := by
  unfold IsPathWord
  rw [← pathWord_reverse,List.nodup_reverse,List.isChain_reverse]
  exact ⟨h.1,h.2.imp (fun {_ _} h => h.symm)⟩

theorem cyclic_path_complement (G : SimpleGraph V) {L : List V} {a o : V} {P : List V}
    (hL : CycleWord G.Adj L) (hOcc : PathOccursIn L (pathWord a o P)) :
    ∃ Q, IsPathWord G a o P ∧ IsPathWord G a o Q ∧ P.Disjoint Q ∧
      CycleWord G.Adj (outerWord a o P Q) ∧ (outerWord a o P Q).Perm L ∧
      ∀ e, cyclicEdge L e ↔
        walkEdge (pathWord a o P) e ∨ walkEdge (pathWord a o Q) e := by
  obtain ⟨R,hC,hPerm,hEdges⟩ := pathOccurs_normalize G hL hOcc
  have hP : IsPathWord G a o P := ⟨hC.2.1.of_append_left,
    hC.2.2.1.prefix (List.prefix_append _ _)⟩
  have he : pathWord a o P ++ R = (a::P) ++ (o::R) := by simp [pathWord,List.append_assoc]
  have hr : CycleWord G.Adj ((o::R)++(a::P)) :=
    rotate_cycle_halves G (a::P) (o::R) (he ▸ hC)
  have hr' : CycleWord G.Adj (pathWord o a R ++ P) := by
    convert hr using 1
    simp [pathWord,List.append_assoc]
  have hPath : IsPathWord G o a R := ⟨hr'.2.1.of_append_left,
    hr'.2.2.1.prefix (List.prefix_append _ _)⟩
  have e : outerWord a o P R.reverse = pathWord a o P ++ R := by
    simp [outerWord]
  refine ⟨R.reverse,hP,reverse_pathWord G hPath,?_,e.symm ▸ hC, e.symm ▸ hPerm,?_⟩
  · apply List.disjoint_left.mpr
    intro v hv hw
    exact (List.nodup_append.mp hC.2.1).2.2 v
      (List.mem_cons_of_mem _ (List.mem_append_left _ hv)) v (List.mem_reverse.mp hw) rfl
  · intro x
    rw [←e] at hEdges
    exact (hEdges x).trans (outer_walk_formula_all a o P R.reverse x)

end TriangleLift

namespace TriangleLift
variable {V : Type*}

theorem pathWord_mem {a o x : V} {P : List V} :
    x ∈ pathWord a o P ↔ x = a ∨ x = o ∨ x ∈ P := by
  simp only [pathWord,List.mem_cons,List.mem_append]
  tauto

theorem path_edges_disjoint (G : SimpleGraph V) {a o : V} {P Q : List V}
    (hP : IsPathWord G a o P) (hQ : IsPathWord G a o Q)
    (hdj : P.Disjoint Q) (hne : P ≠ [] ∨ Q ≠ []) (e : Sym2 V) :
    ¬ (walkEdge (pathWord a o P) e ∧ walkEdge (pathWord a o Q) e) := by
  rintro ⟨hp,hq⟩
  obtain ⟨U,T,x,y,he,hxy⟩ := walkEdge_split_witness hp
  obtain ⟨z,w,hz,hw,hzw⟩ := walkEdge_vertices hq
  have hm (v : V) (hv : v ∈ pathWord a o P) (hv' : v ∈ pathWord a o Q) :
      v = a ∨ v = o := by
    rcases pathWord_mem.mp hv with e|e|hp'
    · exact Or.inl e
    · exact Or.inr e
    · rcases pathWord_mem.mp hv' with e|e|hq'
      · exact Or.inl e
      · exact Or.inr e
      · exact False.elim (List.disjoint_left.mp hdj hp' hq')
  have nx : x ≠ y := by
    have hn := hP.1
    rw [he] at hn
    have h := (List.nodup_cons.mp (List.nodup_append.mp hn).2.1).1
    exact fun eq => h (eq.symm ▸ List.mem_cons_self ..)
  have hxP : x ∈ pathWord a o P := by rw [he]; simp
  have hyP : y ∈ pathWord a o P := by rw [he]; simp
  have eqs := Sym2.eq_iff.mp (hxy.trans hzw.symm)
  have hxQ : x ∈ pathWord a o Q := eqs.elim (fun h => h.1.symm ▸ hz) (fun h => h.1.symm ▸ hw)
  have hyQ : y ∈ pathWord a o Q := eqs.elim (fun h => h.2.symm ▸ hw) (fun h => h.2.symm ▸ hz)
  have ee : e = Sym2.mk a o := by
    rcases hm x hxP hxQ with ex|ex <;> rcases hm y hyP hyQ with ey|ey
    · exact False.elim (nx (ex.trans ey.symm))
    · rw [←hxy,ex,ey]
    · rw [←hxy,ex,ey,Sym2.eq_swap]
    · exact False.elim (nx (ex.trans ey.symm))
  rw [ee] at hp hq
  exact hne.elim (fun h => path_walk_not_glue G hP h hp) (fun h => path_walk_not_glue G hQ h hq)

end TriangleLift

namespace TriangleLift
variable {V : Type*}

/-- Glue along any nontrivial common boundary segment. The input occurrence
data locates the path in each cyclic word; no complementary path is supplied. -/
theorem attach_path_exact (G : SimpleGraph V) (M : V → Bool)
    {L K : List V} {a o : V} {P : List V}
    (hL : CycleWord G.Adj L) (hK : CycleWord G.Adj K)
    (hLP : PathOccursIn L (pathWord a o P))
    (hKP : PathOccursIn K (pathWord a o P))
    (hV : ∀ v, v ∈ L ∧ v ∈ K ↔ v ∈ pathWord a o P)
    (hE : ∀ e, cyclicEdge L e ∧ cyclicEdge K e ↔ walkEdge (pathWord a o P) e) :
    ∃ B, CycleWord G.Adj B ∧
      B.length + 2*(P.length+1) = L.length+K.length ∧
      B.countP M + 2*P.countP M + (if M a then 1 else 0) + (if M o then 1 else 0) =
        L.countP M+K.countP M ∧
      (∀ v, v ∈ B ↔ (v ∈ L ∨ v ∈ K) ∧ v ∉ P) ∧
      (∀ e, cyclicEdge B e ↔ (cyclicEdge L e ∨ cyclicEdge K e) ∧
        ¬ walkEdge (pathWord a o P) e) := by
  obtain ⟨Q,hP,hQ,hPQ,hCL,hPL,hLE⟩ := cyclic_path_complement G hL hLP
  obtain ⟨R,_,hR,hPR,hCK,hPK,hKE⟩ := cyclic_path_complement G hK hKP
  have memOuter {S : List V} {z : V} : z ∈ outerWord a o P S ↔
      z ∈ pathWord a o P ∨ z ∈ S := by
    simp [outerWord]
  have hQR : Q.Disjoint R := by
    apply List.disjoint_left.mpr
    intro v hq hr
    have hvL := hPL.mem_iff.mp (memOuter.mpr (Or.inr hq))
    have hvK := hPK.mem_iff.mp (memOuter.mpr (Or.inr hr))
    rcases pathWord_mem.mp ((hV v).mp ⟨hvL,hvK⟩) with rfl|rfl|hp
    · exact (pathWord_interior_avoids G hQ).1 hq
    · exact (pathWord_interior_avoids G hQ).2 hq
    · exact List.disjoint_left.mp hPQ hp hq
  have hsizeLP : 0 < P.length+Q.length := by
    have h := hCL.1
    rw [outerLength] at h
    omega
  have hsizeKP : 0 < P.length+R.length := by
    have h := hCK.1
    rw [outerLength] at h
    omega
  have hsize : 0 < Q.length+R.length := by
    by_contra! hx
    have hq : Q=[] := List.eq_nil_of_length_eq_zero (by omega)
    have hr : R=[] := List.eq_nil_of_length_eq_zero (by omega)
    have hQe : walkEdge (pathWord a o Q) (Sym2.mk a o) := by
      rw [hq]
      exact Or.inl rfl
    have hRe : walkEdge (pathWord a o R) (Sym2.mk a o) := by
      rw [hr]
      exact Or.inl rfl
    have hPe := (hE _).mp ⟨(hLE _).mpr (Or.inr hQe),(hKE _).mpr (Or.inr hRe)⟩
    have hn : P ≠ [] := by intro hh; simp [hh,hq] at hsizeLP
    exact path_walk_not_glue G hP hn hPe
  let B := outerWord a o Q R
  refine ⟨B,outer_cycle G hQ hR hQR hsize,?_,?_,?_,?_⟩
  · rw [←hPL.length_eq,←hPK.length_eq]
    simp only [B,outerLength]
    omega
  · rw [←hPL.countP_eq,←hPK.countP_eq]
    simp only [B,outerMarks]
    omega
  · have ha : a ∉ P := (pathWord_interior_avoids G hP).1
    have ho : o ∉ P := (pathWord_interior_avoids G hP).2
    intro v
    have hqp : v ∈ Q → v ∉ P := fun h e => List.disjoint_left.mp hPQ e h
    have hrp : v ∈ R → v ∉ P := fun h e => List.disjoint_left.mp hPR e h
    rw [←hPL.mem_iff,←hPK.mem_iff,memOuter,memOuter,pathWord_mem]
    change v ∈ outerWord a o Q R ↔ _
    simp only [outerWord,List.mem_append,List.mem_reverse,pathWord_mem]
    constructor
    · rintro ((rfl|rfl|hq)|hr)
      · exact ⟨Or.inl (Or.inl (Or.inl rfl)),ha⟩
      · exact ⟨Or.inl (Or.inl (Or.inr (Or.inl rfl))),ho⟩
      · exact ⟨Or.inl (Or.inr hq),hqp hq⟩
      · exact ⟨Or.inr (Or.inr hr),hrp hr⟩
    · tauto
  · intro e
    have hnq : P ≠ [] ∨ Q ≠ [] := by
      by_contra! h
      simp [h.1,h.2] at hsizeLP
    have hnr : P ≠ [] ∨ R ≠ [] := by
      by_contra! h
      simp [h.1,h.2] at hsizeKP
    have h1 := path_edges_disjoint G hP hQ hPQ hnq e
    have h2 := path_edges_disjoint G hP hR hPR hnr e
    rw [show B = outerWord a o Q R from rfl,outer_walk_formula_all,hLE,hKE]
    tauto

#print axioms attach_path_exact
end TriangleLift

namespace TriangleLift
variable {V : Type*}

theorem attach_path_lift (G : SimpleGraph V) (M : V → Bool)
    (port : V → V → Fin 3)
    (hmarked : ∀ v, M v = true → ∀ {x y}, G.Adj v x → G.Adj v y →
      port v x = port v y → x = y)
    (hunmarked : ∀ v, M v = false → ∀ {w}, G.Adj v w → port v w = 0)
    {L K : List V} {a o : V} {P : List V}
    (hL : CycleWord G.Adj L) (hK : CycleWord G.Adj K)
    (hLP : PathOccursIn L (pathWord a o P))
    (hKP : PathOccursIn K (pathWord a o P))
    (hV : ∀ v, v ∈ L ∧ v ∈ K ↔ v ∈ pathWord a o P)
    (hE : ∀ e, cyclicEdge L e ∧ cyclicEdge K e ↔ walkEdge (pathWord a o P) e) :
    let d := L.length+K.length-2*(P.length+1)
    let m := L.countP M+K.countP M
      - 2*P.countP M - (if M a then 1 else 0) - (if M o then 1 else 0)
    ∀ k ≤ m, ∃ W : List (V × Fin 3),
      CycleWord (truncatedGraph G M port).Adj W ∧ W.length=d+m+k := by
  dsimp only
  intro k hk
  obtain ⟨B,hB,hd,hm,_,_⟩ := attach_path_exact G M hL hK hLP hKP hV hE
  obtain ⟨W,hW,hLen⟩ := word_lift G M port hmarked hunmarked hB k (by omega)
  exact ⟨W,hW,by omega⟩

#print axioms attach_path_lift
end TriangleLift

