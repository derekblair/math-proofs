
import PolyhedralInterface
namespace TriangleLift

variable {V : Type*}

theorem orientedSector_reverse {L : List V} {o a b : V}
    (h : OrientedSector L o a b) : OrientedSector L.reverse o b a := by
  obtain ⟨U,W,e,ha,hb⟩ := h
  refine ⟨W.reverse,U.reverse,?_,?_,?_⟩
  · rw [e,List.reverse_append,List.reverse_cons,List.append_assoc]
    rfl
  · rw [← List.reverse_append,List.head?_reverse]
    exact hb
  · rw [← List.reverse_append,List.getLast?_reverse]
    exact ha

theorem Sector.swap {L : List V} {o a b : V} (h : Sector L o a b) : Sector L o b a := by
  rcases h with h|h
  · exact Or.inr (orientedSector_reverse h)
  · exact Or.inl (by simpa using orientedSector_reverse h)

theorem split_at_unique {o : V} {U W U' W' : List V}
    (h : (U ++ o :: W).Nodup) (e : U ++ o :: W = U' ++ o :: W') :
    U = U' ∧ W = W' := by
  induction U generalizing U' with
  | nil =>
    cases U' with
    | nil => exact ⟨rfl,(List.cons.inj e).2⟩
    | cons u us =>
      have hu : o = u := (List.cons.inj e).1
      rw [e] at h
      have h' : (u :: (us ++ o :: W')).Nodup := h
      exact False.elim ((List.nodup_cons.mp h').1 (hu ▸ List.mem_append_right _ (by simp)))
  | cons u us ih =>
    cases U' with
    | nil =>
      have hu : u = o := (List.cons.inj e).1
      exact False.elim ((List.nodup_cons.mp h).1 (hu.symm ▸ List.mem_append_right _ (by simp)))
    | cons v vs =>
      obtain ⟨hu,he⟩ := List.cons.inj e
      obtain ⟨hs,ht⟩ := ih (List.nodup_cons.mp h).2 he
      exact ⟨by rw [hu,hs],ht⟩

theorem orientedSector_unique {L : List V} {o a b c d : V}
    (hn : L.Nodup) (h₁ : OrientedSector L o a b) (h₂ : OrientedSector L o c d) :
    a = c ∧ b = d := by
  obtain ⟨U,W,e,ha,hb⟩ := h₁
  obtain ⟨T,S,e',hc,hd⟩ := h₂
  have ⟨hu,hw⟩ := split_at_unique (e ▸ hn) (e.symm.trans e')
  subst T; subst S
  exact ⟨Option.some.inj (ha.symm.trans hc),Option.some.inj (hb.symm.trans hd)⟩

theorem sector_pair_unique {L : List V} {o a b c d : V}
    (hn : L.Nodup) (h₁ : Sector L o a b) (h₂ : Sector L o c d) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  rcases h₁ with h₁|h₁ <;> rcases h₂ with h₂|h₂
  · exact Or.inl (orientedSector_unique hn h₁ h₂)
  · have h₂' : OrientedSector L o d c := by simpa using orientedSector_reverse h₂
    exact Or.inr (orientedSector_unique hn h₁ h₂')
  · have h₁' : OrientedSector L o b a := by simpa using orientedSector_reverse h₁
    have h := orientedSector_unique hn h₁' h₂
    exact Or.inr ⟨h.2,h.1⟩
  · exact Or.inl (orientedSector_unique (List.nodup_reverse.mpr hn) h₁ h₂)

theorem sector_adjacency (G : SimpleGraph V) {L : List V} {o a b : V}
    (h : CycleWord G.Adj L) (hs : Sector L o a b) :
    G.Adj o a ∧ G.Adj o b ∧ a ≠ b := by
  suffices hAdj : ∀ {L : List V} {a b : V}, CycleWord G.Adj L →
      OrientedSector L o a b → G.Adj o a ∧ G.Adj o b ∧ a ≠ b by
    rcases hs with hs|hs
    · exact hAdj h hs
    · exact hAdj (reverse_cycle_word G h) hs
  intro L a b hw hd
  obtain ⟨U,W,e,ha,hb⟩ := hd
  have hh := rotate_cycle_halves G U (o :: W) (e ▸ hw)
  change CycleWord G.Adj (o :: (W ++ U)) at hh
  obtain ⟨len,hdp,hCh,hClose⟩ := hh
  have adja : G.Adj o a := (List.isChain_cons.mp hCh).1 a (by simp [ha])
  have adjo : G.Adj b o := by
    apply hClose
    · rw [List.getLast?_cons,hb]
      simp
    · simp
  have asplit : Sector L o a b := Or.inl ⟨U,W,e,ha,hb⟩
  obtain ⟨P,hP,_,_⟩ := extract_sector G hw asplit
  exact ⟨adja,adjo.symm,pathWord_endpoints_ne G hP⟩

/-- Ordinary edge occurrence in a simple cyclic facial word, phrased in
orientation-free neighbor form (the other neighbor is existential). -/
def faceUses (L : List V) (o u : V) : Prop := ∃ w, Sector L o u w

theorem sector_vertices (G : SimpleGraph V) {L : List V} {o a b : V}
    (h : CycleWord G.Adj L) (hs : Sector L o a b) : o ∈ L ∧ a ∈ L ∧ b ∈ L := by
  obtain ⟨P,_,_,hp⟩ := extract_sector G h hs
  exact ⟨hp.mem_iff.mp (List.mem_cons_self ..),face_member_start hp,face_member_end hp⟩

theorem faceUses_of_member (G : SimpleGraph V) {L : List V} {o : V}
    (h : CycleWord G.Adj L) (ho : o ∈ L) : ∃ u, faceUses L o u := by
  obtain ⟨U,W,e⟩ := List.mem_iff_append.mp ho
  have hh := h.1
  rw [e] at hh
  simp only [List.length_append,List.length_cons] at hh
  have hne : W ++ U ≠ [] := by
    intro h0
    have hlen := congrArg List.length h0
    simp only [List.length_append,List.length_nil] at hlen
    omega
  obtain ⟨a,ha⟩ := Option.ne_none_iff_exists'.mp (mt List.head?_eq_none_iff.mp hne)
  obtain ⟨b,hb⟩ := Option.ne_none_iff_exists'.mp (mt List.getLast?_eq_none_iff.mp hne)
  exact ⟨a,b,Or.inl ⟨U,W,e,ha,hb⟩⟩

end TriangleLift

namespace TriangleLift

variable {V ι : Type*} {G : SimpleGraph V}

/-- Purely combinatorial closed cubic polyhedral face system.
No cyclic ordering of incident faces and no local sectors are stored. -/
structure CubicFaceSystem (G : SimpleGraph V) (ι : Type*) where
  word : ι → List V
  cycle : ∀ f, CycleWord G.Adj (word f)
  cubic : ∀ o, ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
    ∀ x, G.Adj o x ↔ x = a ∨ x = b ∨ x = c
  edge_two_faces : ∀ {o u}, G.Adj o u →
    ∃ f g, f ≠ g ∧ ∀ h, faceUses (word h) o u ↔ h = f ∨ h = g
  shared_edge_intersection : ∀ {o u f g}, f ≠ g →
    faceUses (word f) o u → faceUses (word g) o u → meetExactly (word f) (word g) o u

theorem CubicFaceSystem.sectors_at_spoke (F : CubicFaceSystem G ι) {o a b c : V}
    (hAdj : ∀ x, G.Adj o x ↔ x = a ∨ x = b ∨ x = c) :
    ∃ f g, f ≠ g ∧ Sector (F.word f) o a b ∧ Sector (F.word g) o a c := by
  have ha := (hAdj a).mpr (Or.inl rfl)
  obtain ⟨f,g,hfg,hI⟩ := F.edge_two_faces ha
  obtain ⟨j,hF⟩ := (hI f).mpr (Or.inl rfl)
  obtain ⟨k,hG⟩ := (hI g).mpr (Or.inr rfl)
  have hclass {w : V} {z : ι} (h : Sector (F.word z) o a w) : w = b ∨ w = c := by
    have ⟨_,hw,hne⟩ := sector_adjacency G (F.cycle z) h
    rcases (hAdj w).mp hw with he|he|he
    · exact False.elim (hne he.symm)
    · exact Or.inl he
    · exact Or.inr he
  have hneq : j ≠ k := by
    intro e
    subst k
    have hj := (sector_vertices G (F.cycle f) hF).2.2
    have hk := (sector_vertices G (F.cycle g) hG).2.2
    have h := (F.shared_edge_intersection hfg ⟨j,hF⟩ ⟨j,hG⟩ j).mp ⟨hj,hk⟩
    have he := sector_adjacency G (F.cycle f) hF
    rcases h with e|e
    · exact G.loopless.irrefl o (e ▸ he.2.1)
    · exact he.2.2 e.symm
  rcases hclass hF with hj|hj <;> rcases hclass hG with hk|hk
  · exact False.elim (hneq (hj.trans hk.symm))
  · exact ⟨f,g,hfg,hj ▸ hF,hk ▸ hG⟩
  · exact ⟨g,f,hfg.symm,hk ▸ hG,hj ▸ hF⟩
  · exact False.elim (hneq (hj.trans hk.symm))

/-- The three sectors at every vertex are realized by three distinct faces;
moreover these faces give the earlier exact local polyhedral star packet.
The named fields really are words of the global face system. -/
theorem CubicFaceSystem.local_star (F : CubicFaceSystem G ι) (o : V) :
    ∃ (f g h : ι) (S : LocalPolyhedralStar G o),
      f ≠ g ∧ f ≠ h ∧ g ≠ h ∧ S.F₁₂ = F.word f ∧ S.F₂₃ = F.word g ∧ S.F₁₃ = F.word h ∧
      (∀ z, o ∈ F.word z ↔ z = f ∨ z = g ∨ z = h) := by
  obtain ⟨a,b,c,hab,hac,hbc,hAdj⟩ := F.cubic o
  obtain ⟨f,h,hfh,hf,hh⟩ := F.sectors_at_spoke hAdj
  have hAdj' (x : V) : G.Adj o x ↔ x = b ∨ x = a ∨ x = c := by
    rw [hAdj]
    tauto
  obtain ⟨_,g,_,_,hg⟩ := F.sectors_at_spoke hAdj'
  have hfg : f ≠ g := by
    intro e
    subst g
    rcases sector_pair_unique (F.cycle f).2.1 hf hg with hx|hx
    · exact hab hx.1
    · exact hac hx.1
  have hgh : g ≠ h := by
    intro e
    subst h
    rcases sector_pair_unique (F.cycle g).2.1 hg hh with hx|hx
    · exact hab hx.1.symm
    · exact hbc hx.1
  let S : LocalPolyhedralStar G o :=
    { a := a
      b := b
      c := c
      F₁₂ := F.word f
      F₂₃ := F.word g
      F₁₃ := F.word h
      cubic := hAdj
      cycle₁₂ := F.cycle f
      cycle₂₃ := F.cycle g
      cycle₁₃ := F.cycle h
      sector₁₂ := hf
      sector₂₃ := hg
      sector₁₃ := hh
      meet₁₂₂₃ := F.shared_edge_intersection hfg ⟨a,hf.swap⟩ ⟨c,hg⟩
      meet₁₂₁₃ := F.shared_edge_intersection hfh ⟨b,hf⟩ ⟨c,hh⟩
      meet₂₃₁₃ := F.shared_edge_intersection hgh ⟨b,hg.swap⟩ ⟨a,hh.swap⟩ }
  have exactly {u : V} {p q z : ι} (ha : G.Adj o u) (hne : p ≠ q)
      (hp : faceUses (F.word p) o u) (hq : faceUses (F.word q) o u)
      (hz : faceUses (F.word z) o u) : z = p ∨ z = q := by
    obtain ⟨p',q',_,hI⟩ := F.edge_two_faces ha
    rcases (hI p).mp hp with ep|ep <;> rcases (hI q).mp hq with eq|eq
    · exact False.elim (hne (ep.trans eq.symm))
    · simpa only [← ep,← eq] using (hI z).mp hz
    · have hh := (hI z).mp hz
      rw [← ep,← eq] at hh
      exact hh.symm
    · exact False.elim (hne (ep.trans eq.symm))
  refine ⟨f,g,h,S,hfg,hfh,hgh,rfl,rfl,rfl,?_⟩
  intro z
  constructor
  · intro hz
    obtain ⟨u,w,he⟩ := faceUses_of_member G (F.cycle z) hz
    have ha := (sector_adjacency G (F.cycle z) he).1
    rcases (hAdj u).mp ha with (rfl|rfl|rfl)
    · have hZ := exactly ha hfh ⟨b,hf⟩ ⟨c,hh⟩ ⟨w,he⟩
      exact hZ.elim Or.inl (fun e => Or.inr (Or.inr e))
    · have hZ := exactly ha hfg ⟨a,hf.swap⟩ ⟨c,hg⟩ ⟨w,he⟩
      exact hZ.elim Or.inl (fun e => Or.inr (Or.inl e))
    · have hZ := exactly ha hgh ⟨b,hg.swap⟩ ⟨a,hh.swap⟩ ⟨w,he⟩
      exact Or.inr hZ
  · rintro (e|e|e)
    · rw [e]; exact (sector_vertices G (F.cycle f) hf).1
    · rw [e]; exact (sector_vertices G (F.cycle g) hg).1
    · rw [e]; exact (sector_vertices G (F.cycle h) hh).1

#print axioms CubicFaceSystem.local_star
end TriangleLift

