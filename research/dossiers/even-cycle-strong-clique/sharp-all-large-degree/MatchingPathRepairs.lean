import MatchingPathInduction

namespace StrongCliqueWeighted.PairPaths

variable {V : Type*} [DecidableEq V]

theorem choose_two_labels (S : Finset V) (hS : 2 ≤ S.card) :
    ∃ a ∈ S, ∃ b ∈ S, a ≠ b := by
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
  obtain ⟨b,hb⟩ := Finset.card_pos.mp (show 0 < (S.erase a).card by
    rw [Finset.card_erase_of_mem ha]; omega)
  exact ⟨a,ha,b,(Finset.mem_erase.mp hb).2,(Finset.mem_erase.mp hb).1.symm⟩

theorem choose_three_labels (S : Finset V) (hS : 3 ≤ S.card) :
    ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
  obtain ⟨b,hb,c,hc,hbc⟩ := choose_two_labels (S.erase a) (by
    rw [Finset.card_erase_of_mem ha]; omega)
  obtain ⟨hneB,hmB⟩ := Finset.mem_erase.mp hb
  obtain ⟨hneC,hmC⟩ := Finset.mem_erase.mp hc
  exact ⟨a,ha,b,hmB,c,hmC,hneB.symm,hneC.symm,hbc⟩

theorem cross_contact_of_pair (G : SimpleGraph (V × Bool)) (S : Finset V)
    (hS : StrongPairs G S) (x y : V × Bool)
    (hx : x.1 ∈ S) (hy : y.1 ∈ S) (hne : x.1 ≠ y.1) :
    G.Adj x y ∨ G.Adj x (mate y) ∨ G.Adj (mate x) y ∨ G.Adj (mate x) (mate y) := by
  obtain ⟨a,b,h⟩ := hS.cross x.1 hx y.1 hy hne
  rcases bool_eq_or_flip x.2 a with rfl | ha <;> rcases bool_eq_or_flip y.2 b with rfl | hb
  · exact Or.inl (by simpa using h)
  · exact Or.inr (Or.inl (by simpa [mate,hb] using h))
  · exact Or.inr (Or.inr (Or.inl (by simpa [mate,ha] using h)))
  · exact Or.inr (Or.inr (Or.inr (by simpa [mate,ha,hb] using h)))

/-- First short exceptional repair in the published path lemma. -/
theorem repair_three (G : SimpleGraph (V × Bool)) (S : Finset V)
    (hS : StrongPairs G S) (x y : V × Bool)
    (hx : x.1 ∈ S) (hy : y.1 ∈ S.erase x.1)
    (_ha : G.Adj x y) (hsp : Special G (S.erase x.1) y)
    (hcard : 4 ≤ S.card) : HasLen G S x 3 := by
  let T := S.erase x.1
  let U := T.erase y.1
  have hU : 2 ≤ U.card := by
    rw [show U.card = T.card-1 from Finset.card_erase_of_mem hy]
    rw [show T.card = S.card-1 from Finset.card_erase_of_mem hx]
    omega
  obtain ⟨a,ha,b,hb,hab⟩ := choose_two_labels U hU
  obtain ⟨hay,haT⟩ := Finset.mem_erase.mp ha
  obtain ⟨hby,hbT⟩ := Finset.mem_erase.mp hb
  obtain ⟨hax,haS⟩ := Finset.mem_erase.mp haT
  obtain ⟨hbx,hbS⟩ := Finset.mem_erase.mp hbT
  obtain ⟨hyx,hyS⟩ := Finset.mem_erase.mp hy
  obtain ⟨u,hU,hcl⟩ := hsp.shape
  let z := (a,u a)
  let w := (b,u b)
  have hzy : G.Adj z y := (hU a haT hay).1.symm
  have hzw : G.Adj (mate z) (mate w) :=
    (hcl a haT b hbT hay hby hab _ _).mpr ⟨rfl,rfl⟩
  have hxM : G.Adj x (mate x) := hS.matched x.1 hx x.2
  have hzM : G.Adj z (mate z) := hS.matched a haS (u a)
  have hxz : x.1 ≠ z.1 := hax.symm
  have hxw : x.1 ≠ w.1 := hbx.symm
  have hxy : x.1 ≠ y.1 := hyx.symm
  have hzy' : z.1 ≠ y.1 := hay
  have hzw' : z.1 ≠ w.1 := hab
  rcases cross_contact_of_pair G S hS x z hx haS hxz with hh | hh | hh | hh
  · refine ⟨[z,mate z,mate w],.prepend hx ?_ hh
      (.oneMate haS hbS hzw' hzM hzw),rfl⟩
    intro v hv
    simp at hv
    rcases hv with rfl | rfl | rfl <;> first | exact hxz | exact hxw
  · have hp : Path G S (mate z) [z,y] := by
      have hm : G.Adj (mate z) (mate (mate z)) := hS.matched a haS (!(u a))
      have hh : G.Adj (mate (mate z)) y := by simpa using hzy
      simpa only [mate_mate] using Path.oneMate (x := mate z) (y := y) haS hyS hzy' hm hh
    refine ⟨[mate z,z,y],.prepend hx ?_ hh hp,rfl⟩
    intro v hv
    simp at hv
    rcases hv with rfl | rfl | rfl <;> first | exact hxz | exact hxy
  · refine ⟨[mate x,z,y],.prependMate hx ?_ hxM hh (.one haS hyS hzy' hzy),rfl⟩
    intro v hv
    simp at hv
    rcases hv with rfl | rfl <;> first | exact hxz | exact hxy
  · refine ⟨[mate x,mate z,mate w],.prependMate hx ?_ hxM hh
      (.one haS hbS hzw' hzw),rfl⟩
    intro v hv
    simp at hv
    rcases hv with rfl | rfl <;> first | exact hxz | exact hxw

/-- Second short exceptional repair in the published path lemma. -/
theorem repair_four (G : SimpleGraph (V × Bool)) (S : Finset V)
    (hS : StrongPairs G S) (x y : V × Bool)
    (hx : x.1 ∈ S) (hy : y.1 ∈ S.erase x.1)
    (_ha : G.Adj x y) (hsp : Special G (S.erase x.1) (mate y))
    (hcard : 5 ≤ S.card) : HasLen G S x 4 := by
  let T := S.erase x.1
  let U := T.erase y.1
  have hU : 3 ≤ U.card := by
    rw [show U.card = T.card-1 from Finset.card_erase_of_mem hy]
    rw [show T.card = S.card-1 from Finset.card_erase_of_mem hx]
    omega
  obtain ⟨a,ha,b,hb,c,hc,hab,hac,hbc⟩ := choose_three_labels U hU
  obtain ⟨hay,haT⟩ := Finset.mem_erase.mp ha
  obtain ⟨hby,hbT⟩ := Finset.mem_erase.mp hb
  obtain ⟨hcy,hcT⟩ := Finset.mem_erase.mp hc
  obtain ⟨hax,haS⟩ := Finset.mem_erase.mp haT
  obtain ⟨hbx,hbS⟩ := Finset.mem_erase.mp hbT
  obtain ⟨hcx,hcS⟩ := Finset.mem_erase.mp hcT
  obtain ⟨hyx,hyS⟩ := Finset.mem_erase.mp hy
  obtain ⟨u,hV,hcl⟩ := hsp.shape
  let zp := (a,u a)
  let wp := (b,u b)
  let rp := (c,u c)
  let z := mate zp
  let w := mate wp
  let r := mate rp
  have hyw : G.Adj wp (mate y) := (hV b hbT hby).1.symm
  have hzw : G.Adj z w := (hcl a haT b hbT hay hby hab _ _).mpr ⟨rfl,rfl⟩
  have hwr : G.Adj w r := (hcl b hbT c hcT hby hcy hbc _ _).mpr ⟨rfl,rfl⟩
  have hxM : G.Adj x (mate x) := hS.matched x.1 hx x.2
  have hzM : G.Adj zp (mate zp) := hS.matched a haS (u a)
  have hwM : G.Adj w (mate w) := hS.matched b hbS (!(u b))
  have hxa : x.1 ≠ a := hax.symm
  have hxb : x.1 ≠ b := hbx.symm
  have hxc : x.1 ≠ c := hcx.symm
  have hxy : x.1 ≠ y.1 := hyx.symm
  have hwrP : Path G S w [r] := .one hbS hcS hbc hwr
  have hzwP : Path G S z [w,r] := by
    refine .prepend haS ?_ hzw hwrP
    intro v hv
    simp at hv
    rcases hv with rfl | rfl
    · exact hab
    · exact hac
  rcases cross_contact_of_pair G S hS x zp hx haS hxa with hh | hh | hh | hh
  · have hzp : Path G S zp [z,w,r] := by
      refine .prependMate haS ?_ hzM hzw hwrP
      intro v hv
      simp at hv
      rcases hv with rfl | rfl
      · exact hab
      · exact hac
    refine ⟨[zp,z,w,r],.prepend hx ?_ hh hzp,rfl⟩
    intro v hv
    simp at hv
    rcases hv with rfl | rfl | rfl | rfl <;> first | exact hxa | exact hxb | exact hxc
  · have hwPath : Path G S w [wp,mate y] := by
      simpa only [w,mate_mate] using
        (Path.oneMate (x := w) (y := mate y) hbS hyS hby hwM (show G.Adj (mate w) (mate y) by simpa [w] using hyw))
    have hzPath : Path G S z [w,wp,mate y] := by
      refine .prepend haS ?_ hzw hwPath
      intro v hv
      simp at hv
      rcases hv with rfl | rfl | rfl <;> first | exact hab | exact hay
    refine ⟨[z,w,wp,mate y],.prepend hx ?_ hh hzPath,rfl⟩
    intro v hv
    simp at hv
    rcases hv with rfl | rfl | rfl | rfl <;> first | exact hxa | exact hxb | exact hxy
  · refine ⟨[mate x,zp,z,w],.prependMate hx ?_ hxM hh
      (.oneMate haS hbS hab hzM hzw),rfl⟩
    intro v hv
    simp at hv
    rcases hv with rfl | rfl | rfl <;> first | exact hxa | exact hxb
  · refine ⟨[mate x,z,w,r],.prependMate hx ?_ hxM hh hzwP,rfl⟩
    intro v hv
    simp at hv
    rcases hv with rfl | rfl | rfl <;> first | exact hxa | exact hxb | exact hxc

theorem compatible_path_of_non_special (G : SimpleGraph (V × Bool)) :
    ∀ (l : ℕ) (S : Finset V), StrongPairs G S → ∀ x : V × Bool,
      x.1 ∈ S → HasCross G S x → ¬Special G S x →
      1 ≤ l → l+1 ≤ S.card → HasLen G S x l :=
  general_length_of_two_repairs G (repair_three G) (repair_four G)

#print axioms compatible_path_of_non_special
end StrongCliqueWeighted.PairPaths
