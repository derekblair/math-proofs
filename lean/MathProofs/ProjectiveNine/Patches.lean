import MathProofs.ProjectiveNine.Pentagons

namespace ProjectiveNine
open Finset
variable {F V : Type} [DecidableEq F] [DecidableEq V]

def safe (U A : Finset V) := avoids A.card (countU U A) = true

/-- The four kinds of boundaries used in the proof. The last two differ
in whether the two attached faces meet at the central corner. -/
structure Patches (M : Frame F V) (U : Finset V) : Prop where
  one : ∀ f, safe U (M.rim f)
  two : ∀ {f g x}, f ≠ g → x ∈ M.rim f → x ∈ M.rim g → safe U (M.rim f ∪ M.rim g)
  three : ∀ {f g h x}, f ≠ g → f ≠ h → g ≠ h →
    x ∈ M.rim f → x ∈ M.rim g → x ∈ M.rim h →
    safe U ((M.rim f ∪ M.rim g ∪ M.rim h).erase x)
  ears : ∀ {f g h x y}, f ≠ g → f ≠ h →
    x ∈ M.rim f → x ∈ M.rim g → y ∈ M.rim f → y ∈ M.rim h →
    (M.rim g).card = 3 → (M.rim h).card = 3 →
    Disjoint (M.rim g) (M.rim h) → safe U (M.rim f ∪ M.rim g ∪ M.rim h)

theorem tripleU (U : Finset V) {x y z : V} (a : x ≠ y) (b : x ≠ z) (c : y ≠ z) :
    countU U {x,y,z} = shade U x + shade U y + shade U z := by
  have e : ({x,y,z} : Finset V) = insert x {y,z} := rfl
  rw [e,add_assoc,← pairU U c]
  unfold countU
  by_cases h : x ∈ U
  · rw [insert_inter_of_mem h]; simp [shade,h,a,b,add_comm]
  · rw [insert_inter_of_notMem h]; simp [shade,h]

theorem near (U A : Finset V) {x y z : V} (a : x ≠ y) (b : x ≠ z) (c : y ≠ z)
    (l : x ∈ A) (m : y ∈ A) (n : z ∈ A) {i : ℕ} (h : fits i A.card (countU U A)) :
    Corner.around i (shade U x) (shade U y) (shade U z) = true := by
  have d : ({x,y,z} : Finset V) ⊆ A := by
    intro v hv; simp only [mem_insert,mem_singleton] at hv; rcases hv with rfl|rfl|rfl <;> assumption
  have e := card_le_card (show {x,y,z} ∩ U ⊆ A ∩ U from inter_subset_inter_right d)
  have t := card_le_card (show {x,y,z} \ U ⊆ A \ U by intro v hv; exact mem_sdiff.mpr ⟨d (mem_sdiff.mp hv).1,(mem_sdiff.mp hv).2⟩)
  have p := card_sdiff_add_card_inter A U
  have q := card_sdiff_add_card_inter ({x,y,z} : Finset V) U
  have r := tripleU U a b c
  have u : ({x,y,z} : Finset V).card = 3 := by simp [a,b,c]
  simp only [Corner.around,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq]
  by_cases k : i < 16
  · have j := h.2.1 k
    unfold countU at *
    omega
  · omega

namespace Patches
variable {M : Frame F V} {U : Finset V}

theorem edge (p : Patches M U) {f g x y i j} (d : f ≠ g) (n : x ≠ y)
    (e : M.rim f ∩ M.rim g = {x,y})
    (a : fits i (M.rim f).card (countU U (M.rim f)))
    (b : fits j (M.rim g).card (countU U (M.rim g))) :
    Corner.two i j (shade U x) (shade U y) = true := by
  have m : x ∈ M.rim f ∩ M.rim g := by simp [e]
  have z := p.two d (mem_inter.mp m).1 (mem_inter.mp m).2
  simp only [Corner.two,Bool.or_eq_true,decide_eq_true_eq]
  by_cases r : i < 16 ∧ j < 16
  · have h := card_union_add_card_inter (M.rim f) (M.rim g)
    have l := addU U (M.rim f) (M.rim g)
    rw [e,card_pair n] at h
    rw [e,pairU U n] at l
    have u := a.2.1 r.1
    have v := b.2.1 r.2
    right
    rw [show deg i + deg j - 2 = (M.rim f ∪ M.rim g).card by omega,
        show bare i + bare j - (shade U x + shade U y) =
          countU U (M.rim f ∪ M.rim g) by omega]
    exact z
  · omega

theorem corner (p : Patches M U) {f g h x i j k}
    (d : f ≠ g) (e : f ≠ h) (t : g ≠ h)
    (l : x ∈ M.rim f) (m : x ∈ M.rim g) (n : x ∈ M.rim h)
    (a₁ : fits i (M.rim f).card (countU U (M.rim f)))
    (a₂ : fits j (M.rim g).card (countU U (M.rim g)))
    (a₃ : fits k (M.rim h).card (countU U (M.rim h))) (ij : i ≤ j) (jk : j ≤ k) :
    Corner.Legal ⟨i,j,k,shade U x⟩ := by
  obtain ⟨a,na,ea,ag,ah⟩ := M.opposite t m n
  obtain ⟨b,nb,eb,bf,bh⟩ := M.opposite e l n
  obtain ⟨c,nc,ec,cf,cg⟩ := M.opposite d l m
  have ab : a ≠ b := by rintro rfl; exact na (M.proper d e t l m n bf ag ah)
  have ac : a ≠ c := by rintro rfl; exact na (M.proper d e t l m n cf ag ah)
  have bc : b ≠ c := by rintro rfl; exact nb (M.proper d e t l m n bf cg bh)
  refine ⟨ij,jk,a₃.1,shade_le U x,?_⟩
  have mem (v : V) : shade U v ∈ [0,1] := by unfold shade; split <;> simp
  simp only [Corner.viable,List.any_eq_true]
  refine ⟨_,mem a,_,mem b,_,mem c,?_⟩
  simp only [Corner.localTest,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq]
  refine ⟨⟨⟨⟨⟨⟨near U _ nb nc bc l bf cf a₁,near U _ na nc ac m ag cg a₂⟩,
    near U _ na nb ab n ah bh a₃⟩,p.edge t na ea a₂ a₃⟩,p.edge e nb eb a₁ a₃⟩,
      p.edge d nc ec a₁ a₂⟩,?_⟩
  by_cases r : 16 ≤ k
  · exact .inl r
  right
  let A := M.rim f ∪ M.rim g
  let B := A ∪ M.rim h
  have q : A ∩ M.rim h = {x,a,b} := by
    unfold A
    rw [union_inter_distrib_right,ea,eb]
    ext; simp; tauto
  have u := card_union_add_card_inter (M.rim f) (M.rim g)
  have w := addU U (M.rim f) (M.rim g)
  rw [ec,card_pair nc] at u
  rw [ec,pairU U nc] at w
  have y := card_union_add_card_inter A (M.rim h)
  have z := addU U A (M.rim h)
  rw [q,show ({x,a,b} : Finset V).card = 3 by simp [na,nb,ab]] at y
  rw [q,tripleU U na nb ab] at z
  have ex : x ∈ B := mem_union_right _ n
  have er := card_erase_add_one ex
  have cr : countU U (B.erase x) + shade U x = countU U B := by
    unfold countU
    rw [erase_inter]
    by_cases h : x ∈ U
    · rw [shade,ite_eq_left h]
      exact card_erase_add_one (mem_inter.mpr ⟨ex,h⟩)
    · simp [shade,h]
  have i₁ := a₁.2.1 (by omega)
  have i₂ := a₂.2.1 (by omega)
  have i₃ := a₃.2.1 (by omega)
  change A.card + 2 = _ at u
  change countU U A + _ = _ at w
  change B.card + 3 = _ at y
  change countU U B + _ = _ at z
  have p₁ : (B.erase x).card = deg i + deg j + deg k - 6 := by omega
  have p₂ : countU U (B.erase x) = bare i + bare j + bare k -
      (3*shade U x + shade U a + shade U b + shade U c) := by omega
  rw [← p₁,← p₂]
  exact p.three d e t l m n

theorem label (p : Patches M U) (noBare : ∀ f, (M.rim f).card = 3 →
    countU U (M.rim f) ≠ 3) : ∃ s, Labelled M U s := by
  choose k hk using fun f => classify (M.length f) (noBare f) (p.one f)
  choose f g h fg gh d e t star using M.sorted k
  let s : Survey F V :=
    ⟨k, fun x => ⟨k (f x),k (g x),k (h x),shade U x⟩⟩
  refine ⟨s,hk,fun x => ⟨_,_,_,d x,e x,t x,star x,rfl⟩,fun x => ?_⟩
  exact p.corner (d x) (e x) (t x) (M.inc.mp (by simp [star]))
    (M.inc.mp (by simp [star])) (M.inc.mp (by simp [star])) (hk _) (hk _) (hk _) (fg x) (gh x)

end Patches
end ProjectiveNine
