import SingletonChain
import DenseBlockPrescribed
import CliqueBlockCycle

namespace StrongCliqueWeighted
variable {V : Type*} [DecidableEq V]

theorem oriented_edges_word_nodup (G : SimpleGraph V)
    (M : Finset (Sym2 V)) (hM : EdgeMatching G M) (O : MatchingOrientation M) :
    ∀ l : List {e // e ∈ M}, l.Nodup →
      (l.flatMap (fun i ↦ [O.root i,O.partner i])).Nodup := by
  intro l
  induction l with
  | nil => simp
  | cons i t ih =>
    intro hn
    obtain ⟨hit,ht⟩ := List.nodup_cons.mp hn
    change (O.root i::O.partner i::t.flatMap (fun j ↦ [O.root j,O.partner j])).Nodup
    have hRoot (x : V) (hx : x ∈ i.val) :
        x ∉ t.flatMap (fun j ↦ [O.root j,O.partner j]) := by
      intro h
      obtain ⟨j,hj,hxj⟩ := List.mem_flatMap.mp h
      have hij : i ≠ j := fun e ↦ hit (e.symm ▸ hj)
      have he : x ∈ j.val := by
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hxj
        rcases hxj with rfl | rfl
        · exact O.root_mem j
        · exact O.partner_mem j
      exact O.disjoint_indices hM hij hx he rfl
    refine List.nodup_cons.mpr ⟨?_,List.nodup_cons.mpr ⟨hRoot _ (O.partner_mem i),ih ht⟩⟩
    intro h
    rcases List.mem_cons.mp h with he | h
    · exact O.root_ne_any_partner hM i i he
    · exact hRoot _ (O.root_mem i) h

private theorem relation_left_member {A B : Type*} {R : A → B → Prop}
    {l : List A} {t : List B} (hr : List.Forall₂ R l t) {a : A}
    (ha : a ∈ l) : ∃ b ∈ t, R a b := by
  induction hr with
  | nil => simp at ha
  | @cons x y xs ys h _ ih =>
    rcases List.mem_cons.mp ha with rfl | hm
    · exact ⟨y,by simp,h⟩
    · obtain ⟨b,hb,hRb⟩ := ih hm
      exact ⟨b,List.mem_cons_of_mem _ hb,hRb⟩

/-- Each chosen missing edge becomes a disjoint three-vertex
path whose two endpoints are roots and whose interior is free. -/
theorem missing_matching_word_pack_exact (G : SimpleGraph V) [DecidableRel G.Adj]
    (S Z : Finset V) (hSZ : Disjoint S Z)
    (M : Finset (Sym2 V)) (hM : EdgeMatching Gᶜ M)
    (hIn : ∀ e ∈ M, ∀ a ∈ e, a ∈ S)
    (hPool : ∀ a ∈ S, ∀ b ∈ S, Gᶜ.Adj a b →
      M.card ≤ (Z.filter (fun z ↦ G.Adj a z ∧ G.Adj z b)).card) :
    ∃ P : List (List V), P.length=M.card ∧ P.flatten.length=3*M.card ∧
      P.flatten.Nodup ∧
      (∀ p ∈ P, AnchoredBlock G.Adj S p ∧ p.length=3) ∧
      (∀ v ∈ P.flatten, v ∈ S ∪ Z) ∧
      (P.flatten.toFinset ∩ S).card = 2*M.card ∧
      ∀ a ∈ P.flatten.toFinset ∩ S, ∃ e ∈ M, a ∈ e := by
  classical
  obtain ⟨O,_⟩ := MatchingOrientation.exists_prioritized M (fun _ ↦ True)
  let e := M.attach.toList
  let pool := fun i : {e // e ∈ M} ↦ Z.filter (fun z ↦ G.Adj (O.root i) z ∧ G.Adj z (O.partner i))
  have heN : e.Nodup := Finset.nodup_toList _
  have heL : e.length = M.card := by simp [e]
  have hFirst (i : {e // e ∈ M}) : O.root i ∈ S := hIn i.val i.property _ (O.root_mem i)
  have hLast (i : {e // e ∈ M}) : O.partner i ∈ S := hIn i.val i.property _ (O.partner_mem i)
  have hpools : ∀ i ∈ e, e.length + (∅ : Finset V).card ≤ (pool i).card := by
    intro i _
    have h := hM.1 i.val i.property
    rw [O.edge_eq i] at h
    simpa [heL,pool] using hPool _ (hFirst i) _ (hLast i) h
  obtain ⟨f,hRel,hFN,_⟩ := fresh_pool_word pool e ∅ hpools
  have hEN := oriented_edges_word_nodup Gᶜ M hM O e heN
  suffices h :
      ∀ (e' : List {e // e ∈ M}) (f' : List V),
        List.Forall₂ (fun z i ↦ z ∈ pool i) f' e' → f'.Nodup →
        (e'.flatMap (fun i ↦ [O.root i,O.partner i])).Nodup →
        ∃ P : List (List V), P.length=e'.length ∧ P.flatten.length=3*e'.length ∧
          P.flatten.Nodup ∧
          (∀ p ∈ P, AnchoredBlock G.Adj S p ∧ p.length=3) ∧
          (∀ v ∈ P.flatten, v ∈ S ∪ Z) ∧
          P.flatten.toFinset ∩ S = (e'.flatMap (fun i ↦ [O.root i,O.partner i])).toFinset ∧
          (∀ v ∈ P.flatten, v ∈ (e'.flatMap (fun i ↦ [O.root i,O.partner i])) ∨ v ∈ f') by
    obtain ⟨P,hL,hPL,hPN,hA,hI,hF,_⟩ := h e f hRel hFN hEN
    have hLen (t : List {e // e ∈ M}) :
        (t.flatMap (fun i ↦ [O.root i,O.partner i])).length = 2*t.length := by
      induction t with
      | nil => simp
      | cons j t ih => simp [ih]; omega
    refine ⟨P,hL.trans heL,by simpa [heL] using hPL,hPN,hA,hI,?_,?_⟩
    · rw [hF,List.toFinset_card_of_nodup hEN,hLen,heL]
    · intro a ha
      rw [hF] at ha
      obtain ⟨i,_,hai⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp ha)
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hai
      rcases hai with rfl|rfl
      · exact ⟨i.val,i.property,O.root_mem i⟩
      · exact ⟨i.val,i.property,O.partner_mem i⟩
  intro e' f' hR
  induction hR with
  | nil => intro _ _; exact ⟨[],by simp⟩
  | @cons z i fs es hz hr ih =>
    intro hZN hEN
    change (O.root i::O.partner i::es.flatMap (fun j ↦ [O.root j,O.partner j])).Nodup at hEN
    obtain ⟨hA,hEN'⟩ := List.nodup_cons.mp hEN
    obtain ⟨hB,hEnt⟩ := List.nodup_cons.mp hEN'
    obtain ⟨hzN,hFnt⟩ := List.nodup_cons.mp hZN
    obtain ⟨P,hPL,hLen,hN,hBlock,hMem,hFoot,hRepr⟩ := ih hFnt hEnt
    obtain ⟨hzZ,haz,hzb⟩ := Finset.mem_filter.mp hz
    let a := O.root i
    let b := O.partner i
    have ha : a ∈ S := hFirst i
    have hb : b ∈ S := hLast i
    have hzS : z ∉ S := fun h ↦ Finset.disjoint_left.mp hSZ h hzZ
    have haN : a ≠ b := O.root_ne_any_partner hM i i
    have haz' : a ≠ z := haz.ne
    have hzb' : z ≠ b := hzb.ne
    refine ⟨[a,z,b]::P,by simp [hPL],?_,?_,?_,?_,?_,?_⟩
    · simp [hLen]; omega
    · change ([a,z,b]++P.flatten).Nodup
      refine List.nodup_append.mpr ⟨by simp [haN,haz',hzb'],hN,?_⟩
      intro u hu v hv he
      subst v
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
      rcases hu with hu | hu | hu
      · subst u
        rcases hRepr a hv with ha' | ha'
        · exact hA (List.mem_cons_of_mem _ ha')
        · have hFZ : ∀ x ∈ fs, x ∈ Z := by
            intro x hx
            obtain ⟨j,_,hj⟩ := relation_left_member hr hx
            exact (Finset.mem_filter.mp hj).1
          exact Finset.disjoint_left.mp hSZ ha (hFZ a ha')
      · subst u
        rcases hRepr z hv with hz' | hz'
        · obtain ⟨j,_,hj⟩ := List.mem_flatMap.mp hz'
          simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
          rcases hj with hh | hh
          · exact hzS (hh.symm ▸ hFirst j)
          · exact hzS (hh.symm ▸ hLast j)
        · exact hzN hz'
      · subst u
        rcases hRepr b hv with hb' | hb'
        · exact hB hb'
        · obtain ⟨j,_,hj⟩ := relation_left_member hr hb'
          exact Finset.disjoint_left.mp hSZ hb (Finset.mem_filter.mp hj).1
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · simpa [AnchoredBlock,ha,hb,List.isChain_cons_cons] using And.intro haz hzb
      · exact hBlock p hp
    · intro v hv
      change v ∈ [a,z,b]++P.flatten at hv
      rcases List.mem_append.mp hv with h | h
      · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
        rcases h with rfl | rfl | rfl
        · exact Finset.mem_union_left _ ha
        · exact Finset.mem_union_right _ hzZ
        · exact Finset.mem_union_left _ hb
      · exact hMem v h
    · ext v
      change v ∈ ([a,z,b]++P.flatten).toFinset ∩ S ↔
        v ∈ (a::b::es.flatMap (fun j ↦ [O.root j,O.partner j])).toFinset
      have hh : (v ∈ P.flatten ∧ v ∈ S) ↔ v ∈ es.flatMap (fun j ↦ [O.root j,O.partner j]) := by
        rw [←List.mem_toFinset,←Finset.mem_inter,hFoot,List.mem_toFinset]
      simp only [Finset.mem_inter,List.mem_toFinset,List.mem_append,List.mem_cons,List.not_mem_nil,or_false]
      constructor
      · rintro ⟨h,hS⟩
        rcases h with (rfl | rfl | rfl) | h
        · exact Or.inl rfl
        · exact (hzS hS).elim
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (hh.mp ⟨h,hS⟩))
      · intro h
        rcases h with rfl | rfl | hv
        · exact ⟨Or.inl (Or.inl rfl),ha⟩
        · exact ⟨Or.inl (Or.inr (Or.inr rfl)),hb⟩
        · obtain ⟨h1,h2⟩ := hh.mpr hv
          exact ⟨Or.inr h1,h2⟩
    · intro x hx
      change x ∈ [a,z,b]++P.flatten at hx
      change x ∈ a::b::es.flatMap (fun j ↦ [O.root j,O.partner j]) ∨ x ∈ z::fs
      rcases List.mem_append.mp hx with h | h
      · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
        rcases h with rfl | rfl | rfl <;> simp
      · rcases hRepr x h with h | h
        · exact Or.inl (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))
        · exact Or.inr (List.mem_cons_of_mem _ h)

/-- Each chosen missing edge becomes a disjoint three-vertex
path whose two endpoints are roots and whose interior is free. -/
theorem missing_matching_word_pack (G : SimpleGraph V) [DecidableRel G.Adj]
    (S Z : Finset V) (hSZ : Disjoint S Z)
    (M : Finset (Sym2 V)) (hM : EdgeMatching Gᶜ M)
    (hIn : ∀ e ∈ M, ∀ a ∈ e, a ∈ S)
    (hPool : ∀ a ∈ S, ∀ b ∈ S, Gᶜ.Adj a b →
      M.card ≤ (Z.filter (fun z ↦ G.Adj a z ∧ G.Adj z b)).card) :
    ∃ P : List (List V), P.length=M.card ∧ P.flatten.length=3*M.card ∧
      P.flatten.Nodup ∧
      (∀ p ∈ P, AnchoredBlock G.Adj S p ∧ p.length=3) ∧
      (∀ v ∈ P.flatten, v ∈ S ∪ Z) ∧
      (P.flatten.toFinset ∩ S).card = 2*M.card := by
  obtain ⟨P,h1,h2,h3,h4,h5,h6,_⟩ := missing_matching_word_pack_exact G S Z hSZ M hM hIn hPool
  exact ⟨P,h1,h2,h3,h4,h5,h6⟩

#print axioms oriented_edges_word_nodup
#print axioms missing_matching_word_pack
end StrongCliqueWeighted
