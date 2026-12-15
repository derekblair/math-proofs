namespace ChartGates
open OppositeHexAtlas ChartRename
universe u
variable {V : Type u} [BEq V] [LawfulBEq V]
theorem initial_pent_labels (R : V→V→Prop) (hs : ∀ a b, R a b→R b a)
    (hd : DegreeAtMostThree R)
    (o a b d e c₄ c₅ l₁ l₂ l₃ r₁ r₂ r₃ : V) (rest : List (List V))
    (hr : MixedFlowerRules R
      ([o,a,c₄,c₅,b] :: [o,b,l₁,l₂,l₃,d] :: [o,e,r₁,r₂,r₃,a] :: rest)) :
    ∃ f : Nat→V,
      (∀ x∈vs PentFlower.seed, ∀ y∈vs PentFlower.seed, f x=f y→x=y) ∧
      PentFlower.seed.map (·.map f) = [[o,a,c₄,c₅,b],[o,b,l₁,l₂,l₃,d],[o,e,r₁,r₂,r₃,a]]
      ∧ f 4=c₄ ∧ f 5=c₅ := by
  let C := [o,a,c₄,c₅,b]
  let L := [o,b,l₁,l₂,l₃,d]
  let U := [o,e,r₁,r₂,r₃,a]
  have hc : C.Nodup := hr.rings C (by simp [C])
  have hl : L.Nodup := hr.rings L (by simp [L])
  have hu : U.Nodup := hr.rings U (by simp [U])
  have rules := hr.proper
  have hCL : ProperFaces C L := (List.pairwise_cons.mp rules).1 _ (by simp [L])
  have hCU : ProperFaces C U := (List.pairwise_cons.mp rules).1 _ (by simp [U])
  have hLU : ProperFaces L U :=
    (List.pairwise_cons.mp (List.pairwise_cons.mp rules).2).1 _ (by simp [U])
  have hoa : o≠a := (List.nodup_cons.mp hc).1 ∘ (fun he => by simp [he,C])
  have hob : o≠b := (List.nodup_cons.mp hc).1 ∘ (fun he => by simp [he,C])
  have hab : a≠b := (List.nodup_cons.mp (List.nodup_cons.mp hc).2).1 ∘
    (fun he => by simp [he,C])
  have hod : o≠d := (List.nodup_cons.mp hl).1 ∘ (fun he => by simp [he,L])
  have hbd : b≠d := (List.nodup_cons.mp (List.nodup_cons.mp hl).2).1 ∘
    (fun he => by simp [he,L])
  have hoe : o≠e := (List.nodup_cons.mp hu).1 ∘ (fun he => by simp [he,U])
  have hea : e≠a := (List.nodup_cons.mp (List.nodup_cons.mp hu).2).1 ∘
    (fun he => by simp [he,U])
  have commonCL : ∀ x, x∈C → x∈L → x=o∨x=b :=
    common_only C L o b (by simp [C]) (by simp [C]) (by simp [L]) (by simp [L]) hob hCL
  have commonCU : ∀ x, x∈C → x∈U → x=o∨x=a :=
    common_only C U o a (by simp [C]) (by simp [C]) (by simp [U]) (by simp [U]) hoa hCU
  have hda : d≠a := by
    intro h
    rcases commonCL d (by simp [h,C]) (by simp [L]) with hh | hh
    · exact hod hh.symm
    · exact hbd hh.symm
  have heb : e≠b := by
    intro h
    rcases commonCU e (by simp [h,C]) (by simp [U]) with hh | hh
    · exact hoe hh.symm
    · exact hea hh
  have hadj : R o a := hr.adjacency C (by simp [C]) o a (by simp [C,rawPairs])
  have hadjb : R o b := hs _ _ (hr.adjacency C (by simp [C]) b o (by simp [C,rawPairs]))
  have hadjd : R o d := hs _ _ (hr.adjacency L (by simp [L]) d o (by simp [L,rawPairs]))
  have hadje : R o e := hr.adjacency U (by simp [U]) o e (by simp [U,rawPairs])
  have hde : d=e := by
    by_cases h : d=e
    · exact h
    · have hnd : [a,b,d,e].Nodup := by
        simp [List.nodup_cons,hab,Ne.symm hda,Ne.symm hea,hbd,Ne.symm heb,h]
      have hbad := hd o [a,b,d,e] hnd (by
        intro x hx
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
        rcases hx with rfl|rfl|rfl|rfl <;> assumption)
      change 4 ≤ 3 at hbad
      omega
  have commonLU : ∀ x, x∈L → x∈U → x=o∨x=d :=
    common_only L U o d (by simp [L]) (by simp [L]) (by simp [U])
      (by simp [U,hde]) hod hLU
  let ln := [l₁,l₂,l₃,d]
  let rn := [r₁,r₂,r₃]
  have hln : ln.Nodup := (List.nodup_cons.mp (List.nodup_cons.mp hl).2).2
  have hrn : rn.Nodup :=
    (List.nodup_append.mp (show (rn++[a]).Nodup from
      (List.nodup_cons.mp (List.nodup_cons.mp hu).2).2)).1
  have inL : ∀ x∈ln, x∈L := fun x hx =>
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)
  have inU : ∀ x∈rn, x∈U := fun x hx =>
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append.mpr (.inl hx)))
  have noL0 : ∀ x∈ln, x≠o := by
    intro x hx h; subst x; exact (List.nodup_cons.mp hl).1 (List.mem_cons_of_mem _ hx)
  have noL2 : ∀ x∈ln, x≠b := by
    intro x hx h; subst x; exact (List.nodup_cons.mp (List.nodup_cons.mp hl).2).1 hx
  have noU0 : ∀ x∈rn, x≠o := by
    intro x hx h; subst x
    exact (List.nodup_cons.mp hu).1 (List.mem_cons_of_mem _ (List.mem_append.mpr (.inl hx)))
  have noU3 : ∀ x∈rn, x≠d := by
    intro x hx h
    rw [hde] at h
    subst x
    exact (List.nodup_cons.mp (List.nodup_cons.mp hu).2).1 (List.mem_append.mpr (.inl hx))
  have noU1 : ∀ x∈rn, x≠a := by
    intro x hx h
    have hh := (List.nodup_append.mp (show (rn++[a]).Nodup from
      (List.nodup_cons.mp (List.nodup_cons.mp hu).2).2)).2.2
    exact hh x hx a (by simp) h
  have hCLn : (C++ln).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨hc,hln,?_⟩
    intro x hx y hy h
    subst x
    rcases commonCL y hx (inL y hy) with hh | hh
    · exact noL0 y hy hh
    · exact noL2 y hy hh
  have hall : ((C++ln)++rn).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨hCLn,hrn,?_⟩
    intro x hx y hy he
    subst x
    rcases List.mem_append.mp hx with hx | hx
    · rcases commonCU y hx (inU y hy) with hh | hh
      · exact noU0 y hy hh
      · exact noU1 y hy hh
    · rcases commonLU y (inL y hx) (inU y hy) with hh | hh
      · exact noU0 y hy hh
      · exact noU3 y hy hh
  let T := [o,a,b,d,c₄,c₅,l₁,l₂,l₃,r₁,r₂,r₃]
  have p₁ : C.Perm [o,a,b,c₄,c₅] :=
    (List.perm_append_singleton b [c₄,c₅]).cons a |>.cons o
  have pm : ((C++ln)++rn).Perm T := by
    have hA := (p₁.append_right ln).append_right rn
    apply hA.trans
    exact ((List.perm_append_singleton d [c₄,c₅,l₁,l₂,l₃]).append_right
      [r₁,r₂,r₃]).cons b |>.cons a |>.cons o
  have hnT := pm.nodup hall
  let f : Nat→V := fun i => T.getD (if i<6 then i else i-1) o
  have bound : ∀ x∈vs PentFlower.seed, x<13 ∧ x≠6 := by
    intro x hx
    have h := (mem_dedup _ _).mp hx
    change x ∈ [0,1,4,5,2,0,2,7,8,9,3,0,3,10,11,12,1] at h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    omega
  refine ⟨f,?_,?_,rfl,rfl⟩
  · intro x hx y hy he
    obtain ⟨hxB,hx6⟩ := bound x hx
    obtain ⟨hyB,hy6⟩ := bound y hy
    have hEq := getD_inj_bounded T o hnT (if x<6 then x else x-1)
      (if y<6 then y else y-1) (by change _<12; split <;> omega)
      (by change _<12; split <;> omega) he
    split at hEq <;> split at hEq <;> omega
  · change [C,L,[o,d,r₁,r₂,r₃,a]] = [C,L,U]
    rw [hde]


#print axioms initial_pent_labels
end ChartGates
