open scoped BigOperators
namespace PentagonSideBudget
variable {I : Type*} [Fintype I]

theorem selected_slot_card (len : I→Nat) (P : I→Prop) [DecidablePred P] :
    ((Finset.univ : Finset (Σ i,Fin (len i))).filter fun x => P x.1).card =
      ∑ i ∈ Finset.univ.filter P, len i := by
  classical
  let e : {s : Σ i,Fin (len i) // P s.1} ≃ Σ i : {i // P i}, Fin (len i.1) := {
    toFun := fun x => ⟨⟨x.val.1,x.property⟩,x.val.2⟩
    invFun := fun x => ⟨⟨x.1.val,x.2⟩,x.1.property⟩
    left_inv := by rintro ⟨⟨i,k⟩,h⟩; rfl
    right_inv := by rintro ⟨⟨i,h⟩,k⟩; rfl }
  have := Fintype.card_congr e
  rw [Fintype.card_subtype,Fintype.card_sigma] at this
  simp only [Fintype.card_fin] at this
  rw [this,← Finset.sum_subtype_eq_sum_filter]
  have hs : Finset.subtype P (Finset.univ : Finset I) = Finset.univ := by
    ext x
    simp
  rw [hs]

theorem four_classes (kind : I→Fin 4) (f : I→Nat) :
    (∑ i, f i) =
    (∑ i ∈ Finset.univ.filter (fun i=>kind i=0), f i) +
    (∑ i ∈ Finset.univ.filter (fun i=>kind i=1), f i) +
    (∑ i ∈ Finset.univ.filter (fun i=>kind i=2), f i) +
    (∑ i ∈ Finset.univ.filter (fun i=>kind i=3), f i) := by
  have sum := (Finset.sum_fiberwise_of_maps_to
    (s := (Finset.univ : Finset I)) (t := (Finset.univ : Finset (Fin 4)))
    (g := kind) (by intro i _; simp) f).symm
  simpa only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero,add_assoc] using sum

theorem three_nonzero_classes (kind : I→Fin 4) (f : I→Nat) :
    (∑ i ∈ Finset.univ.filter (fun i=>kind i≠0), f i) =
    (∑ i ∈ Finset.univ.filter (fun i=>kind i=1), f i) +
    (∑ i ∈ Finset.univ.filter (fun i=>kind i=2), f i) +
    (∑ i ∈ Finset.univ.filter (fun i=>kind i=3), f i) := by
  have h₁ := four_classes kind f
  have h₂ := Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
    (p := fun i=>kind i=0) f
  have h₃ : (∑ i ∈ Finset.univ.filter (fun i=>kind i=0), f i) +
      (∑ i ∈ Finset.univ.filter (fun i=>kind i≠0), f i) = (∑ i, f i) := h₂
  rw [h₁] at h₃
  simp only [add_assoc] at h₃
  have h₄ := Nat.add_left_cancel h₃
  simpa only [add_assoc] using h₄

#print axioms selected_slot_card
#print axioms four_classes
#print axioms three_nonzero_classes
end PentagonSideBudget

namespace PentagonSideBudget
variable {I : Type*} [Fintype I]

theorem four_class_boundary (len : I→Nat) (kind : I→Fin 4)
    (h₀ : ∀ i, kind i=0→len i=6) (h₁ : ∀ i, kind i=1→len i=5)
    (h₂ : ∀ i, kind i=2→len i=5) (h₃ : ∀ i, kind i=3→7≤len i) :
    let h := (Finset.univ.filter (fun i=>kind i=0)).card
    let c := (Finset.univ.filter (fun i=>kind i=1)).card
    let d := (Finset.univ.filter (fun i=>kind i=2)).card
    let l := (Finset.univ.filter (fun i=>kind i=3)).card
    let B := ((Finset.univ : Finset (Σ i,Fin (len i))).filter
      (fun s=>kind s.1≠0)).card
    Fintype.card I=h+c+d+l ∧
      (∑ i,len i)=6*h+B ∧ ∃ e : Nat, B=5*(c+d)+6*l+e ∧ l≤e := by
  classical
  dsimp only
  let H := Finset.univ.filter (fun i=>kind i=0)
  let C := Finset.univ.filter (fun i=>kind i=1)
  let D := Finset.univ.filter (fun i=>kind i=2)
  let L := Finset.univ.filter (fun i=>kind i=3)
  let E := ∑ i∈L,(len i-6)
  let M := (Finset.univ : Finset (Σ i,Fin (len i))).filter (fun s=>kind s.1≠0)
  change Fintype.card I=H.card+C.card+D.card+L.card ∧
      (∑ i,len i)=6*H.card+M.card ∧
      ∃ e : Nat, M.card=5*(C.card+D.card)+6*L.card+e ∧ L.card≤e
  have counts : Fintype.card I=H.card+C.card+D.card+L.card := by
    simpa [H,C,D,L] using four_classes kind (fun _=>1)
  have A : (∑ i∈H,len i)=H.card*6 := by
    apply Finset.sum_const_nat
    intro i hi
    exact h₀ i (Finset.mem_filter.mp hi).2
  have B : (∑ i∈C,len i)=C.card*5 := by
    apply Finset.sum_const_nat
    intro i hi
    exact h₁ i (Finset.mem_filter.mp hi).2
  have K : (∑ i∈D,len i)=D.card*5 := by
    apply Finset.sum_const_nat
    intro i hi
    exact h₂ i (Finset.mem_filter.mp hi).2
  have J : (∑ i∈L,len i)=L.card*6+E := by
    have S : (∑ i∈L,len i) = ∑ i∈L,(6+(len i-6)) := by
      apply Finset.sum_congr rfl
      intro i hi
      have z := h₃ i (Finset.mem_filter.mp hi).2
      omega
    simpa [Finset.sum_add_distrib,E] using S
  have lo : L.card≤E := by
    rw [Finset.card_eq_sum_ones]
    change (∑ i∈L, (1 : Nat))≤∑ i∈L,(len i-6)
    apply Finset.sum_le_sum
    intro i hi
    have z := h₃ i (Finset.mem_filter.mp hi).2
    omega
  have all : (∑ i,len i)=(∑ i∈H,len i)+(∑ i∈C,len i)+(∑ i∈D,len i)+(∑ i∈L,len i) :=
    four_classes kind len
  have outside : M.card=(∑ i∈C,len i)+(∑ i∈D,len i)+(∑ i∈L,len i) :=
    (selected_slot_card len (fun i=>kind i≠0)).trans (three_nonzero_classes kind len)
  refine ⟨counts,?_,E,?_,lo⟩ <;> omega

#print axioms four_class_boundary
end PentagonSideBudget


namespace ChartGates
open EGCellCounts
universe u v
variable {V : Type u} {I : Type v} [BEq V] [LawfulBEq V]

theorem tag_three_long (r : I→List V) (mate : Slot r→Slot r)
    (lo : ∀ i,5≤(r i).length) (i : I) (h : pentTag r mate i=3) :
    7≤(r i).length := by
  have e₀ : (r i).length≠6 := fun e => (by decide : (3 : Fin 4)≠0)
    (h.symm.trans ((tag_hex r mate i).mpr e))
  have e₁ : (r i).length≠5 := by
    intro e
    by_cases w : ∀ k : Fin (r i).length, (r (mate ⟨i,k⟩).1).length=6
    · exact (by decide : (3 : Fin 4)≠1) (h.symm.trans ((tag_clean r mate i).mpr ⟨e,w⟩))
    · exact (by decide : (3 : Fin 4)≠2) (h.symm.trans ((tag_dirty r mate i).mpr ⟨e,w⟩))
  have e := lo i
  omega

theorem quantitative_weighted_map_core [Fintype I] [DecidableEq I] (r : I→List V)
    (mate : Slot r→Slot r) (lo : ∀ i,5≤(r i).length)
    (n chi : Int)
    (incidence : (∑ i, ((r i).length : Int))=3*n)
    (eu : 2*(Fintype.card I : Int)=n+2*chi)
    (budget : 2*(Finset.univ.filter (fun i => pentTag r mate i=0)).card +
      5*(Finset.univ.filter (fun i => pentTag r mate i=1)).card +
      2*(Finset.univ.filter (fun i => pentTag r mate i=2)).card ≤
        ((Finset.univ : Finset (Slot r)).filter (fun s => pentTag r mate s.1≠0)).card) :
    n≤56*max 0 (-chi) +
        11*((Finset.univ.filter (fun i=>pentTag r mate i=1)).card : Int) +
        14*((Finset.univ.filter (fun i=>pentTag r mate i=2)).card : Int) := by
  classical
  let tags := pentTag r mate
  obtain ⟨f,b,e,be,m⟩ := PentagonSideBudget.four_class_boundary
    (fun i=>(r i).length) tags
    (fun i h=>(tag_hex r mate i).mp h)
    (fun i h=>((tag_clean r mate i).mp h).1)
    (fun i h=>((tag_dirty r mate i).mp h).1)
    (tag_three_long r mate lo)
  let H := (Finset.univ.filter (fun i=>tags i=0)).card
  let C := (Finset.univ.filter (fun i=>tags i=1)).card
  let D := (Finset.univ.filter (fun i=>tags i=2)).card
  let L := (Finset.univ.filter (fun i=>tags i=3)).card
  let B := ((Finset.univ : Finset (Slot r)).filter (fun s=>tags s.1≠0)).card
  change Fintype.card I=H+C+D+L at f
  change (∑ i,(r i).length)=6*H+B at b
  change B=5*(C+D)+6*L+e at be
  change L≤e at m
  change 2*H+5*C+2*D≤B at budget
  change n≤56*max 0 (-chi)+11*(C : Int)+14*(D : Int)
  have f' : (Fintype.card I : Int)=H+C+D+L := by exact_mod_cast f
  have b' : (∑ i,((r i).length : Int))=6*H+B := by exact_mod_cast b
  have be' : (B : Int)=5*((C : Int)+D)+6*L+e := by exact_mod_cast be
  have m' : (L : Int)≤e := by exact_mod_cast m
  have budget' : 2*(H : Int)+5*C+2*D≤B := by exact_mod_cast budget
  exact (PentagonSideBudget.girth_five_euler n chi H C D L e B
    (by omega) (by omega) be' m' (Int.natCast_nonneg C) budget').1

#print axioms quantitative_weighted_map_core
end ChartGates


namespace ChartGates
open EGCellCounts
universe u v
variable {V : Type u} {I : Type v} [BEq V] [LawfulBEq V]

theorem dyadic_of_girth_five_proper_short_lists [Fintype V] [Fintype I]
    (G : SimpleGraph V) [DecidableRel G.Adj] (r : I→List V)
    (adj : ∀ i a b, (a,b)∈rawPairs (r i)→G.Adj a b)
    (cube : ∀ v,G.degree v=3)
    (two : letI := Classical.decEq V; ∀ e : G.edgeSet,
      Fintype.card {s : Slot r // slotEdge G r adj s=e}=2)
    (nb : ∀ x,vertex r ((step r).symm x) ≠ vertex r (step r x))
    (lower : ∀ i,5 ≤ (r i).length)
    (simple : ∀ i,(r i).length=5∨(r i).length=6 → (r i).Nodup)
    (proper : ∀ i j, i≠j → ((r i).length=5∨(r i).length=6) →
      ((r j).length=5∨(r j).length=6) → ProperFaces (r i) (r j))
    (large : 56*max 0 (-eulerCharacteristic G r) +
      14*((Finset.univ.filter (fun i=>(r i).length=5)).card : Int) < (Fintype.card V : Int)) :
    ∃ u,∃ c : G.Walk u u,c.IsCycle ∧ (c.length=4∨c.length=8∨c.length=16) := by
  classical
  by_contra no
  have lo₂ (i) : 2≤(r i).length := le_trans (by decide) (lower i)
  have disk : HexIncidence G.Adj r := {
    simple := fun i h=>simple i (.inr h)
    oppositeSide := fun i a b h t=>alternate_hex_from_two_sides G r adj two i a b h (simple i (.inr h)) t
    proper := fun i j ne h₁ h₂=>proper i j ne (.inr h₁) (.inr h₂)
    diskWedges := fun ids hn _=>disk_wedges_from_two_edge_sides G r adj cube two nb lo₂ ids hn
    sideMultiplicity := fun ids hn _=>selected_edge_multiplicity G r adj two ids hn
    adjacency := adj }
  have exactly : ∀ s,∃ t,(t≠s ∧ samePhysicalSide r s t) ∧
      ∀ q,(q≠s ∧ samePhysicalSide r s q)→q=t := by
    intro s
    obtain ⟨t,⟨hne,he⟩,uniq⟩ := other_of_two (slotEdge G r adj) two s
    exact ⟨t,⟨hne,(physical_iff_slotEdge G r adj s t).mpr he⟩,
      fun q hq=>uniq q ⟨hq.1,(physical_iff_slotEdge G r adj s q).mp hq.2⟩⟩
  obtain ⟨m,mi,hp⟩ := HexDensity.involution_of_two_sides (samePhysicalSide r)
    (physicalSide_symm r) exactly
  have rules := actual_short_mixed_rules G r adj cube two nb lo₂ simple proper
  have bd := weighted_pentagon_no_callback G (degree_three_chart G cube) r disk m mi
    (fun s=>(hp s).1) (fun s=>(hp s).2) adj rules proper lower no
  obtain ⟨incc,eu⟩ := cubic_identities G r adj two cube
  have quant := quantitative_weighted_map_core r m lower (Fintype.card V : Int)
    (eulerCharacteristic G r) incc eu bd
  let clean := Finset.univ.filter (fun i=>pentTag r m i=1)
  let dirty := Finset.univ.filter (fun i=>pentTag r m i=2)
  let pents := Finset.univ.filter (fun i=>(r i).length=5)
  have disj : Disjoint clean dirty := by
    apply Finset.disjoint_left.mpr
    intro i hc hd
    have e₁ := (Finset.mem_filter.mp hc).2
    have e₂ := (Finset.mem_filter.mp hd).2
    exact (by decide : (1 : Fin 4)≠2) (e₁.symm.trans e₂)
  have included : clean∪dirty ⊆ pents := by
    intro i h
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    rcases Finset.mem_union.mp h with a|b
    · exact ((tag_clean r m i).mp (Finset.mem_filter.mp a).2).1
    · exact ((tag_dirty r m i).mp (Finset.mem_filter.mp b).2).1
  have cap := Finset.card_le_card included
  rw [Finset.card_union_of_disjoint disj] at cap
  have cap' : (clean.card : Int)+dirty.card≤pents.card := by exact_mod_cast cap
  change 56*max 0 (-eulerCharacteristic G r)+14*(pents.card : Int)<(Fintype.card V : Int) at large
  change (Fintype.card V : Int)≤56*max 0 (-eulerCharacteristic G r)+11*(clean.card : Int)+
    14*(dirty.card : Int) at quant
  omega

#print axioms dyadic_of_girth_five_proper_short_lists
end ChartGates

namespace OppositeHexAtlas
namespace Short53
def slots (m i : Nat) : List Nat := List.range m ++ [m+i]

def faces (m : Nat) : Nat → List Face
  | 0 => [[]]
  | n+1 => (faces m n).flatMap fun p => (slots m n).map (fun a => p++[a])

theorem mem_faces (m n : Nat) (q : Fin n→Nat) (h : ∀ i, q i∈slots m i.val) :
    List.ofFn q ∈ faces m n := by
  induction n with
  | zero => simp [faces]
  | succ n ih =>
    rw [List.ofFn_succ_last]
    exact List.mem_flatMap.mpr ⟨_,ih (q ∘ Fin.castSucc) (fun i => h i.castSucc),
      List.mem_map.mpr ⟨q (Fin.last n),h (Fin.last n),rfl⟩⟩

def gate (m : Nat) (q : Face) : Bool :=
  let F := [List.range m,q]
  distinct q && distinct (F.flatMap fwed) &&
    (vs F).all (fun a => (neighbors (es F) a).length ≤ 3)

def cutoffs := [3,4,8]
def search (F : Chart) : Option Face :=
  cutoffs.findSome? fun n =>
    (vs F).findSome? fun root => searchAux (es F) root (n-1) root [root]
def witness (F : Chart) (p : Face) : Bool :=
  cutoffs.contains p.length && distinct p && (fed p).all (fun e => (es F).contains e)
def closes (F : Chart) : Bool :=
  match search F with
  | none => false
  | some p => witness F p

def badRows (m n : Nat) := (faces m n).filter fun q => gate m q && !properPair (List.range m) q
def closed (m n : Nat) : Bool :=
  (badRows m n).all (fun q => closes [List.range m,q])
set_option maxRecDepth 100000 in
theorem checked :
    closed 5 5 = true ∧ closed 5 6 = true ∧ closed 6 5 = true ∧ closed 6 6 = true := by
  native_decide

theorem numeric (m n : Nat) (hm : m=5 ∨ m=6) (hn : n=5 ∨ n=6)
    (q : Face) (hq : q∈faces m n) (hg : gate m q = true) :
    properPair (List.range m) q = true ∨
    ∃ p, p.length∈cutoffs ∧ p.Nodup ∧ (∀ e∈fed p, e∈es [List.range m,q]) := by
  have check : closed m n = true := by
    rcases hm with rfl|rfl
    · rcases hn with rfl|rfl
      · exact checked.1
      · exact checked.2.1
    · rcases hn with rfl|rfl
      · exact checked.2.2.1
      · exact checked.2.2.2
  cases hp : properPair (List.range m) q
  · right
    have hmem : q∈badRows m n := List.mem_filter.mpr ⟨hq, by simp [hp,hg]⟩
    have hc := List.all_eq_true.mp check q hmem
    unfold closes at hc
    cases hx : search [List.range m,q] with
    | none => simp [hx] at hc
    | some p =>
      simp only [hx,witness,Bool.and_eq_true,List.contains_iff_mem] at hc
      exact ⟨p,hc.1.1,distinct_reflect _ hc.1.2,
        fun e he => List.contains_iff_mem.mp (List.all_eq_true.mp hc.2 e he)⟩
  · exact .inl rfl
#print axioms numeric
end Short53
end OppositeHexAtlas

namespace ChartGates
open OppositeHexAtlas ChartRename
universe u
variable {V : Type u} [BEq V] [LawfulBEq V]
theorem short_pair_proper_or_short (G : SimpleGraph V) (hd : DegreeAtMostThree G.Adj)
    (r s : List V) (lr : r.length=5 ∨ r.length=6) (ls : s.length=5 ∨ s.length=6) (hrn : r.Nodup) (hsn : s.Nodup)
    (wedges : ([r,s].flatMap rawWedges).Pairwise (fun a b => ¬WedgeConflict a b))
    (edges : ∀ p∈[r,s], ∀ a b, (a,b)∈rawPairs p → G.Adj a b) :
    ProperFaces r s ∨ ∃ u, ∃ w : G.Walk u u, w.IsCycle ∧ (w.length=3 ∨ w.length=4 ∨ w.length=8) := by
  classical
  let m := r.length
  let n := s.length
  have rne : r ≠ [] := by intro h; simp [h] at lr
  have sne : s ≠ [] := by intro h; simp [h] at ls
  let a := r.head rne
  let b := s.head sne
  let old := List.range m
  let u : Nat→V := fun i => r.getD i a
  let v : Fin n→V := fun i => s.getD i.val b
  let codes : Fin n→Nat := code old u v m
  let q : Face := List.ofFn codes
  let g := extend u v m
  let F : Chart := [old,q]
  have hOld : ∀ x∈old, x<m := by intro x hx; exact List.mem_range.mp hx
  have hU : ∀ x∈old, ∀ y∈old, u x = u y → x=y := by
    intro x hx y hy h
    exact getD_inj_bounded r a hrn x y (hOld x hx) (hOld y hy) h
  have hV : ∀ i j, v i=v j → i=j := by
    intro i j h
    exact Fin.ext (getD_inj_bounded s b hsn i.val j.val i.isLt j.isLt h)
  have hq : q∈Short53.faces m n := by
    apply Short53.mem_faces
    intro i
    rcases code_admits old u v m i with ⟨ho,_⟩ | ⟨he,_⟩
    · exact List.mem_append_left _ ho
    · exact List.mem_append_right old (List.mem_singleton.mpr he)
  have hri : old.map g = r := by
    calc
      _ = old.map u := List.map_congr_left (fun x hx => extend_old old u v m hOld x hx)
      _ = _ := by
        apply List.ext_getElem
        · simp [old,m]
        · intro k hk hk'
          simp only [old,u,List.getElem_map,List.getElem_range,List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem hk',Option.getD_some]
  have ec (i : Fin n) : g (codes i) = v i := extend_code old u v m hOld i
  have hqi : q.map g = s := by
    apply List.ext_getElem
    · simp [q,n]
    · intro k hk hk'
      rw [List.getElem_map]
      have kk : k < (List.ofFn codes).length := by simpa [n] using hk'
      change g ((List.ofFn codes)[k]'kk) = s[k]
      rw [List.getElem_ofFn,ec]
      simp only [v,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hk',Option.getD_some]
  have hFi : F.map (·.map g) = [r,s] := by simp [F,hri,hqi]
  have used : ∀ x∈F.flatten, Used old u v m x := by
    intro x hx
    change x∈old ++ (q ++ []) at hx
    rcases List.mem_append.mp hx with ho|hn
    · exact .inl ho
    simp only [List.append_nil,q,List.mem_ofFn] at hn
    exact .inr hn
  have hi : ∀ x∈F.flatten, ∀ y∈F.flatten, g x=g y → x=y := by
    intro x hx y hy
    exact extend_inj old u v m hOld hU hV x y (used x hx) (used y hy)
  have hge := loose_edges_preserved F g G.Adj (fun _ _ h => G.symm h) (hFi.symm ▸ edges)
  have hgate : Short53.gate m q = true := by
    have hqn : q.Nodup := nodup_of_map_init g q (hqi.symm ▸ hsn)
    change (distinct q && distinct (F.flatMap fwed) &&
      (vs F).all (fun a => (neighbors (es F) a).length ≤ 3)) = true
    rw [nodup_distinct _ hqn,wedges_reflect F g (hFi.symm ▸ wedges),
      degree_reflect F g G.Adj hd hi hge]
    rfl
  rcases Short53.numeric m n lr ls q hq hgate with hp | ⟨p,hp,pn,pe⟩
  · left
    have hh := numeric_proper_transfers g old q
      (fun x hx y hy => hi x (by simp [F,hx]) y (by simp [F,hy])) hp
    rwa [hri,hqi] at hh
  · right
    have pl : 3≤p.length := by simp [Short53.cutoffs] at hp; omega
    have lengths : p.length=3 ∨ p.length=4 ∨ p.length=8 := by
      simpa [Short53.cutoffs] using hp
    obtain ⟨x,w,hw,hl⟩ := short_literal_to_walk G F p pl pn pe g
      (by
        intro x hx y hy hh
        obtain ⟨x',hxe⟩ := hx
        obtain ⟨y',hye⟩ := hy
        exact hi x (edge_left_mem_flat F x x' hxe) y (edge_left_mem_flat F y y' hye) hh) hge
    exact ⟨x,w,hw,by simpa [hl] using lengths⟩

#print axioms short_pair_proper_or_short
end ChartGates


namespace ChartGates
open EGCellCounts
universe u v
variable {V : Type u} {I : Type v} [BEq V] [LawfulBEq V]

theorem actual_short_pairs_proper [Fintype V] [Fintype I]
    (G : SimpleGraph V) [DecidableRel G.Adj] (r : I→List V)
    (adj : ∀ i a b, (a,b)∈rawPairs (r i)→G.Adj a b)
    (cube : ∀ v,G.degree v=3)
    (two : letI := Classical.decEq V; ∀ e : G.edgeSet,
      Fintype.card {s : Slot r // slotEdge G r adj s=e}=2)
    (nb : ∀ x,vertex r ((step r).symm x) ≠ vertex r (step r x))
    (lo : ∀ i,2≤(r i).length)
    (simple : ∀ i,(r i).length=5∨(r i).length=6 → (r i).Nodup)
    (girth : ∀ u (c : G.Walk u u), c.IsCycle → 5≤c.length)
    (no8 : ∀ u (c : G.Walk u u), c.IsCycle → c.length≠8) :
    ∀ i j, i≠j → ((r i).length=5∨(r i).length=6) →
      ((r j).length=5∨(r j).length=6) → ProperFaces (r i) (r j) := by
  intro i j ne ih jh
  have w := disk_wedges_from_two_edge_sides G r adj cube two nb lo [i,j] (by simp [ne])
  have edge : ∀ p∈[r i,r j], ∀ a b, (a,b)∈rawPairs p→G.Adj a b := by
    intro p p_in a b z
    simp only [List.mem_cons,List.not_mem_nil,or_false] at p_in
    rcases p_in with rfl|rfl
    · exact adj i a b z
    · exact adj j a b z
  refine (short_pair_proper_or_short G (degree_three_chart G cube) (r i) (r j)
    ih jh (simple i ih) (simple j jh) w edge).resolve_right ?_
  rintro ⟨u,c,hc,l|l|l⟩
  · have t := girth u c hc; omega
  · have t := girth u c hc; omega
  · exact no8 u c hc l
#print axioms actual_short_pairs_proper
end ChartGates
