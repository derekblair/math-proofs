

namespace EGCellCounts
universe u v
variable {V : Type u} {I : Type v} [BEq V] [LawfulBEq V]
theorem hept_short_forward :
    ∀ x y : Fin 7, x≠y →
      (y=cyclicStep x ∨ y=cyclicStep (cyclicStep x) ∨ y=cyclicStep (cyclicStep (cyclicStep x))) ∨
      (x=cyclicStep y ∨ x=cyclicStep (cyclicStep y) ∨ x=cyclicStep (cyclicStep (cyclicStep y))) := by
  decide

theorem hept_get_inj_of_local (n : Nat) (h : n=7) (z : Fin n→V)
    (h1 : ∀ x, z x≠z (cyclicStep x))
    (h2 : ∀ x, z x≠z (cyclicStep (cyclicStep x)))
    (h3 : ∀ x, z x≠z (cyclicStep (cyclicStep (cyclicStep x)))) :
    Function.Injective z := by
  subst n
  intro x y hz
  by_contra hne
  rcases hept_short_forward x y hne with h|h
  · rcases h with rfl|rfl|rfl
    · exact h1 x hz
    · exact h2 x hz
    · exact h3 x hz
  · rcases h with rfl|rfl|rfl
    · exact h1 y hz.symm
    · exact h2 y hz.symm
    · exact h3 y hz.symm

theorem hept_nodup_from_girth (G : SimpleGraph V) (r : I→List V)
    (adj : ∀ i a b, (a,b)∈pairs (r i) → G.Adj a b)
    (nb : ∀ x, vertex r ((step r).symm x) ≠ vertex r (step r x))
    (girth : ∀ u (w : G.Walk u u), w.IsCycle → 5 ≤ w.length)
    (i : I) (hi : (r i).length=7) : (r i).Nodup := by
  have ge (s : Slot r) : G.Adj (vertex r s) (vertex r (step r s)) := by
    apply adj s.1
    exact List.mem_of_getElem? ((slotPair_optional r s).trans
      (congrArg some (slotPair_vertices r s)))
  apply List.nodup_iff_injective_get.mpr
  apply hept_get_inj_of_local (r i).length hi
  · intro j
    exact (ge ⟨i,j⟩).ne
  · intro j
    simpa only [Equiv.symm_apply_apply] using nb (step r ⟨i,j⟩)
  · intro j he
    let s : Slot r := ⟨i,j⟩
    have ha := ge s
    have hb := ge (step r s)
    have hc := ge (step r (step r s))
    change vertex r s = vertex r (step r (step r (step r s))) at he
    rw [← he] at hc
    let q := SimpleGraph.Walk.cons hb (.cons hc .nil)
    have cycle : (SimpleGraph.Walk.cons ha q).IsCycle := by
      apply OppositeHexAtlas.simple_close_cons G ha q
      · rfl
      · simp [q,SimpleGraph.Walk.support,ha.ne,Ne.symm ha.ne,hb.ne,hc.ne]
      · exact Ne.symm hc.ne
    have lg := girth _ _ cycle
    change 5≤3 at lg
    omega


theorem oct_short_forward :
    ∀ x y : Fin 8, x≠y →
    (y=cyclicStep x ∨ y=cyclicStep (cyclicStep x) ∨ y=cyclicStep (cyclicStep (cyclicStep x)) ∨
      y=cyclicStep (cyclicStep (cyclicStep (cyclicStep x)))) ∨
    (x=cyclicStep y ∨ x=cyclicStep (cyclicStep y) ∨ x=cyclicStep (cyclicStep (cyclicStep y)) ∨
      x=cyclicStep (cyclicStep (cyclicStep (cyclicStep y)))) := by decide

theorem oct_get_inj_of_local (n : Nat) (h : n=8) (z : Fin n→V)
    (h1 : ∀ x, z x≠z (cyclicStep x))
    (h2 : ∀ x, z x≠z (cyclicStep (cyclicStep x)))
    (h3 : ∀ x, z x≠z (cyclicStep (cyclicStep (cyclicStep x))))
    (h4 : ∀ x, z x≠z (cyclicStep (cyclicStep (cyclicStep (cyclicStep x))))) :
    Function.Injective z := by
  subst n
  intro x y hz
  by_contra hne
  rcases oct_short_forward x y hne with (rfl|rfl|rfl|rfl)|(rfl|rfl|rfl|rfl)
  · exact h1 x hz
  · exact h2 x hz
  · exact h3 x hz
  · exact h4 x hz
  · exact h1 y hz.symm
  · exact h2 y hz.symm
  · exact h3 y hz.symm
  · exact h4 y hz.symm

theorem oct_nodup_from_girth (G : SimpleGraph V) (r : I→List V)
    (adj : ∀ i a b, (a,b)∈pairs (r i) → G.Adj a b)
    (nb : ∀ x, vertex r ((step r).symm x) ≠ vertex r (step r x))
    (girth : ∀ u (w : G.Walk u u), w.IsCycle → 5 ≤ w.length)
    (i : I) (hi : (r i).length=8) : (r i).Nodup := by
  have ge (s : Slot r) : G.Adj (vertex r s) (vertex r (step r s)) := by
    apply adj s.1
    exact List.mem_of_getElem? ((slotPair_optional r s).trans
      (congrArg some (slotPair_vertices r s)))
  have nb₂ (s : Slot r) : vertex r s≠vertex r (step r (step r s)) := by
    simpa only [Equiv.symm_apply_apply] using nb (step r s)
  have nb₃ (s : Slot r) : vertex r s≠vertex r (step r (step r (step r s))) := by
    intro he
    have ha := ge s
    have hb := ge (step r s)
    have hc := ge (step r (step r s))
    rw [← he] at hc
    let q := SimpleGraph.Walk.cons hb (.cons hc .nil)
    have cycle : (SimpleGraph.Walk.cons ha q).IsCycle := by
      apply OppositeHexAtlas.simple_close_cons G ha q
      · rfl
      · simp [q,SimpleGraph.Walk.support,ha.ne,Ne.symm ha.ne,hb.ne,hc.ne]
      · exact Ne.symm hc.ne
    have lg := girth _ _ cycle
    change 5≤3 at lg
    omega
  apply List.nodup_iff_injective_get.mpr
  apply oct_get_inj_of_local (r i).length hi
  · intro j
    exact (ge ⟨i,j⟩).ne
  · intro j
    exact nb₂ ⟨i,j⟩
  · intro j
    exact nb₃ ⟨i,j⟩
  · intro j he
    let s : Slot r := ⟨i,j⟩
    have ha := ge s
    have hb := ge (step r s)
    have hc := ge (step r (step r s))
    have hd := ge (step r (step r (step r s)))
    change vertex r s = vertex r (step r (step r (step r (step r s)))) at he
    rw [←he] at hd
    let q := SimpleGraph.Walk.cons hb (.cons hc (.cons hd .nil))
    have cycle : (SimpleGraph.Walk.cons ha q).IsCycle := by
      apply OppositeHexAtlas.simple_close_cons G ha q
      · rfl
      · simp [q,SimpleGraph.Walk.support,hb.ne,hc.ne,hd.ne,Ne.symm ha.ne,
            nb₂ (step r s),Ne.symm (nb₂ s)]
      · exact nb₂ s
    have lg := girth _ _ cycle
    change 5≤4 at lg
    omega
#print axioms hept_nodup_from_girth
#print axioms oct_nodup_from_girth
end EGCellCounts


namespace OppositeHexAtlas.Short53
set_option maxRecDepth 100000 in
theorem checked57 : closed 5 7 = true := by native_decide
theorem numeric_57
    (q : Face) (hq : q∈faces 5 7) (hg : gate 5 q = true) :
    properPair (List.range 5) q = true ∨
    ∃ p, p.length∈cutoffs ∧ p.Nodup ∧ (∀ e∈fed p, e∈es [List.range 5,q]) := by
  have check := checked57
  cases hp : properPair (List.range 5) q
  · right
    have hmem : q∈badRows 5 7 := List.mem_filter.mpr ⟨hq, by simp [hp,hg]⟩
    have hc := List.all_eq_true.mp check q hmem
    unfold closes at hc
    cases hx : search [List.range 5,q] with
    | none => simp [hx] at hc
    | some p =>
      simp only [hx,witness,Bool.and_eq_true,List.contains_iff_mem] at hc
      exact ⟨p,hc.1.1,distinct_reflect _ hc.1.2,
        fun e he => List.contains_iff_mem.mp (List.all_eq_true.mp hc.2 e he)⟩
  · exact .inl rfl

#print axioms numeric_57
end OppositeHexAtlas.Short53
namespace ChartGates
open OppositeHexAtlas ChartRename
universe u
variable {V : Type u} [BEq V] [LawfulBEq V]
theorem pent_hept_proper_or_short (G : SimpleGraph V) (hd : DegreeAtMostThree G.Adj)
    (r s : List V) (lr : r.length=5) (ls : s.length=7) (hrn : r.Nodup) (hsn : s.Nodup)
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
  have mm : m=5 := lr
  have nn : n=7 := ls
  rw [mm,nn] at hq
  rw [mm] at hgate
  rcases Short53.numeric_57 q hq hgate with hp | ⟨p,hp,pn,pe⟩
  · left
    have re : properPair old q=true := by simpa [old,mm] using hp
    have hh := numeric_proper_transfers g old q
      (fun x hx y hy => hi x (by simp [F,hx]) y (by simp [F,hy])) re
    rwa [hri,hqi] at hh
  · right
    have pl : 3≤p.length := by simp [Short53.cutoffs] at hp; omega
    have lengths : p.length=3 ∨ p.length=4 ∨ p.length=8 := by
      simpa [Short53.cutoffs] using hp
    have ee : ∀ e∈fed p,e∈es F := by simpa [F,old,mm] using pe
    obtain ⟨x,w,hw,hl⟩ := short_literal_to_walk G F p pl pn ee g
      (by
        intro x hx y hy hh
        obtain ⟨x',hxe⟩ := hx
        obtain ⟨y',hye⟩ := hy
        exact hi x (edge_left_mem_flat F x x' hxe) y (edge_left_mem_flat F y y' hye) hh) hge
    exact ⟨x,w,hw,by simpa [hl] using lengths⟩

#print axioms pent_hept_proper_or_short
end ChartGates



namespace OppositeHexAtlas
namespace HeptSplice

def chart : Chart :=
  [[0,1,2,3,4,5,6],[0,7,8,9,1],[2,10,11,12,3],[4,13,14,15,5]]
def outer : Face :=
  [0,7,8,9,1,2,10,11,12,3,4,13,14,15,5,6]
theorem verified : witnessOK chart outer=true := by decide
theorem outer_length : outer.length=16 := rfl
theorem actual_C16 {V : Type*} (G : SimpleGraph V) (f : Nat→V)
    (hi : ∀ a,(∃ b,ed a b∈es chart) → ∀ b,(∃ c,ed b c∈es chart) → f a=f b→a=b)
    (he : ∀ a b,ed a b∈es chart → G.Adj (f a) (f b)) :
    ∃ u,∃ w : G.Walk u u,w.IsCycle ∧ w.length=16 := by
  obtain ⟨u,w,h,len⟩ := literalCycle_to_walk G chart outer
    (witness_reflect chart outer verified) f hi he
  exact ⟨u,w,h,len.trans outer_length⟩
#print axioms actual_C16
end HeptSplice
end OppositeHexAtlas


namespace ChartGates
open OppositeHexAtlas
universe u
variable {V : Type u} [BEq V] [LawfulBEq V]

theorem actual_hept_three_aligned_C16 (G : SimpleGraph V)
    (C X Y Z : List V)
    (shape : ∃ a b c d e f g x₁ x₂ x₃ y₁ y₂ y₃ z₁ z₂ z₃ : V,
      C=[a,b,c,d,e,f,g] ∧ X=[x₁,x₂,x₃] ∧ Y=[y₁,y₂,y₃] ∧ Z=[z₁,z₂,z₃] ∧
      (∀ Q∈[C,[a,x₁,x₂,x₃,b],[c,y₁,y₂,y₃,d],[e,z₁,z₂,z₃,f]],
        ∀ u v,(u,v)∈rawPairs Q→G.Adj u v))
    (owned : (C++X++Y++Z).Nodup) :
    ∃ u,∃ w : G.Walk u u,w.IsCycle ∧ w.length=16 := by
  obtain ⟨a,b,c,d,e,f,g,x₁,x₂,x₃,y₁,y₂,y₃,z₁,z₂,z₃,rfl,rfl,rfl,rfl,edges⟩ := shape
  let D := [a,b,c,d,e,f,g,x₁,x₂,x₃,y₁,y₂,y₃,z₁,z₂,z₃]
  let φ : Nat→V := fun n=>D.getD n a
  have big : D.Nodup := owned
  have all : (vs HeptSplice.chart).all (fun n=>n<16)=true := by decide
  have bound {u v : Nat} (hu : ed u v∈es HeptSplice.chart) : u<16 := by
    have hm₀ := edge_left_mem_flat HeptSplice.chart u v hu
    have hm : u∈vs HeptSplice.chart := by
      simpa [vs,List.eraseDups,List.eraseDupsBy,ChartRename.erase_nat_mem] using hm₀
    exact of_decide_eq_true (List.all_eq_true.mp all u hm)
  have hedge := loose_edges_preserved HeptSplice.chart φ G.Adj (fun _ _ h=>G.symm h) (by
    change ∀ Q∈[ [a,b,c,d,e,f,g], [a,x₁,x₂,x₃,b], [c,y₁,y₂,y₃,d], [e,z₁,z₂,z₃,f] ],
      ∀ u v,(u,v)∈rawPairs Q→G.Adj u v
    exact edges)
  apply HeptSplice.actual_C16 G φ _ hedge
  intro u hu v hv same
  obtain ⟨x,hx⟩ := hu
  obtain ⟨y,hy⟩ := hv
  exact getD_inj_bounded D a big u v (bound hx) (bound hy) same

#print axioms actual_hept_three_aligned_C16
end ChartGates


namespace ChartGates
open EGCellCounts
universe u v
variable {V : Type u} {I : Type v} [BEq V] [LawfulBEq V]

structure PentEar (G : SimpleGraph V) (C P : List V) (a b : V) where
  x : V
  y : V
  z : V
  mid_nodup : [x,y,z].Nodup
  mid_support : ∀ u∈[x,y,z],u∈P
  mid_avoids : ∀ u∈[x,y,z],u∉C
  adjacency : ∀ u v,(u,v)∈rawPairs [a,x,y,z,b]→G.Adj u v

theorem pent_ear_of_touch (G : SimpleGraph V) (C P : List V) (a b : V)
    (alen : P.length=5) (simple : P.Nodup) (pr : ProperFaces P C)
    (ar : ∀ u v,(u,v)∈rawPairs P→G.Adj u v)
    (aC : a∈C) (bC : b∈C) (edge : Touch P a b) :
    Nonempty (PentEar G C P a b) := by
  obtain ⟨x,y,z,e⟩ := orient_five_edge P alen a b edge
  have n := e.vertices.nodup_iff.mpr simple
  have nn := List.nodup_cons.mp n
  have nne : ([x,y,z]++[b]).Nodup := nn.2
  have nmid := List.nodup_append.mp nne
  have supp (u : V) (hu : u∈[x,y,z]) : u∈P :=
    e.vertices.mem_iff.mp (List.mem_cons_of_mem _ (List.mem_append.mpr (.inl hu)))
  refine ⟨⟨x,y,z,nmid.1,supp,?_,?_⟩⟩
  · intro u hu uc
    have ab : a≠b := fun h=>nn.1 (by simp [h])
    have aa : a≠u := fun h=>nn.1 (List.mem_append.mpr (.inl (h.symm ▸ hu)))
    have bb : b≠u := fun h=>nmid.2.2 u hu b (by simp) h.symm
    obtain ⟨aP,bP⟩ := touch_mem _ _ _ edge
    exact proper_has_no_third P C a b u aP bP (supp u hu) aC bC uc ab aa bb pr
  · intro u v h
    rcases (e.touch_iff u v).mp (.inl h) with hh|hh
    · exact ar u v hh
    · exact G.symm (ar v u hh)

theorem append_owned {L M : List V} (a : L.Nodup) (b : M.Nodup)
    (sep : ∀ v∈M,v∉L) : (L++M).Nodup := by
  apply List.nodup_append.mpr
  refine ⟨a,b,?_⟩
  intro x hx y hy eq
  subst y
  exact sep x hy hx

theorem three_pent_ears_own {G : SimpleGraph V} {C C' P Q R : List V}
    {a b c d e f : V}
    (A : PentEar G C P a b) (B : PentEar G C Q c d) (D : PentEar G C R e f)
    (n : C'.Nodup) (sub : ∀ u∈C',u∈C)
    (pq : ∀ u,u∈P→u∈Q→False)
    (pr : ∀ u,u∈P→u∈R→False)
    (qr : ∀ u,u∈Q→u∈R→False) :
    (((C'++[A.x,A.y,A.z])++[B.x,B.y,B.z])++[D.x,D.y,D.z]).Nodup := by
  refine append_owned ?_ D.mid_nodup ?_
  · refine append_owned ?_ B.mid_nodup ?_
    · exact append_owned n A.mid_nodup (fun v hv h=>A.mid_avoids v hv (sub v h))
    · intro v hv h
      rcases List.mem_append.mp h with hc|ha
      · exact B.mid_avoids v hv (sub v hc)
      · exact pq v (A.mid_support v ha) (B.mid_support v hv)
  · intro v hv h
    rcases List.mem_append.mp h with h|hb
    · rcases List.mem_append.mp h with hc|ha
      · exact D.mid_avoids v hv (sub v hc)
      · exact pr v (A.mid_support v ha) (D.mid_support v hv)
    · exact qr v (B.mid_support v hb) (D.mid_support v hv)

#print axioms pent_ear_of_touch
#print axioms three_pent_ears_own
end ChartGates


namespace ChartGates
open EGCellCounts
universe u v
variable {V : Type u} {I : Type v} [BEq V] [LawfulBEq V]

theorem hept_separation_facts (k : Fin 7) :
    k≠k+2 ∧ k+1≠k+2 ∧ k≠k+4 ∧ k+1≠k+4 ∧ k+2≠k+4 ∧ (k+2)+1≠k+4 ∧
    (k+1)+1=k+2 ∧ ((k+2)+1)+1=k+4 ∧ ((k+4)+1)+1=k+6 ∧ (k+6)+1=k := by
  fin_cases k <;> decide

theorem three_heptagon_mates_give_C16 (G : SimpleGraph V)
    (r : I→List V) (m : Slot r→Slot r)
    (adj : ∀ i a b,(a,b)∈rawPairs (r i)→G.Adj a b)
    (physical : ∀ s,samePhysicalSide r s (m s))
    (simple : ∀ i,(r i).length=5→(r i).Nodup)
    (pdisj : ∀ i j,i≠j→(r i).length=5→(r j).length=5→∀ v,v∈r i→v∈r j→False)
    (proper : ∀ i j,(r i).length=5→(r j).length=7→ProperFaces (r i) (r j))
    (i : I) (len : (r i).length=7) (hn : (r i).Nodup) (k : Fin 7)
    (P₀ : (r (m ⟨i,Fin.cast len.symm k⟩).1).length=5)
    (P₂ : (r (m ⟨i,Fin.cast len.symm (k+2)⟩).1).length=5)
    (P₄ : (r (m ⟨i,Fin.cast len.symm (k+4)⟩).1).length=5) :
    ∃ v,∃ c : G.Walk v v,c.IsCycle ∧ c.length=16 := by
  let s : Fin 7→Slot r := fun j=>⟨i,Fin.cast len.symm j⟩
  let v : Fin 7→V := fun j=>vertex r (s j)
  have step7 (j : Fin 7) : step r (s j)=s (j+1) := by
    refine slot_val_ext (step r (s j)) (s (j+1)) rfl ?_
    change (cyclicStep (Fin.cast len.symm j)).val=(j+1).val
    rw [cyclicStep_mod]
    change (j.val+1)%(r i).length=(j+1).val
    rw [len] <;> rfl
  have vi (j : Fin 7) : v j∈r i := List.get_mem (r i) (Fin.cast len.symm j)
  have vv : Function.Injective v := by
    intro a b eq
    have h := (List.nodup_iff_injective_get.mp hn) eq
    exact Fin.ext (congrArg (fun j : Fin (r i).length => j.val) h)
  have sraw (j : Fin 7) : sidePair r (s j)=some (v j,v (j+1)) := by
    have h := (slotPair_optional r (s j)).trans (congrArg some (slotPair_vertices r (s j)))
    rw [step7] at h
    exact h
  have edge (j : Fin 7) : G.Adj (v j) (v (j+1)) :=
    adj i _ _ (List.mem_of_getElem? (sraw j))
  let p (j : Fin 7) : I := (m (s j)).1
  have touch (j : Fin 7) : Touch (r (p j)) (v j) (v (j+1)) :=
    physical_mate_touch r (.inl (sraw j)) (physical (s j))
  have separate (x y : Fin 7) (hx : (r (p x)).length=5)
      (d₁ : x≠y) (d₂ : x+1≠y) : p x≠p y := by
    intro eq
    obtain ⟨a,b⟩ := touch_mem _ _ _ (touch x)
    have t := (touch_mem _ _ _ (touch y)).1
    rw [←eq] at t
    exact proper_has_no_third (r (p x)) (r i) (v x) (v (x+1)) (v y)
      a b t (vi x) (vi (x+1)) (vi y) (edge x).ne
      (fun e=>d₁ (vv e)) (fun e=>d₂ (vv e)) (proper _ _ hx len)
  obtain ⟨d02,e02,d04,e04,d24,e24,q₁,q₃,q₅,q₆⟩ := hept_separation_facts k
  have n02 : p k≠p (k+2) := separate k (k+2) P₀ d02 e02
  have n04 : p k≠p (k+4) := separate k (k+4) P₀ d04 e04
  have n24 : p (k+2)≠p (k+4) := separate (k+2) (k+4) P₂ d24 e24
  obtain ⟨A⟩ := pent_ear_of_touch G (r i) (r (p k)) (v k) (v (k+1))
    P₀ (simple _ P₀) (proper _ _ P₀ len) (adj _) (vi _) (vi _) (touch k)
  obtain ⟨B⟩ := pent_ear_of_touch G (r i) (r (p (k+2))) (v (k+2)) (v ((k+2)+1))
    P₂ (simple _ P₂) (proper _ _ P₂ len) (adj _) (vi _) (vi _) (touch (k+2))
  obtain ⟨D⟩ := pent_ear_of_touch G (r i) (r (p (k+4))) (v (k+4)) (v ((k+4)+1))
    P₄ (simple _ P₄) (proper _ _ P₄ len) (adj _) (vi _) (vi _) (touch (k+4))
  let C := [v k,v (k+1),v (k+2),v ((k+2)+1),v (k+4),v ((k+4)+1),v (k+6)]
  have cn : C.Nodup := by
    let R : List (Fin 7) := [0,1,2,3,4,5,6]
    have rr : R.Nodup := by decide
    have hh := rr.map (show Function.Injective (fun j : Fin 7=>v (k+j)) from
      fun _ _ e=>add_left_cancel (vv e))
    simpa [R,C,add_assoc] using hh
  have cs (a : V) (ha : a∈C) : a∈r i := by
    simp only [C,List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> apply vi
  have ec : ∀ a b,(a,b)∈rawPairs C→G.Adj a b := by
    intro a b h
    have a₀ := edge k
    have a₁ := edge (k+1)
    have a₂ := edge (k+2)
    have a₃ := edge ((k+2)+1)
    have a₄ := edge (k+4)
    have a₅ := edge ((k+4)+1)
    have a₆ := edge (k+6)
    rw [q₁] at a₁
    rw [q₃] at a₃
    rw [q₅] at a₅
    rw [q₆] at a₆
    simp [rawPairs,C] at h
    grind
  have own := three_pent_ears_own A B D cn cs
    (pdisj _ _ n02 P₀ P₂) (pdisj _ _ n04 P₀ P₄) (pdisj _ _ n24 P₂ P₄)
  apply actual_hept_three_aligned_C16 G C [A.x,A.y,A.z] [B.x,B.y,B.z] [D.x,D.y,D.z] _ (by simpa [List.append_assoc] using own)
  refine ⟨v k,v (k+1),v (k+2),v ((k+2)+1),v (k+4),v ((k+4)+1),v (k+6),
    A.x,A.y,A.z,B.x,B.y,B.z,D.x,D.y,D.z,rfl,rfl,rfl,rfl,?_⟩
  intro Q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl
  · exact ec
  · exact A.adjacency
  · exact B.adjacency
  · exact D.adjacency

#print axioms three_heptagon_mates_give_C16
end ChartGates
