open Finset

namespace PentagonSideBudget

theorem offset_distinct : ∀ i : Fin 6, i+2 ≠ i ∧ i+4 ≠ i ∧ i+4 ≠ i+2 := by decide
theorem opposite_triples_cover : ∀ i j : Fin 6,
    (j=i ∨ j=i+2 ∨ j=i+4) ∨ (j=i+3 ∨ j=(i+3)+2 ∨ j=(i+3)+4) := by decide


theorem same_parity_of_two_ne : ∀ i j : Fin 6, j≠i → j≠i+2 → j≠i+4 →
    j=i+1 ∨ j=i+3 ∨ j=i+5 := by decide
theorem both_parities_cover : ∀ i j k : Fin 6, j≠i → j≠i+2 → j≠i+4 →
    (k=i ∨ k=i+2 ∨ k=i+4) ∨ (k=j ∨ k=j+2 ∨ k=j+4) := by decide
theorem parity_hex_surplus (C B : Finset (Fin 6)) (base : 2≤B.card)
    (triples : ∀ i∈C, i∈B ∧ (i+2)∈B ∧ (i+4)∈B)
    (long : ∀ i∈C, (i+2)∉C ∧ (i+4)∉C) : 2+C.card≤B.card := by
  classical
  by_cases he : C=∅
  · simpa [he] using base
  obtain ⟨i,hi⟩ := Finset.nonempty_iff_ne_empty.mpr he
  obtain ⟨hi0,hi2,hi4⟩ := triples i hi
  have three : 3≤B.card := by
    have hh : ({i,i+2,i+4} : Finset (Fin 6))⊆B := by
      intro j h
      simp only [mem_insert,mem_singleton] at h
      rcases h with rfl|rfl|rfl <;> assumption
    have cc : ({i,i+2,i+4} : Finset (Fin 6)).card=3 := by
      obtain ⟨h1,h2,h3⟩ := offset_distinct i
      simp [Ne.symm h1,Ne.symm h2,Ne.symm h3]
    simpa only [cc] using Finset.card_le_card hh
  by_cases hc : C⊆{i}
  · have cap : C.card≤1 := by simpa using Finset.card_le_card hc
    omega
  · obtain ⟨j,hj,hj'⟩ := not_subset.mp hc
    have hji : j≠i := by simpa using hj'
    obtain ⟨n2,n4⟩ := long i hi
    have h2 : j≠i+2 := fun h => n2 (h ▸ hj)
    have h4 : j≠i+4 := fun h => n4 (h ▸ hj)
    obtain ⟨hj0,hj2,hj4⟩ := triples j hj
    have all : (univ : Finset (Fin 6)) ⊆ B := by
      intro k _
      rcases both_parities_cover i j k hji h2 h4 with (rfl|rfl|rfl)|(rfl|rfl|rfl) <;> assumption
    have big : 6≤B.card := by simpa using Finset.card_le_card all
    have small : C⊆{i,j} := by
      intro k hk
      obtain ⟨m2,m4⟩ := long j hj
      simp only [mem_insert,mem_singleton]
      rcases both_parities_cover i j k hji h2 h4 with (rfl|rfl|rfl)|(rfl|rfl|rfl)
      · exact Or.inl rfl
      · exact (n2 hk).elim
      · exact (n4 hk).elim
      · exact Or.inr rfl
      · exact (m2 hk).elim
      · exact (m4 hk).elim
    have cap := le_trans (card_le_card small) (Finset.card_le_two (a:=i) (b:=j))
    omega
#print axioms parity_hex_surplus
end PentagonSideBudget

namespace PentagonSideBudget
def hexPair (i : Fin 6) : Fin 6 × Fin 6 := (i,i+1)
def disjointSides (i j : Fin 6) : Prop :=
  (hexPair i).1≠(hexPair j).1 ∧ (hexPair i).1≠(hexPair j).2 ∧
  (hexPair i).2≠(hexPair j).1 ∧ (hexPair i).2≠(hexPair j).2
theorem three_disjoint_sides : ∀ i j k : Fin 6,
  disjointSides i j → disjointSides j k → disjointSides k i →
  (j=i+2 ∧ k=i+4) ∨ (j=i+4 ∧ k=i+2) := by
  unfold disjointSides hexPair
  decide
#print axioms three_disjoint_sides
end PentagonSideBudget


namespace ChartGates
open EGCellCounts
universe u v
variable {V : Type u} {I : Type v}

theorem card_face_side_subfilter [Fintype I] [DecidableEq I] (r : I→List V)
    (i : I) (p : Slot r→Prop) [DecidablePred p] :
    ((Finset.univ : Finset (Slot r)).filter fun s => s.1=i ∧ p s).card =
      ((Finset.univ : Finset (Fin (r i).length)).filter fun k => p ⟨i,k⟩).card := by
  classical
  let e : {s : Slot r // s.1=i ∧ p s} ≃ {k : Fin (r i).length // p ⟨i,k⟩} := {
    toFun := by
      intro s
      obtain ⟨⟨j,k⟩,h,p⟩ := s
      change j=i at h
      subst j
      exact ⟨k,p⟩
    invFun := fun k => ⟨⟨i,k⟩,rfl,k.property⟩
    left_inv := by
      rintro ⟨⟨j,k⟩,he,h⟩
      change j=i at he
      subst j
      rfl
    right_inv := fun _ => rfl }
  simpa only [Fintype.card_subtype] using Fintype.card_congr e

theorem actual_slot_surplus [Fintype I] [DecidableEq I] (r : I→List V)
    (i : I) (len : (r i).length=6) (clean bad : Slot r→Prop)
    [DecidablePred clean] [DecidablePred bad]
    (base : 2≤((Finset.univ : Finset (Slot r)).filter (fun s=>s.1=i ∧ bad s)).card)
    (p : ∀ j : Fin 6, clean ⟨i,Fin.cast len.symm j⟩ →
      bad ⟨i,Fin.cast len.symm j⟩ ∧
      bad ⟨i,Fin.cast len.symm (j+2)⟩ ∧ bad ⟨i,Fin.cast len.symm (j+4)⟩)
    (d : ∀ j : Fin 6, clean ⟨i,Fin.cast len.symm j⟩ →
      ¬clean ⟨i,Fin.cast len.symm (j+2)⟩ ∧ ¬clean ⟨i,Fin.cast len.symm (j+4)⟩) :
    2+((Finset.univ : Finset (Slot r)).filter (fun s=>s.1=i ∧ clean s)).card ≤
      ((Finset.univ : Finset (Slot r)).filter (fun s=>s.1=i ∧ bad s)).card := by
  let C : Finset (Fin 6) := Finset.univ.filter (fun j => clean ⟨i,Fin.cast len.symm j⟩)
  let B : Finset (Fin 6) := Finset.univ.filter (fun j => bad ⟨i,Fin.cast len.symm j⟩)
  have cast_count (q : Slot r→Prop) [DecidablePred q] :
      ((Finset.univ : Finset (Slot r)).filter (fun s=>s.1=i ∧ q s)).card =
        ((Finset.univ : Finset (Fin 6)).filter (fun j=>q ⟨i,Fin.cast len.symm j⟩)).card := by
    rw [card_face_side_subfilter]
    let e : {k : Fin (r i).length // q ⟨i,k⟩} ≃
        {j : Fin 6 // q ⟨i,Fin.cast len.symm j⟩} := {
      toFun := fun k => ⟨Fin.cast len k,by simpa using k.property⟩
      invFun := fun j => ⟨Fin.cast len.symm j,j.property⟩
      left_inv := by intro x; apply Subtype.ext; simp
      right_inv := by intro j; apply Subtype.ext; simp }
    simpa only [Fintype.card_subtype] using Fintype.card_congr e
  rw [cast_count clean,cast_count bad]
  change 2+C.card≤B.card
  rw [cast_count bad] at base
  apply PentagonSideBudget.parity_hex_surplus C B base
  · simpa only [C,B,Finset.mem_filter,Finset.mem_univ,true_and] using p
  · simpa only [C,Finset.mem_filter,Finset.mem_univ,true_and] using d

#print axioms actual_slot_surplus
end ChartGates


namespace ChartGates
open EGCellCounts
universe u v
variable {V : Type u} {I : Type v}

/-- A raw cyclic six-ring's side matching is one of the two parity triples.
The inputs are vertex-disjointness of actual sides, not their index parity. -/
theorem raw_hex_three_disjoint_sides (r : I→List V) (i : I)
    (len : (r i).length=6) (nd : (r i).Nodup)
    (x y z : Fin 6)
    (disjoint : (V×V)→(V×V)→Prop)
    (defn : ∀ p q, disjoint p q ↔
      p.1≠q.1 ∧ p.1≠q.2 ∧ p.2≠q.1 ∧ p.2≠q.2)
    (d₁ : disjoint (slotPair r ⟨i,Fin.cast len.symm x⟩)
      (slotPair r ⟨i,Fin.cast len.symm y⟩))
    (d₂ : disjoint (slotPair r ⟨i,Fin.cast len.symm y⟩)
      (slotPair r ⟨i,Fin.cast len.symm z⟩))
    (d₃ : disjoint (slotPair r ⟨i,Fin.cast len.symm z⟩)
      (slotPair r ⟨i,Fin.cast len.symm x⟩)) :
    (y=x+2 ∧ z=x+4) ∨ (y=x+4 ∧ z=x+2) := by
  obtain ⟨a,b,c,d,e,f,h⟩ := length_six_form (r i) len
  let v : Fin 6→V := fun j => [a,b,c,d,e,f].getD j.val a
  have opt (j : Fin 6) : slotPair r ⟨i,Fin.cast len.symm j⟩ = (v j,v (j+1)) := by
    have hh := slotPair_optional r ⟨i,Fin.cast len.symm j⟩
    change (pairs (r i))[j.val]? = some (slotPair r ⟨i,Fin.cast len.symm j⟩) at hh
    apply Option.some.inj
    rw [← hh]
    have E := congrArg (fun l : List V => (pairs l)[j.val]?) h
    exact E.trans (by fin_cases j <;> rfl)
  have tr (j k : Fin 6)
      (dj : disjoint (slotPair r ⟨i,Fin.cast len.symm j⟩)
       (slotPair r ⟨i,Fin.cast len.symm k⟩)) : PentagonSideBudget.disjointSides j k := by
    rw [opt j,opt k,defn] at dj
    exact ⟨(fun h=>dj.1 (congrArg v h)),(fun h=>dj.2.1 (congrArg v h)),
      (fun h=>dj.2.2.1 (congrArg v h)),(fun h=>dj.2.2.2 (congrArg v h))⟩
  exact PentagonSideBudget.three_disjoint_sides x y z (tr x y d₁) (tr y z d₂) (tr z x d₃)

#print axioms raw_hex_three_disjoint_sides
end ChartGates


namespace ChartGates
open EGCellCounts OppositeHexAtlas
universe u v
variable {V : Type u} {I : Type v} [BEq V] [LawfulBEq V]
theorem local_two_bad_hex (G : SimpleGraph V) (hd : DegreeAtMostThree G.Adj)
    (ring : I→List V) (h : HexIncidence G.Adj ring)
    (mate : Slot ring→Slot ring)
    (other : ∀ s, (ring s.1).length=6 → (mate s).1 ≠ s.1)
    (wire : ∀ s a b, (rawPairs (ring s.1))[s.2.val]? = some (a,b) →
       Touch (ring (mate s).1) a b)
    (i : HexDensity.Good (fun i => (ring i).length)) (no : NoLiteralDyadic G) :
    ∃ x y : Fin 6, x≠y ∧
      (ring (mate (HexDensity.goodSide i x)).1).length≠6 ∧
      (ring (mate (HexDensity.goodSide i y)).1).length≠6 := by
  rcases HexDensity.pattern_or_two_bad
    (fun x => (ring (mate (HexDensity.goodSide i x)).1).length=6) with pat|hh
  · exfalso
    apply no
    obtain ⟨a,b,c,d,e,f,hc⟩ := length_six_form (ring i.val) i.property
    let side x := HexDensity.goodSide i x
    let next x := (mate (side x)).1
    have hn (x : Fin 6) : next x ≠ i.val := other (side x) i.property
    have hh (x : Fin 6) (u v : V) (hv : (rawPairs [a,b,c,d,e,f])[x.val]? = some (u,v)) :
        Touch (ring (next x)) u v := by
      apply wire (side x)
      change (rawPairs (ring i.val))[x.val]? = some (u,v)
      rwa [hc]
    have e0 := hh 0 a b rfl
    have e1 := hh 1 b c rfl
    have e2 := hh 2 c d rfl
    have e3 := hh 3 d e rfl
    have e4 := hh 4 e f rfl
    have e5 := hh 5 f a rfl
    have equiv : RingEquiv [a,b,c,d,e,f] (ring i.val) := hc.symm ▸ ringEquiv_refl _
    change ((ring (next 0)).length=6 ∧ (ring (next 1)).length=6 ∧
            (ring (next 3)).length=6 ∧ (ring (next 4)).length=6) ∨
           ((ring (next 1)).length=6 ∧ (ring (next 2)).length=6 ∧
            (ring (next 4)).length=6 ∧ (ring (next 5)).length=6) ∨
           ((ring (next 2)).length=6 ∧ (ring (next 3)).length=6 ∧
            (ring (next 5)).length=6 ∧ (ring (next 0)).length=6) at pat
    rcases pat with ⟨l0,l1,l3,l4⟩ | ⟨l1,l2,l4,l5⟩ | ⟨l2,l3,l5,l0⟩
    · exact matched_corner G hd ring i.val (next 0) (next 1) (next 3) (next 4)
        b c d e f a ((ring_shift_one a b c d e f).trans equiv) h
        (hn 0) (hn 1) (hn 3) (hn 4) e0.symm e1 e3 e4 l0 l1 l3 l4
    · exact matched_corner G hd ring i.val (next 1) (next 2) (next 4) (next 5)
        c d e f a b ((ring_shift_two a b c d e f).trans equiv) h
        (hn 1) (hn 2) (hn 4) (hn 5) e1.symm e2 e4 e5 l1 l2 l4 l5
    · exact matched_corner G hd ring i.val (next 5) (next 0) (next 2) (next 3)
        a b c d e f equiv h (hn 5) (hn 0) (hn 2) (hn 3)
        e5.symm e0 e2 e3 l5 l0 l2 l3
  · exact hh

#print axioms local_two_bad_hex
end ChartGates


namespace ChartGates
open EGCellCounts OppositeHexAtlas
universe u v
variable {V : Type u} {I : Type v} [BEq V] [LawfulBEq V]

def HasPair (r : I→List V) (s : Slot r) (a b : V) : Prop :=
  sidePair r s=some (a,b) ∨ sidePair r s=some (b,a)

theorem HasPair.swap {r : I→List V} {s : Slot r} {a b : V}
    (h : HasPair r s a b) : HasPair r s b a := Or.symm h

theorem HasPair.physical {r : I→List V} {s t : Slot r} {a b : V}
    (h : HasPair r s a b) (p : samePhysicalSide r s t) : HasPair r t a b := by
  obtain ⟨x,y,hx,hy⟩ := p
  rcases h with h|h <;> simp only [h,Option.some.injEq,Prod.mk.injEq] at hx <;>
    rcases hx with ⟨rfl,rfl⟩
  · exact hy
  · exact Or.symm hy

theorem slot_val_ext {r : I→List V} (s t : Slot r)
    (h : s.1=t.1) (e : s.2.val=t.2.val) : s=t := by
  obtain ⟨i,k⟩ := s
  obtain ⟨j,l⟩ := t
  change i=j at h
  subst j
  change k.val=l.val at e
  rw [show k=l from Fin.ext e]

theorem triple_pairs_raw (r : I→List V) (i : I) (len : (r i).length=6)
    (nd : (r i).Nodup) (x y z : Fin 6) (g : Nat→V) (p q w : Nat×Nat)
    (sp : HasPair r ⟨i,Fin.cast len.symm x⟩ (g p.1) (g p.2))
    (sq : HasPair r ⟨i,Fin.cast len.symm y⟩ (g q.1) (g q.2))
    (sw : HasPair r ⟨i,Fin.cast len.symm z⟩ (g w.1) (g w.2))
    (d₁ : g p.1≠g q.1 ∧ g p.1≠g q.2 ∧ g p.2≠g q.1 ∧ g p.2≠g q.2)
    (d₂ : g q.1≠g w.1 ∧ g q.1≠g w.2 ∧ g q.2≠g w.1 ∧ g q.2≠g w.2)
    (d₃ : g w.1≠g p.1 ∧ g w.1≠g p.2 ∧ g w.2≠g p.1 ∧ g w.2≠g p.2) :
    (y=x+2 ∧ z=x+4) ∨ (y=x+4 ∧ z=x+2) := by
  let disj : (V×V)→(V×V)→Prop := fun p q=>
    p.1≠q.1 ∧ p.1≠q.2 ∧ p.2≠q.1 ∧ p.2≠q.2
  have hh (j k : Fin 6) (a b : Nat×Nat)
      (sa : HasPair r ⟨i,Fin.cast len.symm j⟩ (g a.1) (g a.2))
      (sb : HasPair r ⟨i,Fin.cast len.symm k⟩ (g b.1) (g b.2))
      (h : disj (g a.1,g a.2) (g b.1,g b.2)) :
      disj (slotPair r ⟨i,Fin.cast len.symm j⟩) (slotPair r ⟨i,Fin.cast len.symm k⟩) := by
    have eqs (l : Fin 6) (a : Nat×Nat)
        (s : HasPair r ⟨i,Fin.cast len.symm l⟩ (g a.1) (g a.2)) :
        slotPair r ⟨i,Fin.cast len.symm l⟩ = (g a.1,g a.2) ∨
        slotPair r ⟨i,Fin.cast len.symm l⟩ = (g a.2,g a.1) := by
      have e := slotPair_optional r ⟨i,Fin.cast len.symm l⟩
      change sidePair r ⟨i,Fin.cast len.symm l⟩ = some _ at e
      rcases s with x|x
      · exact .inl (Option.some.inj (e.symm.trans x))
      · exact .inr (Option.some.inj (e.symm.trans x))
    rcases eqs j a sa with ha|ha <;> rcases eqs k b sb with hb|hb <;>
       rw [ha,hb] <;> simp only [disj] at h ⊢ <;> tauto
  exact raw_hex_three_disjoint_sides r i len nd x y z disj (fun _ _=>Iff.rfl)
    (hh x y p q sp sq d₁) (hh y z q w sq sw d₂) (hh z x w p sw sp d₃)

#print axioms triple_pairs_raw
end ChartGates


namespace ChartGates
open EGCellCounts OppositeHexAtlas
universe u v
variable {V : Type u} {I : Type v} [BEq V] [LawfulBEq V]

theorem clean_offsets_long (G : SimpleGraph V) (hd : DegreeAtMostThree G.Adj)
    (r : I→List V) (adj : ∀ i a b,(a,b)∈rawPairs (r i)→G.Adj a b)
    (rules : ∀ J : List I, J.Nodup →
      (∀ i∈J,(r i).length=5∨(r i).length=6) → MixedFlowerRules G.Adj (J.map r))
    (proper : ∀ i j, j≠i → (r i).length=5→(r j).length=6 → ProperFaces (r i) (r j))
    (lo : ∀ i, 5≤(r i).length)
    (m : Slot r→Slot r) (inv : Function.Involutive m)
    (hm : ∀ s, m s≠s) (hp : ∀ s,samePhysicalSide r s (m s))
    (no : NoLiteralDyadic G) (hex : I) (len : (r hex).length=6) (x : Fin 6)
    (hc : pentTag r m (m ⟨hex,Fin.cast len.symm x⟩).1=1) :
    7≤(r (m ⟨hex,Fin.cast len.symm (x+2)⟩).1).length ∧
    7≤(r (m ⟨hex,Fin.cast len.symm (x+4)⟩).1).length := by
  let s : Slot r := ⟨hex,Fin.cast len.symm x⟩
  let i := (m s).1
  obtain ⟨o,a,c,d,b,k,f,hr,center,ki,inj,idsnd,orient⟩ :=
    clean_ordered_actual G hd r adj rules proper m hm hp i hc no
  have ilen := (tag_clean r m i).mp hc |>.1
  let t : Fin 5 := Fin.cast ilen (m s).2
  have hh : k t = m s := slot_val_ext (k t) (m s) (ki t).1 (ki t).2
  let j : Fin 5→I := fun u=>(m (k u)).1
  let ids := [i,j 4,j 0,j 1,j 2,j 3]
  have hhex : j t=hex := by
    change (m (k t)).1=hex
    rw [hh,inv]
  have allMem (u : Fin 5) : j u∈ids := by
    fin_cases u <;> simp [ids]
  have hmem : hex∈ids := hhex ▸ allMem t
  have hshort : ∀ u∈ids,(r u).length=5∨(r u).length=6 := by
    have jlen (z : Fin 5) : (r (j z)).length=6 := by
      obtain ⟨lt,ct⟩ := (tag_clean r m i).mp hc
      have eq : k z=⟨i,Fin.cast ilen.symm z⟩ :=
        slot_val_ext _ _ (ki z).1 (ki z).2
      change (r (m (k z)).1).length=6
      rw [eq]
      exact ct _
    intro u hu
    simp only [ids,List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl|rfl|rfl|rfl|rfl|rfl
    · exact .inl ilen
    · exact .inr (jlen 4)
    · exact .inr (jlen 0)
    · exact .inr (jlen 1)
    · exact .inr (jlen 2)
    · exact .inr (jlen 3)
  have pr := petal_orientation_of_ordered r i j f orient t
  rw [hhex] at pr
  obtain ⟨_,p₁,p₂,e₁,e₂,d₁,d₂,d₃,mpa,mpb,fpa,fpb,spa,spb⟩ :=
    PentFlower.petal_coordinates t
  let p := PentFlower.petalMain t
  let q := PentFlower.petalFirst t
  let w := PentFlower.petalSecond t
  have regular : HasPair r (k t) (f p.1) (f p.2) := by
    left
    change (rawPairs (r (k t).1))[(k t).2.val]? = some (f p.1,f p.2)
    rw [(ki t).2, (ki t).1, ← center]
    have hh (u : Fin 5) : (rawPairs (PentFlower.flower.head!.map f))[u.val]? =
        some (f (PentFlower.petalMain u).1,f (PentFlower.petalMain u).2) := by
      fin_cases u <;> rfl
    exact hh t
  have start : HasPair r s (f p.1) (f p.2) := by
    rw [hh] at regular
    exact regular.physical (physicalSide_symm r (hp s))
  have kt₁ := (pr.touch_iff _ _).mp (mapped_side_touch _ f q p₁)
  have kt₂ := (pr.touch_iff _ _).mp (mapped_side_touch _ f w p₂)
  obtain ⟨⟨y,yidx⟩,ey,hy⟩ := slot_of_touch r hex _ _ kt₁
  change y=hex at ey
  subst y
  obtain ⟨⟨z,zidx⟩,ez,hz⟩ := slot_of_touch r hex _ _ kt₂
  change z=hex at ez
  subst z
  let Y : Fin 6 := Fin.cast len yidx
  let Z : Fin 6 := Fin.cast len zidx
  have shiftY : (⟨hex,Fin.cast len.symm Y⟩ : Slot r)=⟨hex,yidx⟩ := by simp [Y]
  have shiftZ : (⟨hex,Fin.cast len.symm Z⟩ : Slot r)=⟨hex,zidx⟩ := by simp [Z]
  have hND : (r hex).Nodup := (rules ids idsnd hshort).rings _ (List.mem_map.mpr ⟨_,hmem,rfl⟩)
  have disj (v u : Nat × Nat) (v₁ : v.1∈vs PentFlower.flower) (v₂ : v.2∈vs PentFlower.flower)
      (u₁ : u.1∈vs PentFlower.flower) (u₂ : u.2∈vs PentFlower.flower)
      (d : PentFlower.disjointPair v u) :
      f v.1≠f u.1 ∧ f v.1≠f u.2 ∧ f v.2≠f u.1 ∧ f v.2≠f u.2 :=
    ⟨fun h=>d.1 (inj _ v₁ _ u₁ h),fun h=>d.2.1 (inj _ v₁ _ u₂ h),
     fun h=>d.2.2.1 (inj _ v₂ _ u₁ h),fun h=>d.2.2.2 (inj _ v₂ _ u₂ h)⟩
  have signs := triple_pairs_raw r hex len hND x Y Z f p q w start
    (by rw [shiftY]; exact hy) (by rw [shiftZ]; exact hz)
    (disj p q mpa mpb fpa fpb d₁) (disj q w fpa fpb spa spb d₂)
    (disj w p spa spb mpa mpb d₃)
  have lf := normalize_shell_short G hd r ids f orient inj rules idsnd hshort m hm hp
    (PentFlower.petals t,q.1,q.2) e₁ ⟨hex,yidx⟩ hmem len pr hy no
  have ls := normalize_shell_short G hd r ids f orient inj rules idsnd hshort m hm hp
    (PentFlower.petals t,w.1,w.2) e₂ ⟨hex,zidx⟩ hmem len pr hz no
  have lf' : 7≤(r (m ⟨hex,Fin.cast len.symm Y⟩).1).length := by
    rw [shiftY]
    have h := lo (m ⟨hex,yidx⟩).1
    omega
  have ls' : 7≤(r (m ⟨hex,Fin.cast len.symm Z⟩).1).length := by
    rw [shiftZ]
    have h := lo (m ⟨hex,zidx⟩).1
    omega
  rcases signs with ⟨hY,hZ⟩|⟨hY,hZ⟩
  · exact ⟨hY ▸ lf',hZ ▸ ls'⟩
  · exact ⟨hZ ▸ ls',hY ▸ lf'⟩

#print axioms clean_offsets_long
end ChartGates


namespace ChartGates
open EGCellCounts OppositeHexAtlas
universe u v
variable {V : Type u} {I : Type v} [BEq V] [LawfulBEq V]

theorem weighted_pentagon_no_callback [Fintype I] [DecidableEq I] (G : SimpleGraph V)
    (hd : DegreeAtMostThree G.Adj) (r : I→List V) (hi : HexIncidence G.Adj r)
    (m : Slot r→Slot r) (inv : Function.Involutive m)
    (hm : ∀ s, m s≠s) (hp : ∀ s,samePhysicalSide r s (m s))
    (adj : ∀ i a b,(a,b)∈rawPairs (r i)→G.Adj a b)
    (rules : ∀ J : List I, J.Nodup →
      (∀ i∈J,(r i).length=5∨(r i).length=6) → MixedFlowerRules G.Adj (J.map r))
    (proper : ∀ i j, i≠j → ((r i).length=5∨(r i).length=6) →
      ((r j).length=5∨(r j).length=6) → ProperFaces (r i) (r j))
    (lo : ∀ i, 5≤(r i).length)
    (no : NoLiteralDyadic G) :
    2*(Finset.univ.filter (fun i => pentTag r m i=0)).card +
      5*(Finset.univ.filter (fun i => pentTag r m i=1)).card +
      2*(Finset.univ.filter (fun i => pentTag r m i=2)).card ≤
        ((Finset.univ : Finset (Slot r)).filter (fun s => pentTag r m s.1≠0)).card := by
  classical
  have ns8 (u) (w : G.Walk u u) (hc : w.IsCycle) : w.length≠8 := fun e =>
    no ⟨u,w,hc,.inr (.inl e)⟩
  have simple (i) (e : (r i).length=5) : (r i).Nodup := by
    have h : ∀ j∈[i],(r j).length=5∨(r j).length=6 := by simpa using
      (show (r i).length=5∨(r i).length=6 from .inl e)
    exact (rules [i] (by simp) h).rings _ (by simp)
  apply weighted_pentagon_actual_sides G r m inv hm hp adj lo simple
    (fun i j n e₁ e₂ => proper i j n (.inl e₁) (.inl e₂)) ns8
  intro i h
  have len := (tag_hex r m i).mp h
  let bad (s : Slot r) := pentTag r m (m s).1≠0
  let clean (s : Slot r) := pentTag r m (m s).1=1
  have other (s : Slot r) (hs : (r s.1).length=6) : (m s).1≠s.1 := fun h =>
    hm s (one_hex_occurrence r hs (hi.simple _ hs) h (hp s))
  have wire (s : Slot r) (a b : V) (h : (rawPairs (r s.1))[s.2.val]?=some (a,b)) :
      Touch (r (m s).1) a b := physical_mate_touch r (.inl h) (hp s)
  obtain ⟨x,y,ne,nx,ny⟩ := local_two_bad_hex G hd r hi m other wire ⟨i,len⟩ no
  let S := (Finset.univ : Finset (Slot r)).filter (fun s=>s.1=i ∧ bad s)
  have sx : (⟨i,Fin.cast len.symm x⟩ : Slot r)∈S := by
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ _,rfl,fun h=>nx ((tag_hex r m _).mp h)⟩
  have sy : (⟨i,Fin.cast len.symm y⟩ : Slot r)∈S := by
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ _,rfl,fun h=>ny ((tag_hex r m _).mp h)⟩
  have sxy : (⟨i,Fin.cast len.symm x⟩ : Slot r)≠⟨i,Fin.cast len.symm y⟩ :=
    fun e=>ne (Fin.ext (congrArg (fun s : Slot r => s.2.val) e))
  have sub : ({⟨i,Fin.cast len.symm x⟩,⟨i,Fin.cast len.symm y⟩} : Finset (Slot r))⊆S := by
    intro s hs
    simp only [Finset.mem_insert,Finset.mem_singleton] at hs
    rcases hs with rfl|rfl <;> assumption
  have two : 2≤S.card := by
    have e := Finset.card_le_card sub
    simpa [sxy] using e
  have long (j : Fin 6) (h : clean ⟨i,Fin.cast len.symm j⟩) :=
    clean_offsets_long G hd r adj rules
      (fun i j ne e₁ e₂=>proper i j ne.symm (.inl e₁) (.inr e₂))
      lo m inv hm hp no i len j h
  apply actual_slot_surplus r i len clean bad two
  · intro j h
    have ⟨aa,bb⟩ := long j h
    refine ⟨?_,?_,?_⟩
    · intro z
      exact (by decide : (1 : Fin 4)≠0) (h.symm.trans z)
    · intro z
      have eq := (tag_hex r m _).mp z
      omega
    · intro z
      have eq := (tag_hex r m _).mp z
      omega
  · intro j h
    have ⟨aa,bb⟩ := long j h
    constructor <;> intro e
    · have eq := ((tag_clean r m _).mp e).1
      omega
    · have eq := ((tag_clean r m _).mp e).1
      omega
#print axioms weighted_pentagon_no_callback
end ChartGates
