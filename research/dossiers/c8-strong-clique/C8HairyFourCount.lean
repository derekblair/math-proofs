import C8HairyFourGeometry
import C8GraphPairedStocks

namespace C8Skeleton.ContactMask
open Finset Ports
open scoped BigOperators

def hairy4Chart : Graph := [86,1,89,4,101,16,149,64]

set_option maxHeartbeats 1800000 in
theorem hairy4_upper {V : Type} [Fintype V] [DecidableEq V] (G H : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel H.Adj] (c : Fin 8 ↪ V)
    (amb : ∀ i j : Fin 8, adj hairy4Chart i.val j.val = true ↔ G.Adj (c i) (c j))
    (hpair : ∀ q : Fin 4, H.Adj (c (pairEnd q false)) (c (pairEnd q true)))
    (sub : H ≤ G) (strong : StrongEdges G H)
    (maximum : ∀ N : Finset (V × V), C8MaxMatching.IsMatching H.Adj N → N.card ≤ 4)
    (free : ¬ ∃ v : V, ∃ p : G.Walk v v, p.IsCycle ∧ p.length = 8)
    (Δ : Nat) (cap : ∀ v, G.degree v ≤ Δ) (lo : 6 ≤ Δ) :
    H.edgeFinset.card ≤ 4*Δ-6 := by
  classical
  let e (q : Fin 4) (b : Bool) := c (pairEnd q b)
  have inj : Function.Injective (fun p : Fin 4 × Bool => e p.1 p.2) :=
    c.injective.comp (pairIndexEquiv 4).injective
  let core : Fin 4 ↪ V := ⟨fun q => e q false,fun a b h =>
    congrArg Prod.fst (@inj (a,false) (b,false) h)⟩
  let leaf : Fin 4 ↪ V := ⟨fun q => e q true,fun a b h =>
    congrArg Prod.fst (@inj (a,true) (b,true) h)⟩
  have sep (i j : Fin 4) : core i ≠ leaf j := by
    intro h
    have th := congrArg Prod.snd (@inj (i,false) (j,true) h)
    contradiction
  have clique (i j : Fin 4) (ne : i ≠ j) : G.Adj (core i) (core j) := by
    have all : ∀ a b : Fin 4, a ≠ b →
        adj hairy4Chart (pairEnd a false).val (pairEnd b false).val = true := by decide +kernel
    exact (amb _ _).mp (all i j ne)
  have nc (i j : Fin 4) (ne : i ≠ j) : ¬ G.Adj (leaf i) (core j) := by
    have all : ∀ a b : Fin 4, a ≠ b →
        adj hairy4Chart (pairEnd a true).val (pairEnd b false).val = false := by decide +kernel
    intro g
    have h := (amb _ _).mpr g
    rw [all i j ne] at h
    contradiction
  have nl (i j : Fin 4) : ¬ G.Adj (leaf i) (leaf j) := by
    have all : ∀ a b : Fin 4,
        adj hairy4Chart (pairEnd a true).val (pairEnd b true).val = false := by decide +kernel
    intro g
    have h := (amb _ _).mpr g
    rw [all i j] at h
    contradiction
  letI : Fintype (C8ActualIncidence.Exterior c) := Fintype.ofFinite _
  have off (v : C8ActualIncidence.Exterior c) : Hairy4Rigid.Off core leaf v.val :=
    ⟨fun i h => v.property ⟨pairEnd i false,h.symm⟩,
      fun i h => v.property ⟨pairEnd i true,h.symm⟩⟩
  let X (i : Fin 4) := univ.filter fun x : C8ActualIncidence.Exterior c => H.Adj (leaf i) x.val
  have coreRows (i : Fin 4) : rowCount (k := 4) hairy4Chart (pairEnd i false) = 4 := by
    fin_cases i <;> decide +kernel
  have leafCap (i : Fin 4) : (X i).card ≤ Δ-4 := by
    by_cases light : (X i).card ≤ 2
    · omega
    let j : Fin 4 := i+1
    have ij : i ≠ j := by
      intro h
      have ht : ∀ p : Fin 4, p ≠ p+1 := by decide
      exact ht i h
    have every : X i ⊆ univ.filter fun x : C8ActualIncidence.Exterior c => G.Adj (core j) x.val := by
      intro x hx
      have card := card_erase_of_mem hx
      have many : 1 < ((X i).erase x).card := by omega
      have other : ∃ y ∈ (X i).erase x, ∃ z ∈ (X i).erase x, y ≠ z := by
        by_contra! n
        have le := card_le_one.mpr n
        omega
      obtain ⟨y,hy,z,hz,yz⟩ := other
      have hax := (mem_filter.mp hx).2
      have hay := (mem_filter.mp (mem_of_mem_erase hy)).2
      have haz := (mem_filter.mp (mem_of_mem_erase hz)).2
      have veto := Hairy4Rigid.three_petals_no_cross core leaf sep sub clique hpair nc nl strong free
        ij (off x) (off y) (off z)
        (fun h => (ne_of_mem_erase hy) (Subtype.ext h.symm))
        (fun h => (ne_of_mem_erase hz) (Subtype.ext h.symm))
        (fun h => yz (Subtype.ext h)) hax hay haz
      exact mem_filter.mpr ⟨mem_univ _,
        ((Hairy4Rigid.petal_hits core leaf sep hpair nc nl strong (off x) ij hax).resolve_right veto).symm⟩
    apply (card_le_card every).trans
    change (univ.filter fun x : C8ActualIncidence.Exterior c =>
      G.Adj (c (pairEnd j false)) x.val).card ≤ Δ-4
    have row := C8ActualIncidence.row_bound G c (pairEnd j false) Δ (cap (c (pairEnd j false)))
    rw [rowCount_chart (k := 4) c amb, coreRows j] at row
    exact row
  have hm := C8MaxMatching.reps_matching inj hpair
  have hmax : ∀ N, C8MaxMatching.IsMatching H.Adj N →
      N.card ≤ (C8MaxMatching.reps e).card := by
    intro N h
    rw [C8MaxMatching.reps_card inj]
    exact maximum N h
  have un (v : C8ActualIncidence.Exterior c) : C8MaxMatching.Unmatched (C8MaxMatching.reps e) v.val :=
    (C8MaxMatching.reps_unmatched_iff e v.val).mpr
      (fun ⟨i,b,h⟩ => v.property ⟨pairEnd i b,h.symm⟩)
  have cover ⦃u v : V⦄ (edge : H.Adj u v) : u ∈ Set.range c ∨ v ∈ Set.range c := by
    by_contra! n
    have toUn (x : V) (hx : x ∉ Set.range c) :
        C8MaxMatching.Unmatched (C8MaxMatching.reps e) x :=
      (C8MaxMatching.reps_unmatched_iff e x).mpr
        (fun ⟨i,b,h⟩ => hx ⟨pairEnd i b,h.symm⟩)
    exact C8MaxMatching.unmatched_independent hm hmax (toUn u n.1) (toUn v n.2) edge.ne edge
  let T (p : Fin 4 × Bool) (x : C8ActualIncidence.Exterior c) : Prop := H.Adj (e p.1 p.2) x.val
  letI : DecidableRel T := fun p x => inferInstanceAs (Decidable (H.Adj (e p.1 p.2) x.val))
  have totals := C8OppositePairStocks.pair_total T (fun _ => Δ-4) (fun _ => 2)
    (fun _ _ _ _ => le_refl _) (by
      rintro ⟨i,b⟩
      cases b
      · simpa only [T,e,spokeCount,coreRows i] using
          (spokeCount_le_budget hairy4Chart c amb sub Δ cap (pairEnd i false))
      · exact leafCap i) (by
      intro i x y h1 h2
      have h : (e i false,e i true) ∈ C8MaxMatching.reps e :=
        mem_image.mpr ⟨i,mem_univ _,rfl⟩
      exact Subtype.ext (C8MaxMatching.unmatched_neighbors_eq hm hmax h (un x) (un y) h1 h2))
  have sums : (∑ p : Fin 4 × Bool, (univ.filter (T p)).card) =
      ∑ i : Fin 8, spokeCount (k := 4) H c i :=
    Equiv.sum_comp (pairIndexEquiv 4) (fun i => spokeCount (k := 4) H c i)
  rw [sums] at totals
  have capsum : (∑ i : Fin 8, spokeCount (k := 4) H c i) ≤ 4*(Δ-4) := by
    have le : 2 ≤ Δ-4 := by omega
    have th : (∑ i : Fin 8, spokeCount (k := 4) H c i) ≤ ∑ _ : Fin 4, (Δ-4) := by
      simpa only [max_eq_left le, max_self] using totals
    simpa using th
  have hcnt := C8ActualIncidence.total_le H c cover
  change H.edgeFinset.card ≤ (C8ActualIncidence.interiorEdges H c).card +
    (∑ i, spokeCount (k := 4) H c i) at hcnt
  have int := interior_le_insideCand (k := 4) c amb hpair strong sub
  have size : (insideCand (k := 4) hairy4Chart).card = 10 := by decide +kernel
  calc
    H.edgeFinset.card ≤ (C8ActualIncidence.interiorEdges H c).card +
      (∑ i : Fin 8, spokeCount (k := 4) H c i) := hcnt
    _ ≤ 10 + 4*(Δ-4) := Nat.add_le_add (int.trans_eq size) capsum
    _ ≤ 4*Δ-6 := by omega

#print axioms hairy4_upper
end C8Skeleton.ContactMask
