import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
open scoped BigOperators
open Finset

namespace PentagonSideBudget
variable {I S : Type*} [Fintype I] [Fintype S] [DecidableEq I] [DecidableEq S]

def kindSides (atFace : S→I) (kind : I→Fin 4) (j : Fin 4) : Finset S :=
  univ.filter (fun s => kind (atFace s)=j)

theorem weighted (atFace : S→I) (kind : I→Fin 4)
    (mate : S→S) (hm : Function.Involutive mate)
    (cleanEdges : ∀ s, kind (atFace s)=1 → kind (atFace (mate s))=0)
    (cleanLength : ∀ i, kind i=1 → (univ.filter (fun s => atFace s=i)).card=5)
    (dirtyEdge : ∀ i, kind i=2 → ∃ s, atFace s=i ∧ kind (atFace (mate s))=3)
    (hlocal : ∀ i, kind i=0 →
      2 + (univ.filter (fun s => atFace s=i ∧ kind (atFace (mate s))=1)).card ≤
          (univ.filter (fun s => atFace s=i ∧ kind (atFace (mate s))≠0)).card) :
    2*(univ.filter (fun i => kind i=0)).card +
        5*(univ.filter (fun i => kind i=1)).card +
        2*(univ.filter (fun i => kind i=2)).card ≤
      (univ.filter (fun s => kind (atFace s)≠0)).card := by
  classical
  let H := univ.filter (fun i => kind i=0)
  let C := univ.filter (fun i => kind i=1)
  let D := univ.filter (fun i => kind i=2)
  let extras := univ.filter (fun s => kind (atFace s)=0 ∧ kind (atFace (mate s))=1)
  let hits := univ.filter (fun s => kind (atFace s)=0 ∧ kind (atFace (mate s))≠0)
  let cs := kindSides atFace kind 1
  let ext := hits.map ⟨mate,hm.injective⟩
  let internal := univ.filter (fun s => kind (atFace s)≠0 ∧ kind (atFace (mate s))≠0)
  have eqextras : extras.map ⟨mate,hm.injective⟩ = cs := by
    ext s
    constructor
    · intro hs
      obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hs
      exact Finset.mem_filter.mpr ⟨mem_univ _,(Finset.mem_filter.mp ha).2.2⟩
    · intro hs
      have ha := (Finset.mem_filter.mp hs).2
      exact Finset.mem_map.mpr ⟨mate s,
        Finset.mem_filter.mpr ⟨mem_univ _,cleanEdges s ha,by simpa only [hm s] using ha⟩,
        hm s⟩
  have extracard : extras.card=5*C.card := by
    rw [←Finset.card_map (s:=extras) (f:=⟨mate,hm.injective⟩),eqextras]
    have h := Finset.card_eq_sum_card_fiberwise (f:=atFace) (s:=cs) (t:=C)
      (fun s hs => Finset.mem_filter.mpr ⟨mem_univ _,(Finset.mem_filter.mp hs).2⟩)
    rw [h]
    calc
      _ = ∑ i∈C, (5 : Nat) := by
        apply Finset.sum_congr rfl
        intro i hi
        have ki := (Finset.mem_filter.mp hi).2
        rw [← cleanLength i ki]
        congr 1
        ext s
        simp only [cs,kindSides,mem_filter,mem_univ,true_and]
        grind
      _ = _ := by simp [Nat.mul_comm]
  have aggregate : 2*H.card + extras.card ≤ hits.card := by
    have ex := Finset.card_eq_sum_card_fiberwise (f:=atFace) (s:=extras) (t:=H)
      (fun s hs => Finset.mem_filter.mpr ⟨mem_univ _,(Finset.mem_filter.mp hs).2.1⟩)
    have hh := Finset.card_eq_sum_card_fiberwise (f:=atFace) (s:=hits) (t:=H)
      (fun s hs => Finset.mem_filter.mpr ⟨mem_univ _,(Finset.mem_filter.mp hs).2.1⟩)
    have hconst : (∑ _ ∈ H, (2:Nat)) = 2*H.card := by simp [Nat.mul_comm]
    rw [ex,hh,← hconst,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i hi
    have ki := (Finset.mem_filter.mp hi).2
    have ee : extras.filter (fun x => atFace x=i) =
        univ.filter (fun x => atFace x=i ∧ kind (atFace (mate x))=1) := by
      ext s; simp only [extras,mem_filter,mem_univ,true_and]; grind
    have ef : hits.filter (fun x => atFace x=i) =
        univ.filter (fun x => atFace x=i ∧ kind (atFace (mate x))≠0) := by
      ext s; simp only [hits,mem_filter,mem_univ,true_and]; grind
    rw [ee,ef]
    exact hlocal i ki
  let W := {i : I // kind i=2}
  have dirty (i : W) : ∃ s, atFace s=i.val ∧ kind (atFace (mate s))=3 :=
    dirtyEdge i.val i.property
  choose d di dl using dirty
  let f (p : W×Bool) := if p.2 then mate (d p.1) else d p.1
  have fd : ∀ p, f p ∈ internal := by
    rintro ⟨i,b⟩
    have hh : kind (atFace (d i))=2 := (congrArg kind (di i)).trans i.property
    cases b <;> simp [f,internal,hh,dl i,hm (d i)]
  have fi : Function.Injective f := by
    rintro ⟨i,b⟩ ⟨j,c⟩ h
    have eqd : ∀ i j, d i=d j → i=j := by
      intro i j h
      exact Subtype.ext ((di i).symm.trans ((congrArg atFace h).trans (di j)))
    have kk (i : W) : kind (atFace (d i))=2 := (congrArg kind (di i)).trans i.property
    cases b <;> cases c <;> simp [f] at h ⊢
    · exact eqd _ _ h
    · have q := congrArg (fun s => kind (atFace s)) h
      change kind (atFace (d i))=kind (atFace (mate (d j))) at q
      rw [kk,dl] at q
      exact False.elim ((by decide : (2 : Fin 4)≠3) q)
    · have q := congrArg (fun s => kind (atFace s)) h
      change kind (atFace (mate (d i)))=kind (atFace (d j)) at q
      rw [dl,kk] at q
      exact False.elim ((by decide : (3 : Fin 4)≠2) q)
    · exact eqd _ _ (hm.injective h)
  have intcard : 2*D.card ≤ internal.card := by
    have h := Fintype.card_le_of_injective (fun p : W×Bool => (⟨f p,fd p⟩ : internal))
      (fun x y e => fi (congrArg Subtype.val e))
    -- Both cardinalities are literal finset sizes.
    have hD : Fintype.card W=D.card := Fintype.card_subtype _
    have hb : Fintype.card Bool=2 := by decide
    simpa [Fintype.card_prod,hD,hb,Nat.mul_comm] using h
  have sub : ext ∪ internal ⊆ univ.filter (fun s => kind (atFace s)≠0) := by
    intro s hs
    apply Finset.mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    rcases Finset.mem_union.mp hs with hs|hs
    · obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hs
      exact (Finset.mem_filter.mp ha).2.2
    · exact (Finset.mem_filter.mp hs).2.1
  have disj : Disjoint ext internal := by
    apply Finset.disjoint_left.mpr
    intro s he hi
    obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp he
    apply (Finset.mem_filter.mp hi).2.2
    change kind (atFace (mate (mate a)))=0
    simpa only [hm a] using (Finset.mem_filter.mp ha).2.1
  have cap := Finset.card_le_card sub
  rw [Finset.card_union_of_disjoint disj] at cap
  have hext : ext.card=hits.card := Finset.card_map _
  change 2*H.card+5*C.card+2*D.card≤_
  omega

/-- Euler arithmetic after the side budget; B is total nonhex incidence. -/
theorem girth_five_euler (n chi h c d l excess B : Int)
    (euler : 2*(h+c+d+l)=n+2*chi)
    (boundary : 6*h+B=3*n)
    (pentLengths : B = 5*(c+d)+6*l+excess)
    (longMinimum : l≤excess)
    (hc : 0≤c)
    (budget : 2*h+5*c+2*d≤B) :
    n≤56*max 0 (-chi)+11*c+14*d ∧ n≤56*max 0 (-chi)+14*(c+d) := by
  have m : -chi≤max 0 (-chi) := Int.le_max_right _ _
  constructor <;> omega

#print axioms girth_five_euler
#print axioms weighted
end PentagonSideBudget
