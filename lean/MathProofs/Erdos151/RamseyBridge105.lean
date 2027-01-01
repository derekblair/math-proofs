import MathProofs.Erdos151.RamseyLoads105
import MathProofs.Erdos151.RamseyFans105
import MathProofs.Erdos151.RamseyCuts104

/-! A tight 67-edge deletion at 129 edges without a starting bound
on the order-27 graph. Only the seven and eight floors enter. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.Loads105
open Parity104 Parity103 CutFloor103
open CutFloor104 (at130 Test67 Test68)

variable {A : SimpleGraph V}

theorem Demand.load_eq (h : Demand A) (x : V) :
    load A x = 2*(neighborsIn A (sixes A) x).card + (neighborsIn A (sevens A) x).card := by
  have eq (y) (_ : y ∈ neighborsIn A univ x) :
      loss A y = 2*(if deg A y = 6 then 1 else 0) + (if deg A y = 7 then 1 else 0) := by
    have := h.range.2.1 y
    change 8 - deg A y = _
    split_ifs <;> omega
  unfold load
  rw [sum_congr rfl eq,sum_add_distrib,← mul_sum,← card_filter,← card_filter]
  have swap (d : ℕ) :
      (neighborsIn A univ x).filter (fun y => deg A y = d) =
        neighborsIn A (univ.filter fun y => deg A y = d) x := by
    ext y
    simp only [mem_filter,mem_neighbors,mem_univ,true_and,and_comm]
  rw [swap,swap]
  rfl

theorem Demand.impossible (h : Demand A) : False := by
  obtain ⟨top,clean⟩ := h.clean
  obtain ⟨four,_,n⟩ := h.range
  have three (x : V) (i : x ∈ sevens A) : 3 ≤ (neighborsIn A (sevens A) x).card := by
    have d : deg A x = 7 := (mem_filter.mp i).2
    have none : neighborsIn A (sixes A) x = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro w j
      obtain ⟨s,e⟩ := mem_neighbors.mp j
      have := clean w s x (mem_neighbors.mpr ⟨mem_univ _,e.symm⟩)
      omega
    have t := h.need x d.ge
    rw [h.load_eq,none,card_empty,mul_zero,zero_add] at t
    exact t
  obtain ⟨y,i⟩ := card_pos.mp (show 0 < (sevens A).card by omega)
  obtain ⟨z,j⟩ := card_pos.mp (show 0 < (neighborsIn A (sevens A) y).card from
    lt_of_lt_of_le (show 0 < 3 by decide) (three y i))
  obtain ⟨k,e⟩ := mem_neighbors.mp j
  have dis : Disjoint (neighborsIn A (sevens A) y) (neighborsIn A (sevens A) z) :=
    disjoint_left.mpr fun w a b => h.thin.tf (mem_univ y) (mem_univ z) (mem_univ w)
      e (mem_neighbors.mp a).2 (mem_neighbors.mp b).2
  have sub (v : V) : neighborsIn A (sevens A) v ⊆ sevens A :=
    fun _ p => (mem_neighbors.mp p).1
  have count := card_le_card (union_subset (sub y) (sub z))
  rw [card_union_of_disjoint dis] at count
  have size : (sixes A).card = 4 := by
    have := three y i
    have := three z k
    omega
  refine Fans105.impossible h.thin size clean ?_ y z (mem_filter.mp i).2 (mem_filter.mp k).2
    e (three y i) (three z k)
  intro x a v b
  have hi := clean x a v b
  have eq := h.tight size v
  rw [h.load_eq,ite_eq_right (show deg A v ≠ 6 by omega)] at eq
  have hit : x ∈ neighborsIn A (sixes A) v := mem_neighbors.mpr ⟨a,(mem_neighbors.mp b).2.symm⟩
  have pos := card_pos.mpr (show (neighborsIn A (sixes A) v).Nonempty from ⟨x,hit⟩)
  have atMost : (neighborsIn A (sixes A) v).card ≤ 1 := by omega
  refine ⟨fun u r f => card_le_one_iff.mp atMost (mem_neighbors.mpr ⟨r,f⟩) hit,?_⟩
  change (neighborsIn A (sevens A) v).card ≤ 1
  omega

theorem tight67 (h : Thin A univ 8) (m : mass A univ = 258)
    (seven : At A 7 152) (eight : At A 8 134) :
    ∃ x, deg A x = 8 ∧ mass A (dual A univ x) = 134 := by
  by_contra! none
  apply (demand h m seven ?_).impossible
  intro x d
  have := none x d
  have := eight x d
  obtain ⟨_,even⟩ := mass_even A (dual A univ x)
  omega

theorem at129 (first : Test67) {lo hi : ℕ} {X : V → Finset V}
    (r : ResidualGraph lo hi X) (m : mass r.graph univ = 258)
    (seven : At r.graph 7 152) (eight : At r.graph 8 134) : Contains34 X := by
  obtain ⟨x,d,q⟩ := tight67 r.thin34 m seven eight
  exact first r x d q

/-- Two starting bounds, only on the two edge levels used here. -/
def Inputs : Prop :=
  ∀ {X : V → Finset V} (r : ResidualGraph 129 130 X), ¬ Contains34 X →
    At r.graph 7 152 ∧ At r.graph 8 134

theorem either (floors : Inputs) (first : Test67) (second : Test68 130)
    {X : V → Finset V} (r : ResidualGraph 129 130 X) : Contains34 X := by
  by_contra out
  obtain ⟨seven,eight⟩ := floors r out
  obtain ⟨_,even⟩ := mass_even r.graph univ
  by_cases m : mass r.graph univ = 258
  · exact out (at129 first r m seven eight)
  have low : 260 ≤ ∑ x, (X x).card := by
    rw [← r.mass_eq]
    have a : 258 ≤ mass r.graph univ := r.mass_eq.symm ▸ r.lower
    omega
  have t : ResidualGraph 130 130 X := ⟨r.loopless,r.edge,low,r.upper,r.cap⟩
  exact out (at130 first second t seven eight)

end Erdos151.Loads105
