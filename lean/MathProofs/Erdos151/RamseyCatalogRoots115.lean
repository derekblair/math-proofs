import MathProofs.Erdos151.RamseyCatalogData115
import MathProofs.Erdos151.RamseyThirty114

/-! Use the same local pack test at the two endpoints. At 69 only
a bound on the number of unaccounted cuts is needed. -/
open Finset
namespace Erdos151.Catalog115
open Envelope113 Catalog113 Roots114 ActiveCuts.RowMasks ActiveCuts.RowMasks.CutSearch
open Parity103 Parity104

def highCheck (r : Record) : Bool :=
  decide (r.target ∈ thirty ∧ r.target.length = 34) &&
    matchesOrder r.table r.pack r.target r.order

noncomputable section
open scoped Classical
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 2048

/-- The original edge lower bound is a+8. The cut has c edges.
Filter the pairwise candidates by all subset tests or give a record. -/
def LocalAt (rs : List Record) (G : SimpleGraph P) (Q : Finset P) (c a : ℕ) : Prop :=
  ∃ g f, Layout G Q g f ∧ ∀ t, a ≤ c+t → t ≤ 56 → ∀ xs ∈ packs g t,
    respects g 7 xs = false ∨ ∃ r ∈ rs, r.table = g ∧ r.pack = xs ∧ r.edges = c+8+t

def omitted (rs : List Record) (G : SimpleGraph P) (a : ℕ) :=
  (roots G).filter fun v => ¬ LocalAt rs G (dual G univ v) 69 a

def Omitted (rs : List Record) : Prop :=
  ∀ G : SimpleGraph P, Thin G univ 8 →
    (∀ x, deg G x = 8 → 138 ≤ mass G (dual G univ x)) →
    (mass G univ = 262 → (∀ x, deg G x = 7 → 152 ≤ mass G (dual G univ x)) →
      (omitted rs G 123).card < 12 + ∑ x, extra (loss G x)) ∧
    (mass G univ = 264 → (∀ x, 7 ≤ deg G x) → (omitted rs G 124).card < 4)

def Joint (low high : List Record) : Prop :=
  (∀ (G : SimpleGraph P) (Q : Finset P) (c : ℕ), Thin G Q 7 → Q.card = 25 →
    (c = 67 ∨ c = 68) → mass G Q = 2*c → LocalAt low G Q c 121) ∧ Omitted high

variable {rs : List Record} {G H : SimpleGraph P} {v : P} {a : ℕ}

private theorem highNumber (ok : rs.all highCheck = true) (h : Thin H univ 8)
    (d : (neighborsIn H univ v).card = 8)
    (cut : mass H (dual H univ v) = 138)
    (mx : Maximal (Frame v (neighborsIn H univ v) (dual H univ v)
      (neighborsIn H (dual H univ v))) H)
    (lo : 2*(a+8) ≤ mass H univ)
    (test : LocalAt rs H (dual H univ v) 69 a) :
    ∃ g ∈ thirty, Numbered H g := by
  have m := mem_univ v
  have bound := h.rowsum_le v
  rw [d] at bound
  have first := h.cross m
  have split := h.mass_split m
  let b := rowsum H univ v - 8
  have budget : mass H univ = mass H (dual H univ v) + 2*(8+b) := by unfold b; omega
  have upper : b ≤ 56 := by unfold b; omega
  obtain ⟨g,f,r,all⟩ := test
  obtain ⟨ws,p,nd,allW,enc,candidate⟩ := pack_of_maximal h mx d r budget
  rcases all b (by omega) upper _ candidate with no | ⟨z,i,s,u,_⟩
  · have yes := respects_rows h m r (bits := p) (fun w j => ⟨_,Subset.rfl,enc w j⟩) nd allW
    exact (Bool.false_ne_true (no.symm.trans yes)).elim
  have checked : highCheck z = true := List.all_eq_true.mp ok z i
  unfold highCheck at checked
  rw [s,u] at checked
  obtain ⟨size,matchOrder⟩ := Bool.and_eq_true_iff.mp checked
  obtain ⟨mem,n⟩ := of_decide_eq_true size
  obtain ⟨_,full⟩ := realize h m r (by rw [n,card_univ,Fintype.card_fin]) nd allW enc matchOrder
  exact ⟨_,mem,numbered n full⟩

private theorem same_layout {Q : Finset P}
    (eq : ∀ x ∈ Q, neighborsIn H Q x = neighborsIn G Q x)
    (test : LocalAt rs G Q 69 a) : LocalAt rs H Q 69 a := by
  obtain ⟨g,f,r,all⟩ := test
  refine ⟨g,f,⟨r.point,r.onto,r.inj,?_⟩,all⟩
  intro i u j w
  rw [r.edge i u j w]
  have same : f j ∈ neighborsIn H Q (f i) ↔ f j ∈ neighborsIn G Q (f i) := by
    rw [eq _ (r.point _ u)]
  simpa only [mem_neighbors,and_iff_right (r.point j w)] using same.symm

theorem reached (ok : rs.all highCheck = true) (h : Thin G univ 8)
    (lo : 2*(a+8) ≤ mass G univ) (i : v ∈ roots G)
    (test : LocalAt rs G (dual G univ v) 69 a) : Reached thirty G v := by
  obtain ⟨d,cut⟩ := (mem_filter.mp i).2
  let T := dual G univ v
  let N := neighborsIn G univ v
  obtain ⟨H,sub,mx⟩ := exists_maximal_ge_of_wellFoundedGT
    (Frame v N T (neighborsIn G T)) G ⟨h.tf,rfl,fun _ _ => rfl⟩
  refine ⟨H,sub,mx,?_⟩
  have thin : Thin H univ 8 := ⟨mx.1.1,fun I j e => h.cap I j (e.subgraph sub)⟩
  have same : dual H univ v = T := by rw [dual,mx.1.2.1]; rfl
  have size : mass H T = mass G T :=
    sum_congr rfl fun x j => congrArg card (mx.1.2.2 x j)
  have large : 2*(a+8) ≤ mass H univ := by
    refine lo.trans (sum_le_sum fun x _ => card_le_card ?_)
    intro y j
    exact mem_neighbors.mpr ⟨mem_univ y,sub (mem_neighbors.mp j).2⟩
  have final : Maximal (Frame v N T (neighborsIn H T)) H := by
    refine ⟨⟨thin.tf,mx.1.2.1,fun _ _ => rfl⟩,?_⟩
    intro K frame bigger
    exact mx.2 ⟨frame.1,frame.2.1,fun x j => (frame.2.2 x j).trans (mx.1.2.2 x j)⟩ bigger
  refine highNumber ok thin (v := v) (a := a) (by rw [mx.1.2.1]; exact d)
    (by rw [same,size]; exact cut) ?_ large ?_
  · rw [same,mx.1.2.1]
    exact final
  rw [same]
  exact same_layout mx.1.2.2 test

theorem absent_le (ok : rs.all highCheck = true) (h : Thin G univ 8)
    (lo : 2*(a+8) ≤ mass G univ) :
    (absent thirty G).card ≤ (omitted rs G a).card := by
  apply card_le_card
  intro v m
  obtain ⟨i,no⟩ := mem_filter.mp m
  exact mem_filter.mpr ⟨i,fun test => no (reached ok h lo i test)⟩

theorem transfer69 (ok : rs.all highCheck = true) (test : Omitted rs) :
    Roots114.Cover69 := by
  intro A h eight
  constructor
  · intro m seven
    exact lt_of_le_of_lt (absent_le ok h (a := 123) (by omega)) ((test A h eight).1 m seven)
  intro m low
  exact lt_of_le_of_lt (absent_le ok h (a := 124) (by omega)) ((test A h eight).2 m low)

end
end Erdos151.Catalog115
