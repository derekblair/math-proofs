import MathProofs.Erdos151.RamseyCatalog113
import MathProofs.Erdos151.RamseyPriceTree114
import MathProofs.Erdos151.RamseyHot105

/-! The two exceptional graphs can occur at 132 edges but cannot carry
the six rows of a successful layer. Apply the same maximal cover as at
129–131, using equality of edge counts in the exceptional case. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.Special114
open Envelope113 Catalog113 ActiveCuts.RowMasks Frozen

def Blocked : Prop := ∀ t ∈ special, spokeCheck 8 6 t.1 = true

variable {X : P → Finset P} {L : P → Finset (Fin 6)} {G H : SimpleGraph P}
local notation "pt" => @Sum.inl P (Option (Fin 6))
local notation "root" => @Sum.inr P (Option (Fin 6)) none

private theorem numbered {g : List ℕ} (n : g.length = 34)
    (r : ResidualGraph 118 134 X) (e : Numbered r.graph g) :
    ∃ f, Layout (rebuild r L) (dual (rebuild r L) univ root) g f := by
  obtain ⟨p,adj⟩ := e
  have du : dual (rebuild r L) univ root = univ.image pt := by
    ext u
    rcases u with x|(_|a) <;> simp [mem_dual,rebuild,edges]
  rw [du]
  let idx : ℕ → P := fun i => ⟨i%34,Nat.mod_lt _ (by decide)⟩
  have val (i) (h : i < g.length) : (idx i).val = i := Nat.mod_eq_of_lt (by omega)
  refine ⟨fun i => pt (p (idx i)),fun i _ => mem_image.mpr ⟨_,mem_univ _,rfl⟩,?_,?_,?_⟩
  · intro x m
    obtain ⟨y,_,rfl⟩ := mem_image.mp m
    obtain ⟨j,rfl⟩ := p.surjective y
    have lt : j.val < g.length := n.symm ▸ j.isLt
    have eq : idx j.val = j := Fin.ext (val _ lt)
    exact ⟨j.val,lt,by rw [eq]⟩
  · intro i a j b eq
    have ht := congrArg Fin.val (p.injective (Sum.inl.inj eq))
    rw [val i a,val j b] at ht
    exact ht
  intro i a j b
  change _ ↔ r.graph.Adj (p (idx i)) (p (idx j))
  rw [adj,bitGraph,val i a,val j b]

theorem impossible (block : Blocked) (r : ResidualGraph 118 134 X)
    (ok : layerTest 9 6 30 118 134 X L false = true)
    {t} (m : t ∈ special) (e : Numbered r.graph t.1) : False := by
  have sizes : special.all (fun u => u.1.length == 34) = true := by decide +kernel
  obtain ⟨f,h⟩ := numbered (L := L) (eq_of_beq (List.all_eq_true.mp sizes _ m)) r e
  have bound := h.spoke_bound (rebuild_thin ok r) (mem_univ root) (block _ m)
  exact (not_lt_of_ge (root_data r L).1.ge) bound

private theorem equal (sub : G ≤ H) (m : mass G univ = mass H univ) : G = H := by
  apply le_antisymm sub
  intro x y e
  by_contra no
  have incl (z) : neighborsIn G univ z ⊆ neighborsIn H univ z :=
    fun _ i => mem_neighbors.mpr ⟨mem_univ _,sub (mem_neighbors.mp i).2⟩
  have lt : neighborsIn G univ x ⊂ neighborsIn H univ x :=
    ⟨incl x, fun back => no (mem_neighbors.mp (back (mem_neighbors.mpr ⟨mem_univ y,e⟩))).2⟩
  exact (ne_of_lt (sum_lt_sum (fun z _ => card_le_card (incl z))
    ⟨x,mem_univ _,card_lt_card lt⟩)) m

set_option synthInstance.maxSize 2048 in
theorem no68 (cover : Cover) (block : Blocked) (r : ResidualGraph 132 132 X)
    (out : ¬ Contains34 X) (ok : layerTest 9 6 30 118 134 X L false = true)
    (v : P) (deg : (neighborsIn r.graph univ v).card = 8)
    (cut : mass r.graph (dual r.graph univ v) = 136) : False := by
  let G := r.graph
  have h := (of_layer r ok).thin
  have m : mass G univ = 264 := r.mass_eq.trans (le_antisymm r.upper r.lower)
  let T := dual G univ v
  let N := neighborsIn G univ v
  obtain ⟨H,sub,mx⟩ := exists_maximal_ge_of_wellFoundedGT
    (Frame v N T (neighborsIn G T)) G ⟨h.tf,rfl,fun _ _ => rfl⟩
  have thin : Thin H univ 8 := ⟨mx.1.1,fun I i e => h.cap I i (e.subgraph sub)⟩
  have same : dual H univ v = T := by rw [dual,mx.1.2.1]; rfl
  have size : mass H T = mass G T :=
    sum_congr rfl fun x i => congrArg card (mx.1.2.2 x i)
  have large : 258 ≤ mass H univ := by
    refine (show 258 ≤ mass G univ by omega).trans (sum_le_sum fun x _ => card_le_card ?_)
    intro y i
    exact mem_neighbors.mpr ⟨mem_univ y,sub (mem_neighbors.mp i).2⟩
  have result := cover H v thin (by rw [mx.1.2.1]; exact deg)
  dsimp only at result
  rw [same,mx.1.2.1] at result
  have final : Maximal (Frame v N T (neighborsIn H T)) H := by
    refine ⟨⟨thin.tf,mx.1.2.1,fun _ _ => rfl⟩,?_⟩
    intro K frame bigger
    exact mx.2 ⟨frame.1,frame.2.1,fun x i => (frame.2.2 x i).trans (mx.1.2.2 x i)⟩ bigger
  rcases result (.inr (size.trans cut)) final large with ⟨g,i,e⟩|⟨hi,t,i,e⟩
  · obtain ⟨p,yes⟩ := enclosed i e
    exact out (copy r ⟨p,fun x y a => yes x y (sub a)⟩)
  have eq := equal sub (m.trans hi.symm)
  rw [← eq] at e
  exact impossible block (residual_of_layer ok) ok i e

def Four69 (A : SimpleGraph P) : Prop :=
  4 ≤ (univ.filter fun x => (neighborsIn A univ x).card = 8 ∧
    mass A (dual A univ x) = 138).card

theorem four69 (cover : Cover) (block : Blocked) (r : ResidualGraph 132 132 X)
    (out : ¬ Contains34 X) (ok : layerTest 9 6 30 118 134 X L false = true)
    (many : Hot105.Many r.graph L) : Four69 r.graph := by
  obtain ⟨a,b,_,_,_,data⟩ := many
  let U := univ \ (twice L ∪ (group L a ∪ group L b))
  obtain ⟨_,high,_,lo⟩ := data
  have none : (U.filter fun x => mass r.graph (dual r.graph univ x) = 136) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x m
    obtain ⟨i,e⟩ := mem_filter.mp m
    exact no68 cover block r out ok x (high x i) e
  rw [none,card_empty,mul_zero,zero_add] at lo
  refine lo.trans (card_le_card ?_)
  intro x m
  exact mem_filter.mpr ⟨mem_univ _,high x (mem_filter.mp m).1,(mem_filter.mp m).2⟩

end Erdos151.Special114
