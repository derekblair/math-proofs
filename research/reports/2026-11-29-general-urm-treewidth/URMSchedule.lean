import URMVisits
import MathProofs.URMTreewidth.NiceTD

namespace URMForestLift.Reduction.Summary.Bits.Program
open Finset URMTreewidth

variable {V : Type} [DecidableEq V] {t : ℕ} {G : SimpleGraph V}

/-- Off the bag a slot assignment is unconstrained. The default is used
only for malformed input. -/
def vacant (s : Finset V) (f : V → Fin (t+1)) : Fin (t+1) :=
  let free := univ \ s.image f
  if h : free.Nonempty then free.min' h else 0

def restore (s : Finset V) (f : V → Fin (t+1)) (v x : V) :=
  if x = v then vacant s f else f x

def InjectiveOnBag (s : Finset V) (f : V → Fin (t+1)) :=
  ∀ x ∈ s, ∀ y ∈ s, f x = f y → x = y

theorem vacant_free (s : Finset V) (f : V → Fin (t+1)) (hs : s.card < t+1) :
    vacant s f ∉ s.image f := by
  have h : (univ \ s.image f).Nonempty := by
    by_contra no
    have sub : univ ⊆ s.image f := by
      intro i hi
      by_contra miss
      exact no ⟨i,mem_sdiff.mpr ⟨hi,miss⟩⟩
    have le := (card_le_card sub).trans card_image_le
    rw [card_univ,Fintype.card_fin] at le
    exact (not_le.mpr hs) le
  simp only [vacant,dif_pos h]
  exact (mem_sdiff.mp (min'_mem _ h)).2

theorem restore_fits (s : Finset V) (v : V) (f : V → Fin (t+1))
    (hv : v ∈ s) (hs : s.card ≤ t+1) (fit : InjectiveOnBag (s.erase v) f) :
    InjectiveOnBag s (restore (s.erase v) f v) := by
  have small : (s.erase v).card < t+1 := by
    rw [card_erase_of_mem hv]
    omega
  have free := vacant_free (s.erase v) f small
  intro x hx y hy eq
  by_cases h : x = v
  · by_cases k : y = v
    · exact h.trans k.symm
    · simp only [restore,if_pos h,if_neg k] at eq
      exact (free (mem_image.mpr ⟨y,mem_erase.mpr ⟨k,hy⟩,eq.symm⟩)).elim
  · by_cases k : y = v
    · simp only [restore,if_neg h,if_pos k] at eq
      exact (free (mem_image.mpr ⟨x,mem_erase.mpr ⟨h,hx⟩,eq⟩)).elim
    · simp only [restore,if_neg h,if_neg k] at eq
      exact fit x (mem_erase.mpr ⟨h,hx⟩) y (mem_erase.mpr ⟨k,hy⟩) eq

/-- Check the numbering on every bag, passing the very same assignment
down both join arcs. Only descent through a forget changes an assignment. -/
def Wired : NiceTD V → (V → Fin (t+1)) → Prop
  | .leaf, _ => True
  | .introV v c, f => InjectiveOnBag (insert v c.bag) f ∧ Wired c f
  | .forgetV v c, f =>
    let g := restore (c.bag.erase v) f v
    (∀ x ∈ c.bag.erase v, g x = f x) ∧ InjectiveOnBag c.bag g ∧ Wired c g
  | .introE u v c, f => f u ≠ f v ∧ InjectiveOnBag c.bag f ∧ Wired c f
  | .join l r, f => InjectiveOnBag l.bag f ∧ InjectiveOnBag r.bag f ∧ Wired l f ∧ Wired r f

theorem wired {td : NiceTD V} (h : td.SubtreeValid G t)
    (f : V → Fin (t+1)) (fit : InjectiveOnBag td.bag f) : Wired td f := by
  induction td generalizing f with
  | leaf => trivial
  | introV v c ih =>
    exact ⟨fit,ih h.2.2 f (fun x hx y hy =>
      fit x (mem_insert_of_mem hx) y (mem_insert_of_mem hy))⟩
  | forgetV v c ih =>
    have child := restore_fits c.bag v f h.1 (NiceTD.bag_card_le h.2) fit
    exact ⟨fun x hx => if_neg (mem_erase.mp hx).1,child,ih h.2 _ child⟩
  | introE u v c ih =>
    exact ⟨fun e => G.ne_of_adj h.1 (fit u h.2.1 v h.2.2.1 e),
      fit,ih h.2.2.2.2 f fit⟩
  | join l r hl hr =>
    have other : InjectiveOnBag r.bag f := by rw [← h.1]; exact fit
    exact ⟨fit,other,hl h.2.2.2.1 f fit,hr h.2.2.2.2 f other⟩

structure Input (V : Type) where
  required : Finset (Sym2 V)
  allowed : Finset (Sym2 V)
  weight : Sym2 V → ℤ

/-- Compile downwards from the empty root. An edge always has a node,
irrespective of the two masks. -/
def schedule (a : Input V) : NiceTD V → (V → Fin (t+1)) → Tree (t+1)
  | .leaf, _ => .empty
  | .introV v c, f => .add (f v) (schedule a c f)
  | .forgetV v c, f =>
    let g := restore (c.bag.erase v) f v
    .drop (g v) (schedule a c g)
  | .introE u v c, f => .edge (f u) (f v) (decide (s(u,v) ∈ a.required))
      (decide (s(u,v) ∈ a.allowed)) (a.weight s(u,v)) (schedule a c f)
  | .join l r, f => .join (schedule a l f) (schedule a r f)

def instructions (a : Input V) (t : ℕ) (td : NiceTD V) : Tree (t+1) :=
  schedule a td (fun _ => 0)

theorem schedule_nodes (a : Input V) (td : NiceTD V) (f : V → Fin (t+1)) :
    total (fun _ => 1) (schedule a td f) = td.nodeCount := by
  induction td generalizing f <;> simp_all only [schedule,total,NiceTD.nodeCount]

def edgeCost {b : ℕ} (cost : Bool → Bool → ℤ → ℕ) : Tree b → ℕ
  | .edge _ _ r d w _ => cost r d w
  | _ => 0

/-- The actual masks and weights are counted once per introduced edge.
No ordering of the endpoints is imposed on the input functions. -/
theorem schedule_edges (a : Input V) (cost : Bool → Bool → ℤ → ℕ)
    {td : NiceTD V} (h : td.SubtreeValid G t) (f : V → Fin (t+1)) :
    total (edgeCost cost) (schedule a td f) =
      ∑ e ∈ td.introEdges, cost (decide (e ∈ a.required)) (decide (e ∈ a.allowed)) (a.weight e) := by
  induction td generalizing f with
  | leaf => simp [schedule,total,edgeCost,NiceTD.introEdges]
  | introV v c ih => simpa [schedule,total,edgeCost,NiceTD.introEdges] using ih h.2.2 f
  | forgetV v c ih =>
    simpa [schedule,total,edgeCost,NiceTD.introEdges] using ih h.2 (restore (c.bag.erase v) f v)
  | introE u v c ih =>
    rw [schedule,total,edgeCost,ih h.2.2.2.2,NiceTD.introEdges,sum_insert h.2.2.2.1,add_comm]
  | join l r hl hr =>
    rw [schedule,total,edgeCost,add_zero,hl h.2.2.2.1,hr h.2.2.2.2,
      NiceTD.introEdges,sum_union h.2.2.1]

theorem root_fits {td : NiceTD V} (h : td.RootValid G t) :
    InjectiveOnBag td.bag (fun _ => (0 : Fin (t+1))) := by
  rw [h.2.1]
  simp [InjectiveOnBag]

theorem scheduled_visits {R : Type} [CommRing R] (X : R) (a : Input V)
    {td : NiceTD V} (h : td.RootValid G t) :
    Wired td (fun _ => (0 : Fin (t+1))) ∧
    total (localVisits X) (instructions a t td) ≤
      td.nodeCount * (states (t+1) * (states (t+1) * branches (t+1))) := by
  refine ⟨wired h.1 _ (root_fits h),?_⟩
  simpa only [instructions,schedule_nodes] using visits_bound X (instructions a t td)

end URMForestLift.Reduction.Summary.Bits.Program
#print axioms URMForestLift.Reduction.Summary.Bits.Program.vacant_free
#print axioms URMForestLift.Reduction.Summary.Bits.Program.restore_fits
#print axioms URMForestLift.Reduction.Summary.Bits.Program.wired
#print axioms URMForestLift.Reduction.Summary.Bits.Program.schedule_nodes
#print axioms URMForestLift.Reduction.Summary.Bits.Program.schedule_edges
#print axioms URMForestLift.Reduction.Summary.Bits.Program.root_fits
#print axioms URMForestLift.Reduction.Summary.Bits.Program.scheduled_visits
