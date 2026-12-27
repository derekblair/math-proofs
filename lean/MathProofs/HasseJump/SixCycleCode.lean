import MathProofs.HasseJump.SixCycleWidth

/-! # Coding the six-cycle construction

An arc's position in the input list determines its two private pairs.
The computation scans the positions. The inverse numbering is used only
in the correctness proof.
-/

namespace HasseJump.SixCycle
open Finset HasseTreedepth Param URMTreewidth

abbrev Raw := ℕ × List (ℕ × ℕ)

/-- A loopless simple digraph in any arc order, with isolated vertices allowed. -/
structure Instance where
  n : ℕ
  edges : List (Fin n × Fin n)
  distinct : edges.Nodup
  loopless : ∀ e ∈ edges, e.1 ≠ e.2

namespace Instance

variable (x : Instance)

def raw : Raw := (x.n, x.edges.map fun e => (e.1.val,e.2.val))

theorem raw_injective : Function.Injective raw := by
  rintro ⟨n,l,nd,h⟩ ⟨m,r,ne,g⟩ eq
  simp only [raw,Prod.mk.injEq] at eq
  obtain ⟨hm,eq⟩ := eq
  subst m
  have inj : Function.Injective (fun e : Fin n × Fin n => (e.1.val,e.2.val)) :=
    fun _ _ he => Prod.ext (Fin.ext (congrArg Prod.fst he)) (Fin.ext (congrArg Prod.snd he))
  obtain rfl := List.map_injective_iff.mpr inj eq
  rfl

instance : Code Instance := Code.via raw raw_injective

def graph : Digraph (Fin x.n) where
  arcs := x.edges.toFinset
  loopless := fun e h => x.loopless e (List.mem_toFinset.mp h)

theorem arc_count : x.graph.arcs.card = x.edges.length :=
  List.toFinset_card_of_nodup x.distinct

theorem arc_bound : x.edges.length ≤ x.n * x.n := by
  rw [← x.arc_count]
  simpa only [Fintype.card_prod,Fintype.card_fin] using card_le_univ x.graph.arcs

def position (e : ↥x.graph.arcs) := x.edges.idxOf e.val

theorem position_lt (e : ↥x.graph.arcs) : x.position e < x.edges.length :=
  List.idxOf_lt_length_iff.mpr (List.mem_toFinset.mp e.property)

/-- Both the matrix and the interval assignment read the same numbered arc. -/
theorem edge_at (e : ↥x.graph.arcs) :
    x.raw.2.getD (x.position e) (0,0) = (e.val.1.val,e.val.2.val) := by
  unfold raw
  rw [getD_map _ _ (x.position_lt e)]
  have pos : x.edges.idxOf e.val < x.edges.length := x.position_lt e
  exact congrArg (fun f : Fin x.n × Fin x.n => (f.1.val,f.2.val)) (List.getElem_idxOf pos)

theorem position_injective : Function.Injective x.position := by
  intro e f h
  exact Subtype.ext ((List.idxOf_inj (List.mem_toFinset.mp e.property)).mp h)

/-- Original indices first, followed by the two indices of each directed arc. -/
def slot : Index x.graph → ℕ
  | .inl v => v.val
  | .inr (e,b) => x.n + 2 * x.position e + b.toNat

theorem slot_lt (i : Index x.graph) : x.slot i < x.n + 2 * x.edges.length := by
  rcases i with v | ⟨e,b⟩
  · rw [slot]
    omega
  · have := x.position_lt e
    cases b <;> simp only [slot,Bool.toNat_false,Bool.toNat_true] <;> omega

theorem slot_injective : Function.Injective x.slot := by
  rintro (u|⟨e,b⟩) (v|⟨f,c⟩) h
  · exact congrArg Sum.inl (Fin.ext h)
  · simp only [slot] at h
    omega
  · simp only [slot] at h
    omega
  · simp only [slot] at h
    have he : e = f := x.position_injective (by
      cases b <;> cases c <;> simp only [Bool.toNat_false,Bool.toNat_true] at h <;> omega)
    subst f
    have hb : b = c := by
      cases b <;> cases c <;> simp only [Bool.toNat_false,Bool.toNat_true] at h <;>
        first | rfl | omega
    rw [hb]

def number (v : Vertex x.graph) : Fin (2 * (x.n + 2 * x.edges.length)) :=
  ⟨2 * x.slot v.1 + v.2.toNat, by
    have := x.slot_lt v.1
    have : v.2.toNat ≤ 1 := by cases v.2 <;> decide
    omega⟩

theorem number_bijective : Function.Bijective x.number := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_,by rw [order_size,x.arc_count,Fintype.card_fin,Fintype.card_fin]; omega⟩
  rintro ⟨i,b⟩ ⟨j,c⟩ h
  have eq : 2 * x.slot i + b.toNat = 2 * x.slot j + c.toNat := congrArg Fin.val h
  have hb := Bool.toNat_le b
  have hc := Bool.toNat_le c
  have same : x.slot i = x.slot j := by omega
  have bit : b.toNat = c.toNat := by omega
  exact Prod.ext (x.slot_injective same) (by cases c <;> simpa using bit)

end Instance

/-- The four nondiagonal comparisons contributed by the arc at position k. -/
def through (r : Raw) (i j k : ℕ) : Bool :=
  let e := r.2.getD k (0,0)
  let a := r.1 + 2*k
  let b := a + 1
  (((decide (i = e.1) && decide (j = e.2)) ||
    (decide (i = e.1) && decide (j = a))) ||
    (decide (i = a) && decide (j = b))) ||
  (decide (i = b) && decide (j = e.2))

def cell (r : Raw) (i j : ℕ) : Bool :=
  decide (i % 2 = 0) && decide (j % 2 = 1) &&
    (decide (i / 2 = j / 2) || (List.range r.2.length).any (through r (i / 2) (j / 2)))

private def square (r : Raw) (m : ℕ) : PosetCode where
  N := 2 * (r.1 + 2 * m)
  lt i j := cell r i.val j.val

def matrix (r : Raw) := square r r.2.length

namespace Instance

variable (x : Instance)

/-- Use the typed length so that the vertex numbering applies directly. -/
def target := square x.raw x.edges.length

noncomputable def numbering : Vertex x.graph ≃ Fin x.target.N :=
  Equiv.ofBijective x.number x.number_bijective

theorem target_eq : x.target = matrix x.raw :=
  congrArg (square x.raw) (by simp [raw])

private theorem through_iff (i j : Index x.graph) (e : ↥x.graph.arcs) :
    through x.raw (x.slot i) (x.slot j) (x.position e) = true ↔
      (i = .inl e.val.1 ∧ j = .inl e.val.2) ∨
      (i = .inl e.val.1 ∧ j = .inr (e,false)) ∨
      (i = .inr (e,false) ∧ j = .inr (e,true)) ∨
      (i = .inr (e,true) ∧ j = .inl e.val.2) := by
  have lo : x.n + 2*x.position e = x.slot (.inr (e,false)) := rfl
  have hi : x.slot (.inr (e,false)) + 1 = x.slot (.inr (e,true)) := rfl
  have tail : e.val.1.val = x.slot (.inl e.val.1) := rfl
  have head : e.val.2.val = x.slot (.inl e.val.2) := rfl
  simp only [through,x.edge_at e,show x.raw.1 = x.n from rfl,hi,lo,tail,head,Bool.or_eq_true,
    Bool.and_eq_true,decide_eq_true_eq,x.slot_injective.eq_iff,or_assoc]

theorem scan_iff (i j : Index x.graph) :
    (List.range x.raw.2.length).any (through x.raw (x.slot i) (x.slot j)) = true ↔
      cross x.graph i j := by
  rw [List.any_eq_true]
  have len : x.raw.2.length = x.edges.length := by simp [raw]
  constructor
  · rintro ⟨k,hk,h⟩
    have lt : k < x.edges.length := by rw [← len]; exact List.mem_range.mp hk
    let e : ↥x.graph.arcs := ⟨x.edges[k],List.mem_toFinset.mpr (List.getElem_mem lt)⟩
    have pos : x.position e = k := x.distinct.idxOf_getElem _ lt
    exact ⟨e,(x.through_iff i j e).mp (by rw [pos]; exact h)⟩
  · rintro ⟨e,h⟩
    exact ⟨x.position e,List.mem_range.mpr (by rw [len]; exact x.position_lt e),
      (x.through_iff i j e).mpr h⟩

theorem rel_number (u v : Vertex x.graph) :
    x.target.rel (x.number u) (x.number v) ↔ rel x.graph u v := by
  have div (z : Vertex x.graph) : (x.number z).val / 2 = x.slot z.1 := by
    change (2 * x.slot z.1 + z.2.toNat) / 2 = _
    have : z.2.toNat ≤ 1 := by cases z.2 <;> decide
    omega
  have par (z : Vertex x.graph) : (x.number z).val % 2 = z.2.toNat := by
    change (2 * x.slot z.1 + z.2.toNat) % 2 = _
    have : z.2.toNat ≤ 1 := by cases z.2 <;> decide
    omega
  change cell x.raw (x.number u).val (x.number v).val = true ↔ LiftRel (cross x.graph) u v
  simp only [cell,par,div,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,
    x.slot_injective.eq_iff,x.scan_iff,LiftRel]
  rcases u with ⟨i,b⟩
  rcases v with ⟨j,c⟩
  cases b <;> cases c <;> simp

theorem rel_target (a b : Fin x.target.N) :
    x.target.rel a b ↔ rel x.graph (x.numbering.symm a) (x.numbering.symm b) := by
  have h : x.target.rel (x.numbering (x.numbering.symm a)) (x.numbering (x.numbering.symm b)) ↔
      rel x.graph (x.numbering.symm a) (x.numbering.symm b) := x.rel_number _ _
  rwa [Equiv.apply_symm_apply,Equiv.apply_symm_apply] at h

end Instance
end HasseJump.SixCycle
