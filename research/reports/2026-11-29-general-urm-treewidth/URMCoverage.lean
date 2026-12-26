import URMSchedule
import URMContributions

namespace URMForestLift.Reduction.Summary.Bits.Program
open URMTreewidth Finset
variable {V : Type} [DecidableEq V] [Fintype V] {t : ℕ} {G : SimpleGraph V}
    {s : Finset V} {f : V → Fin (t+1)} {M N : Finset (Sym2 V)}
    {d e : Fin (t+1) → Bool}

/-- This describes every slot, including slots not currently assigned. -/
def Covers (s : Finset V) (f : V → Fin (t+1)) (M : Finset (Sym2 V))
    (d : Fin (t+1) → Bool) :=
  ∀ i, d i = true ↔ ∃ x ∈ s, f x = i ∧ x ∈ satVerts M

theorem Covers.at_vertex (h : Covers s f M d) (fit : InjectiveOnBag s f) {x : V} (hx : x ∈ s) :
    d (f x) = true ↔ x ∈ satVerts M := by
  rw [h (f x)]
  refine ⟨?_,fun hm => ⟨x,hx,rfl,hm⟩⟩
  rintro ⟨y,hy,eq,hm⟩
  exact fit y hy x hx eq ▸ hm

theorem Covers.add (h : Covers s f M d) {x : V} (free : x ∉ satVerts M) :
    Covers (insert x s) f M d := by
  intro i
  rw [h i]
  constructor
  · rintro ⟨y,hy,eq,hm⟩
    exact ⟨y,mem_insert_of_mem hy,eq,hm⟩
  · rintro ⟨y,hy,eq,hm⟩
    rcases mem_insert.mp hy with rfl|old
    · exact (free hm).elim
    · exact ⟨y,old,eq,hm⟩

theorem Covers.drop {x : V} {g : V → Fin (t+1)}
    (h : Covers s g M d) (fit : InjectiveOnBag s g) (hx : x ∈ s)
    (same : ∀ y ∈ s.erase x, g y = f y) :
    Covers (s.erase x) f M (Forget.clear (g x) d) := by
  intro i
  constructor
  · intro hit
    have ne : i ≠ g x := by
      rintro rfl
      simp [Forget.clear] at hit
    rw [Forget.clear,if_neg ne,h i] at hit
    obtain ⟨y,hy,eq,hm⟩ := hit
    have out : y ∈ s.erase x := mem_erase.mpr ⟨fun k => ne (eq.symm.trans (congrArg g k)),hy⟩
    exact ⟨y,out,(same y out).symm.trans eq,hm⟩
  · rintro ⟨y,hy,rfl,hm⟩
    obtain ⟨ne,inside⟩ := mem_erase.mp hy
    have diff : f y ≠ g x := fun k => ne (fit y inside x hx ((same y hy).trans k))
    rw [Forget.clear,if_neg diff,h (f y)]
    exact ⟨y,inside,same y hy,hm⟩

theorem Covers.choose (u : State (t+1)) (h : Covers s f M (coverage u)) {x y : V}
    (hx : x ∈ s) (hy : y ∈ s) :
    Covers s f (insert s(x,y) M) (Edge.covered u.2.2 (f x) (f y) true) := by
  intro i
  rw [Edge.cover_exact,satVerts_insert_pair]
  change (coverage u i = true ∨ true = true ∧ (i = f x ∨ i = f y)) ↔ _
  rw [h i]
  constructor
  · rintro (⟨v,hv,eq,hm⟩ | ⟨_,eq|eq⟩)
    · exact ⟨v,hv,eq,mem_insert_of_mem (mem_insert_of_mem hm)⟩
    · exact ⟨x,hx,eq.symm,mem_insert_self _ _⟩
    · exact ⟨y,hy,eq.symm,mem_insert_of_mem (mem_insert_self _ _)⟩
  · rintro ⟨v,hv,eq,hm⟩
    rw [mem_insert,mem_insert] at hm
    rcases hm with rfl|rfl|hm
    · exact .inr ⟨rfl,.inl eq.symm⟩
    · exact .inr ⟨rfl,.inr eq.symm⟩
    · exact .inl ⟨v,hv,eq,hm⟩

theorem Covers.merge (l : Covers s f M d) (r : Covers s f N e) :
    Covers s f (M ∪ N) (fun i => d i || e i) := by
  intro i
  simp only [Bool.or_eq_true,l i,r i,satVerts_union,mem_union]
  constructor
  · rintro (⟨x,hx,eq,hm⟩|⟨x,hx,eq,hn⟩)
    · exact ⟨x,hx,eq,.inl hm⟩
    · exact ⟨x,hx,eq,.inr hn⟩
  · rintro ⟨x,hx,eq,hm|hn⟩
    · exact .inl ⟨x,hx,eq,hm⟩
    · exact .inr ⟨x,hx,eq,hn⟩

theorem saturated_inside {td : NiceTD V} (valid : td.SubtreeValid G t)
    (sub : M ⊆ td.introEdges) : satVerts M ⊆ td.allVerts := by
  intro v hv
  obtain ⟨a,ha,hv⟩ := mem_satVerts.mp hv
  induction a using Sym2.ind with
  | _ x y =>
    have ends := NiceTD.endpoints_mem_allVerts valid (sub ha)
    rcases Sym2.mem_iff.mp hv with rfl|rfl
    · exact ends.1
    · exact ends.2

theorem separated {l r : NiceTD V} (valid : (NiceTD.join l r).SubtreeValid G t)
    (fit : InjectiveOnBag l.bag f) (left : M ⊆ l.introEdges) (right : N ⊆ r.introEdges)
    (hl : Covers l.bag f M d) (hr : Covers r.bag f N e)
    (test : ∀ i, d i = true → e i = false) : Disjoint (satVerts M) (satVerts N) := by
  rw [disjoint_left]
  intro x hx hy
  have mem := valid.2.1 (mem_inter.mpr
    ⟨saturated_inside valid.2.2.2.1 left hx,saturated_inside valid.2.2.2.2 right hy⟩)
  rw [← valid.1] at hr
  exact Bool.false_ne_true ((test _ ((hl.at_vertex fit mem).mpr hx)).symm.trans
    ((hr.at_vertex fit mem).mpr hy))

theorem matching_insert {x y : V} (adj : G.Adj x y) (h : IsMatching G M)
    (hx : x ∉ satVerts M) (hy : y ∉ satVerts M) : IsMatching G (insert s(x,y) M) := by
  have single : IsMatching G {s(x,y)} := by
    refine ⟨?_,?_⟩
    · intro i hi
      rw [mem_singleton.mp hi]
      exact G.mem_edgeSet.mpr adj
    · intro i hi j hj ne
      exact (ne ((mem_singleton.mp hi).trans (mem_singleton.mp hj).symm)).elim
  have dis : Disjoint (satVerts {s(x,y)}) (satVerts M) := by
    rw [disjoint_left]
    intro z hz
    obtain ⟨a,ha,hz⟩ := mem_satVerts.mp hz
    rw [mem_singleton.mp ha,Sym2.mem_iff] at hz
    rcases hz with rfl|rfl
    · exact hx
    · exact hy
  simpa using single.union h dis

end URMForestLift.Reduction.Summary.Bits.Program
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Covers.at_vertex
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Covers.add
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Covers.drop
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Covers.choose
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Covers.merge
#print axioms URMForestLift.Reduction.Summary.Bits.Program.saturated_inside
#print axioms URMForestLift.Reduction.Summary.Bits.Program.separated
#print axioms URMForestLift.Reduction.Summary.Bits.Program.matching_insert
