import URMProducerLength

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Producer
open Assembly Dense Cut.Census Finset

variable {α β : Type}

/-- In row x concatenate x with every word in its current suffix,
including x itself. No endpoint comparison or sorting pass is used. -/
def triangle : List α → List (α × α)
  | [] => []
  | x::xs => ((x::xs).map (Prod.mk x)) ++ triangle xs

theorem triangle_map (f : α → β) (xs : List α) :
    triangle (xs.map f) = (triangle xs).map (Prod.map f f) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons,triangle,ih,List.map_append,List.map_map,
      Function.comp_def,Prod.map] <;> rfl

variable {V : Type} [LinearOrder V]

theorem triangle_mem (xs : List V) (h : xs.Pairwise (· < ·)) (a b : V) :
    (a,b) ∈ triangle xs ↔ a ∈ xs ∧ b ∈ xs ∧ a ≤ b := by
  induction xs with
  | nil => simp [triangle]
  | cons x xs ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp h
    rw [triangle,List.mem_append,ih tail]
    constructor
    · rintro (p|⟨ha,hb,le⟩)
      · obtain ⟨j,hj,eq⟩ := List.mem_map.mp p
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
        refine ⟨by simp,hj,?_⟩
        exact (List.mem_cons.mp hj).elim (fun e => e.ge) (fun m => (head _ m).le)
      · exact ⟨List.mem_cons_of_mem _ ha,List.mem_cons_of_mem _ hb,le⟩
    · rintro ⟨ha,hb,le⟩
      rcases List.mem_cons.mp ha with rfl|aIn
      · exact .inl (List.mem_map.mpr ⟨b,hb,rfl⟩)
      · rcases List.mem_cons.mp hb with rfl|bIn
        · exact ((head _ aIn).not_ge le).elim
        · exact .inr ⟨aIn,bIn,le⟩

theorem triangle_order (xs : List V) (h : xs.Pairwise (· < ·)) :
    (triangle xs).Pairwise (fun p q => toLex p < toLex q) := by
  induction xs with
  | nil => simp [triangle]
  | cons x xs ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp h
    rw [triangle,List.pairwise_append,List.pairwise_map]
    refine ⟨h.imp (fun lt => Prod.Lex.toLex_lt_toLex.mpr (.inr ⟨rfl,lt⟩)),ih tail,?_⟩
    rintro p hp ⟨a,b⟩ hab
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hp
    exact Prod.Lex.toLex_lt_toLex.mpr (.inl (head a ((triangle_mem xs tail a b).mp hab).1))

variable [Fintype V]

def vertices (V : Type) [LinearOrder V] [Fintype V] :=
  List.ofFn (⇑((univ : Finset V).orderEmbOfFin rfl))

theorem vertices_order : (vertices V).Pairwise (· < ·) :=
  List.pairwise_ofFn.mpr (fun _ _ lt => ((univ : Finset V).orderEmbOfFin rfl).strictMono lt)

theorem vertices_mem (x : V) : x ∈ vertices V :=
  List.mem_ofFn.mpr ⟨vertexIndex x,
    URMForestLift.Reduction.Output.unindex univ ⟨x,mem_univ x⟩⟩

theorem triangle_eq :
    (triangle (vertices V)).map toLex = (ordered (allPairs V)).map edgeKey := by
  letI : LinearOrder (Sym2 V) := LinearOrder.lift' edgeKey edgeKey_injective
  have strict : StrictMono (edgeKey (V := V)) := fun _ _ lt => lt
  rw [ordered_asc,← asc_image (allPairs V) strict]
  have ord : ((triangle (vertices V)).map toLex).Pairwise (· < ·) := by
    rw [List.pairwise_map]
    exact triangle_order _ vertices_order
  apply asc_eq (ord.imp (fun h => h.le)) (ord.imp (fun h => h.ne))
  intro z
  constructor
  · intro hz
    obtain ⟨⟨a,b⟩,mem,rfl⟩ := List.mem_map.mp hz
    have le := ((triangle_mem _ vertices_order a b).mp mem).2.2
    refine mem_image.mpr ⟨s(a,b),allPairs_mem _,?_⟩
    change toLex (min a b,max a b) = _
    rw [min_eq_left le,max_eq_right le]
  · intro hz
    obtain ⟨e,_,rfl⟩ := mem_image.mp hz
    induction e using Sym2.ind with
    | _ x y =>
      refine List.mem_map.mpr ⟨(min x y,max x y),?_,rfl⟩
      exact (triangle_mem _ vertices_order _ _).mpr
        ⟨vertices_mem _,vertices_mem _,(min_le_left _ _).trans (le_max_left _ _)⟩

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Producer
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Producer.triangle_map
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Producer.triangle_mem
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Producer.triangle_order
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Producer.vertices_order
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Producer.vertices_mem
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Producer.triangle_eq
