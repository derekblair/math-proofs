import URMIncLift
import URMCutRep

namespace URMForestLift.Reduction.Incidence
open Finset Summary.Bits Numbering
variable {Y U : Type} {t n j : ℕ}

def strip : Y ⊕ U → Option Y := Sum.elim some (fun _ => none)

theorem strip_pad (d : U → Option Y) (v : U) : strip (padded d v) = d v := by
  cases e : d v <;> simp [padded,e,strip]

open RowJoin

theorem slots {B : Finset Y} {f : Y → Fin (t+1)} {a : Fin (t+1) → Bool}
    {d : RowJoin.V (t+1) n j → Option Y}
    (inj : PartialInjection d) (fit : Program.InjectiveOnBag B f)
    (act : ∀ i, a i = true ↔ ∃ y ∈ B, f y = i)
    (slot : ∀ i, d (embed (t+1) n j (.inl i)) = fromBag B f i) :
    labels (terminals n j a) (padded d) = labels B (original Y (RowJoin.V (t+1) n j)) ∧
    ∀ v y, padded d v = Sum.inl y → (v ∈ bag (t+1) n j ↔ y ∈ B) := by
  let atBag := fun i => embed (t+1) n j (.inl i)
  have read (y) (h : y ∈ B) : padded d (atBag (f y)) = Sum.inl y := by
    have hit : d (atBag (f y)) = some y :=
      (slot _).trans ((fromBag_iff fit _ _).mpr ⟨h,rfl⟩)
    simp only [padded,hit,Option.elim]
  constructor
  · funext u
    apply propext
    constructor
    · rintro ⟨v,hv,rfl⟩
      obtain ⟨i,_,rfl⟩ := mem_image.mp (mem_filter.mp hv).1
      obtain ⟨y,hy,rfl⟩ := (act i).mp ((terminals_mem a i).mp hv)
      exact ⟨_,hy,(read _ hy).symm⟩
    · rintro ⟨y,hy,rfl⟩
      exact ⟨_,(terminals_mem a (f y)).mpr ((act _).mpr ⟨_,hy,rfl⟩),read y hy⟩
  · intro v y eq
    constructor
    · intro h
      obtain ⟨i,_,rfl⟩ := mem_image.mp h
      have got := strip_pad d (embed (t+1) n j (.inl i))
      rw [eq,slot] at got
      exact ((fromBag_iff fit _ _).mp got.symm).1
    · intro h
      exact mem_image.mpr ⟨f y,mem_univ _,padded_inj inj ((read y h).trans eq.symm)⟩

end URMForestLift.Reduction.Incidence

namespace URMForestLift.Reduction.Graph
open Finset Summary.Bits Numbering Incidence URMTreewidth
noncomputable section
variable {Y U : Type} [LinearOrder Y] [Fintype Y] [LinearOrder (Sym2 Y)]
    {t n m : ℕ} {f : Y → Fin (t+1)} {M : Finset (Sym2 Y)} {ρ : Y → ℚ}
    {td : NiceTD Y} {x : Row (t+1) n m}

theorem ready_slots (ready : Cut.Ready M td f x) (i) :
    x.1 i = true ↔ ∃ y ∈ boundary M td, f y = i := by
  constructor
  · intro h
    obtain ⟨v,hv⟩ := ready.cover i h
    exact ⟨v.val,v.property,hv⟩
  · rintro ⟨v,hv,rfl⟩
    exact ready.hit ⟨v,hv⟩

theorem row_of_display {p : Fin (t+1) → Y ⊕ U} {ψ : ℚ ↪o ℚ}
    (src : Source M ρ td)
    (bag : ∀ i, strip (p i) = fromBag (boundary M td) f i)
    (showing : Displays x ψ p src.reduced.tree (boundary M td) (original Y U) (data M ρ).weight) :
    ∃ D : RowMap src x f, ∀ i, (data M ρ).weight (D.name i).val = scaled ψ (segment x i) := by
  obtain ⟨u,e,hit⟩ := showing
  let read := inRow (boundary M td) f (fun i => (u i).val)
  have eq (v : Vertex (t+1) n) : strip (decodeAt p (original Y U) u v) = read v := by
    cases v with
    | inl i => exact bag i
    | inr i => rfl
  refine ⟨⟨u,e,?_⟩,fun i => (hit i).2.symm⟩
  intro i
  have both (a : Vertex (t+1) n × Vertex (t+1) n) :
      (a.map (decodeAt p (original Y U) u) (decodeAt p (original Y U) u)).map strip strip =
        a.map read read := Prod.ext (eq _) (eq _)
  have mapped := map_same (hit i).1 strip
  rw [both] at mapped
  exact mapped

end
end URMForestLift.Reduction.Graph
#print axioms URMForestLift.Reduction.Incidence.strip_pad
#print axioms URMForestLift.Reduction.Incidence.slots
#print axioms URMForestLift.Reduction.Graph.ready_slots
#print axioms URMForestLift.Reduction.Graph.row_of_display
