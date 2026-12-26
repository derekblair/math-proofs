import MathProofs.HasseJump.ExtremaCaps
import MathProofs.HasseJump.RankMagnitude

/-! # Normalized extrema and their free slots -/
namespace HasseJump.Extrema
open Finset Sheets SignedBags URMTreewidth
open scoped Classical
noncomputable section

abbrev Pin (K : Type) := K × Bool
abbrev View (K : Type) := (Pin K → ℕ) × (Pin K → Prop)

variable {V K : Type} [DecidableEq K]

def norm (X : Finset (Pin K)) (u : Pin K → ℕ) (P : Pin K → Prop) : View K :=
  (rank (compress X u),fun i => i ∈ X ∧ P i)

theorem norm_eq {X : Finset (Pin K)} {u v : Pin K → ℕ} {P Q : Pin K → Prop}
    (s : Same X u v) (e : ∀ i ∈ X, P i ↔ Q i) :
    norm X u P = norm X v Q := by
  have h := (compress_eq (f := u) (compress X v)).mpr (s.trans (compressed X v))
  unfold norm
  rw [h]
  exact Prod.ext rfl (funext fun i => propext (and_congr_right (e i)))

def group (A : Finset V) (c : V → K) (k : K) := A.filter fun x => c x = k
def pins (A : Finset V) (c : V → K) := A.image c ×ˢ (univ : Finset Bool)

theorem present {A : Finset V} {c : V → K} {i : Pin K} :
    i ∈ pins A c ↔ (group A c i.1).Nonempty := by
  simp only [pins,mem_product,mem_image,mem_univ,and_true,group,Finset.Nonempty,mem_filter]

theorem within (A : Finset V) (c : V → K) (i : K) : group A c i ⊆ A :=
  filter_subset _ _

def Vacant (S : Arcs V) (d : Bool) (x : V) : Prop :=
  ∀ y, (if d then S x y else S y x) = false

def unused (A : Finset V) (c : V → K) (S : Arcs V) (f : V → ℕ) (i : Pin K) :=
  Ready (group A c i.1) i.2 f (Vacant S i.2)

variable [Nonempty V]

def witness (A : Finset V) (c : V → K) (f : V → ℕ) (i : Pin K) :=
  pick (group A c i.1) i.2 f

def view (A : Finset V) (c : V → K) (S : Arcs V) (f : V → ℕ) : View K :=
  norm (pins A c) (f ∘ witness A c f) (unused A c S f)

variable {A : Finset V} {c : V → K} {f g : V → ℕ} {S : Arcs V}

theorem witness_best {i : Pin K} (h : i ∈ pins A c) (f : V → ℕ) :
    Best (group A c i.1) i.2 f (witness A c f i) :=
  picked (present.mp h) _ _

theorem witness_mem {i : Pin K} (h : i ∈ pins A c) (f : V → ℕ) :
    witness A c f i ∈ A :=
  within _ _ _ (witness_best h f).1

theorem view_order (A : Finset V) (c : V → K) (S : Arcs V) (f : V → ℕ) :
    Same (pins A c) (f ∘ witness A c f) (view A c S f).1 := compressed _ _

theorem view_slot {i : Pin K} (h : i ∈ pins A c) :
    (view A c S f).2 i ↔ unused A c S f i := and_iff_right h

theorem view_order_of (S : Arcs V) (h : Same A f g) :
    Same (pins A c) (f ∘ witness A c g) (view A c S g).1 := by
  refine Same.trans ?_ (view_order A c S g)
  intro i hi j hj
  exact h _ (witness_mem hi g) _ (witness_mem hj g)

theorem view_eq (S : Arcs V) (h : Same A f g) :
    view A c S f = view A c S g := by
  apply norm_eq
  · have eq (i) (hi : i ∈ pins A c) :
        f (witness A c f i) = f (witness A c g i) :=
      (witness_best hi f).eq ((best_same (within _ _ _) h).mpr (witness_best hi g))
    intro i hi j hj
    simp only [Function.comp_apply,eq i hi,eq j hj]
    exact h _ (witness_mem hi g) _ (witness_mem hj g)
  · intro i _
    exact ready_same (within _ _ _) h (fun _ _ => Iff.rfl)

end
end HasseJump.Extrema
