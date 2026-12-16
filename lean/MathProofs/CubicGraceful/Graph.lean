import MathProofs.CubicGraceful.Imports

/-! Gracefulness of simple graphs. An edge is an unordered pair throughout. -/
namespace CubicGraceful
open SimpleGraph Function

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- The absolute difference of labels, independent of the order of endpoints. -/
def gap (f : V → ℕ) : Sym2 V → ℕ :=
  Sym2.lift ⟨fun x y => max (f x) (f y) - min (f x) (f y),
    fun x y => by dsimp only; rw [max_comm, min_comm]⟩

theorem gap_mk (f : V → ℕ) (x y : V) :
    gap f s(x,y) = max (f x) (f y) - min (f x) (f y) := rfl

def Labeling (G : SimpleGraph V) (f : V → ℕ) : Prop :=
  Injective f ∧ (∀ x, f x ≤ Nat.card G.edgeSet) ∧
  ∀ d : ℕ, 1 ≤ d → d ≤ Nat.card G.edgeSet → ∃! e : G.edgeSet, gap f e.val = d

def Graceful (G : SimpleGraph V) : Prop := ∃ f, Labeling G f

/-- A surjective edge list with successive differences 1 through m is
automatically a bijection, so m is the actual number of edges. -/
theorem labeling_of_list {m : ℕ} {f : V → ℕ} (inj : Injective f)
    (bound : ∀ x, f x ≤ m) (edges : Fin m → G.edgeSet) (onto : Surjective edges)
    (spec : ∀ i, gap f (edges i).val = i.val + 1) :
    Nat.card G.edgeSet = m ∧ Labeling G f := by
  have unique : Injective edges := by
    intro i j eq
    have h := spec i
    rw [eq, spec] at h
    exact Fin.ext (Nat.add_right_cancel h.symm)
  have count := (Nat.card_congr (Equiv.ofBijective edges ⟨unique,onto⟩)).symm.trans
    (Nat.card_fin m)
  refine ⟨count,inj,by rwa [count],?_⟩
  rw [count]
  intro d hd hm
  let i : Fin m := ⟨d - 1, by omega⟩
  have hi : i.val + 1 = d := Nat.sub_add_cancel hd
  refine ⟨edges i, (spec i).trans hi, ?_⟩
  intro e he
  obtain ⟨j,rfl⟩ := onto e
  exact congrArg edges (Fin.ext (Nat.add_right_cancel ((spec j).symm.trans (he.trans hi.symm))))

theorem Graceful.of_iso (iso : G ≃g H) (hh : Graceful H) : Graceful G := by
  obtain ⟨f,inj,hb,hd⟩ := hh
  have size := Nat.card_congr iso.mapEdgeSet
  refine ⟨f ∘ iso,inj.comp iso.injective,?_,?_⟩
  · intro v
    rw [size]
    exact hb _
  have eq (e : G.edgeSet) : gap (f ∘ iso) e.val = gap f (iso.mapEdgeSet e).val := by
    rcases e with ⟨e,he⟩
    induction e using Sym2.inductionOn with
    | _ x y => rfl
  rw [size]
  intro d pos bound
  obtain ⟨e,he,hu⟩ := hd d pos bound
  refine ⟨iso.mapEdgeSet.symm e,?_,?_⟩
  · dsimp only
    rw [eq, Equiv.apply_symm_apply, he]
  · intro e' he'
    apply iso.mapEdgeSet.injective
    rw [Equiv.apply_symm_apply]
    exact hu _ ((eq e').symm.trans he')

end CubicGraceful
