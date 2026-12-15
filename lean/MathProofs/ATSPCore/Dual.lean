import MathProofs.ATSPCore.Assignment

/-! Primal and dual certificates for a square signed assignment with
missing edges. The search also maintains rectangular partial matchings. -/
noncomputable section
namespace ATSPCore.Hungarian
open Finset
open scoped Classical
variable {V : Type}

abbrev Table (V : Type) := V → V → Option ℤ

def cost (w : Table V) (x y : V) := (w x y).getD 0

def Has (w : Table V) (R U : Finset V) :=
  ∃ f : V → V, Bij f R U ∧ ∀ x ∈ R, w x (f x) ≠ none

structure Dual (V : Type) where
  p : V → ℤ
  q : V → ℤ

def Feasible (w : Table V) (R U : Finset V) (d : Dual V) :=
  ∀ x ∈ R, ∀ y ∈ U, w x y ≠ none → d.p x + d.q y ≤ cost w x y

structure Tight (w : Table V) (D L : Finset V) (d : Dual V) (f : V → V) : Prop where
  bij : Bij f D L
  live : ∀ x ∈ D, w x (f x) ≠ none
  hit : ∀ x ∈ D, d.p x + d.q (f x) = cost w x (f x)

structure Plan (V : Type) where
  L : Finset V
  d : Dual V
  f : V → V

structure Good (w : Table V) (R U D : Finset V) (a : Plan V) : Prop where
  sub : a.L ⊆ U
  dual : Feasible w R U a.d
  tight : Tight w D a.L a.d a.f

variable {R U D L : Finset V} {d : Dual V} {f : V → V} {w : Table V} {a : Plan V}

lemma image_eq (b : Bij f D L) : D.image f = L := by
  ext y
  exact ⟨fun h => by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    exact b.into _ hx,fun h => mem_image.mpr (b.onto _ h)⟩

lemma size_eq (b : Bij f D L) : L.card = D.card := by
  rw [← image_eq b]
  exact card_image_of_injOn fun _ hx _ hy => b.inj _ hx _ hy

lemma sum_columns (b : Bij f D L) (q : V → ℤ) :
    (∑ x ∈ D, q (f x)) = ∑ y ∈ L, q y := by
  rw [← image_eq b,sum_image (fun _ hx _ hy => b.inj _ hx _ hy)]

lemma exact_cost {x y : V} (h : w x y ≠ none) : w x y = some (cost w x y) := by
  unfold cost
  cases he : w x y with
  | none => exact (h he).elim
  | some c => rfl

theorem optimum (h : Good w R U R a) (sq : R.card = U.card) (c : ℤ) :
    Perfect R U w c ↔ (∑ x ∈ R, cost w x (a.f x)) ≤ c := by
  have full : a.L = U :=
    eq_of_subset_of_card_le h.sub (by rw [size_eq h.tight.bij,sq])
  have b : Bij a.f R U := full ▸ h.tight.bij
  constructor
  · rintro ⟨f,t,bf,live,le⟩
    calc
      _ = ∑ x ∈ R, (a.d.p x + a.d.q (a.f x)) := sum_congr rfl fun x hx => (h.tight.hit _ hx).symm
      _ = ∑ x ∈ R, (a.d.p x + a.d.q (f x)) := by
        rw [sum_add_distrib,sum_add_distrib,sum_columns b,sum_columns bf]
      _ ≤ ∑ x ∈ R, t x := by
        apply sum_le_sum
        intro x hx
        have lt := h.dual _ hx _ (bf.into x hx) (by simp [live x hx])
        simpa [cost,live x hx] using lt
      _ ≤ c := le
  exact fun le => ⟨a.f,_,b,fun x hx => exact_cost (h.tight.live x hx),le⟩

/-- Each tree node stores a matching leaving that row free. Outside
the tree all these alternatives agree. -/
structure Tree (V : Type) where
  X : Finset V
  Y : Finset V
  d : Dual V
  alt : V → V → V

structure Inv (w : Table V) (R U D L : Finset V) (t : Tree V) : Prop where
  rows : t.X ⊆ D
  cols : t.Y ⊆ L
  size : t.X.card = t.Y.card + 1
  dual : Feasible w R U t.d
  tight : ∀ x ∈ t.X, Tight w (D.erase x) L t.d (t.alt x)
  tree : ∀ x ∈ t.X, ∀ u ∈ D.erase x, t.alt x u ∈ t.Y ↔ u ∈ t.X
  agree : ∀ x ∈ t.X, ∀ y ∈ t.X, ∀ u ∈ D, u ∉ t.X → t.alt x u = t.alt y u

def seed (a : Plan V) (x : V) : Tree V := ⟨{x},∅,a.d,fun _ => a.f⟩

theorem seed_inv (h : Good w R U D a) {x : V} (hx : x ∉ D) :
    Inv w R U (insert x D) a.L (seed a x) := by
  refine ⟨by simp [seed],by simp [seed],by simp [seed],h.dual,?_,?_,fun _ _ _ _ _ _ _ => rfl⟩
  · intro y hy
    obtain rfl := mem_singleton.mp hy
    simpa [seed,hx] using h.tight
  intro y hy u hu
  obtain rfl := mem_singleton.mp hy
  simp [seed,(mem_erase.mp hu).1]

end ATSPCore.Hungarian
