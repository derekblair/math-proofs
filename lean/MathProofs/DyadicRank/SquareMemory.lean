import MathProofs.DyadicRank.ProjectionFrames

/-! Word-addressed square buffers. Each write computes its value from the
current array. A reader may use any locations outside the destination.
No initialization or clearing of the scratch area is assumed. -/
namespace DyadicRank.Shared.Ram
open Matrix SevenProduct
abbrev Mem := Array ℕ
abbrev View (d : ℕ) := Mem → Sq ℕ d

variable {a b c : Mem} {d l h u v z : ℕ}

/-- The half-open interval [l,h) contains every possibly changed cell. -/
structure Change (l h : ℕ) (a b : Mem) : Prop where
  size : b.size = a.size
  same : ∀ i : ℕ, i < l ∨ h ≤ i → b[i]? = a[i]?

theorem Change.refl (l h : ℕ) (a : Mem) : Change l h a a := ⟨rfl,fun _ _ => rfl⟩

theorem Change.widen (e : Change l h a b) (hl : u ≤ l) (hh : h ≤ v) : Change u v a b :=
  ⟨e.size,fun i hi => e.same i (by omega)⟩

theorem Change.trans (e : Change l h a b) (f : Change l h b c) : Change l h a c :=
  ⟨f.size.trans e.size,fun i hi => (f.same i hi).trans (e.same i hi)⟩

/-- The value depends only on words below the stack cursor. -/
def Below (z : ℕ) (A : View d) : Prop :=
  ∀ ⦃a b : Mem⦄ ⦃h : ℕ⦄, Change z h a b → A b = A a

theorem Below.mono {A : View d} (e : Below z A) (hz : z ≤ u) : Below u A :=
  by intro a b h f; exact e (f.widen hz le_rfl)

def index (d : ℕ) : Fin d × Fin d ≃ Fin (d^2) :=
  finProdFinEquiv.trans (finCongr (sq d).symm)

def load (d z : ℕ) : View d := fun a =>
  of fun i j => a[z + (index d (i,j)).val]?.getD 0

theorem load_eq (e : Change l h a b) (hz : z + d^2 ≤ l ∨ h ≤ z) :
    load d z b = load d z a := by
  ext i j
  have hi := (index d (i,j)).isLt
  simp only [load,of_apply,e.same (z + (index d (i,j)).val) (by omega)]

theorem load_below (hz : z + d^2 ≤ u) : Below u (load d z) :=
  by intro a b h e; exact load_eq e (Or.inl hz)

/-- Emit the first k cells in increasing order. The caller proves that
the final address fits, so no setIfInBounds can silently drop a write. -/
def emit (z : ℕ) (f : Mem → ℕ → ℕ) (a : Mem) : ℕ → Mem
  | 0 => a
  | k+1 =>
    let b := emit z f a k
    b.setIfInBounds (z+k) (f b k)

theorem emit_spec (f : Mem → ℕ → ℕ) (g : ℕ → ℕ) (k : ℕ)
    (hc : z + k ≤ a.size)
    (hf : ∀ b, Change z (z+k) a b → ∀ i < k, f b i = g i) :
    Change z (z+k) a (emit z f a k) ∧
      ∀ i < k, (emit z f a k)[z+i]? = some (g i) := by
  induction k with
  | zero => exact ⟨Change.refl _ _ _,fun i hi => by omega⟩
  | succ k ih =>
    obtain ⟨e,r⟩ := ih (by omega) (fun b t i hi =>
      hf b (t.widen le_rfl (by omega)) i (by omega))
    have hw : z+k < (emit z f a k).size := by rw [e.size]; omega
    have he := hf _ (e.widen le_rfl (by omega)) k (by omega)
    rw [emit]
    refine ⟨⟨by rw [Array.size_setIfInBounds,e.size],?_⟩,?_⟩
    · intro i hi
      have h₂ := e.same i (by omega)
      rw [Array.getElem?_setIfInBounds,ite_eq_left hw]
      split <;> first | exact h₂ | omega
    · intro i hi
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|hlt
      · simp [Array.getElem?_setIfInBounds,hw,he]
      · rw [Array.getElem?_setIfInBounds,ite_eq_left hw]
        split <;> first | exact r i hlt | omega

def cell (M : Sq ℕ d) (i : ℕ) :=
  if hi : i < d^2 then
    let p := (index d).symm ⟨i,hi⟩
    M p.1 p.2
  else 0

def store (z : ℕ) (A : View d) (a : Mem) :=
  emit z (fun b => cell (A b)) a (d^2)

theorem store_spec (A : View d) (M : Sq ℕ d) (hc : z+d^2 ≤ a.size)
    (ha : ∀ b, Change z (z+d^2) a b → A b = M) :
    Change z (z+d^2) a (store z A a) ∧ load d z (store z A a) = M := by
  obtain ⟨e,r⟩ := emit_spec (fun b => cell (A b)) (cell M) _ hc
    (fun b hb i _ => congrArg (fun X => cell X i) (ha b hb))
  refine ⟨e,?_⟩
  ext i j
  have hi := (index d (i,j)).isLt
  simp only [load,of_apply,store,r _ hi,Option.getD_some,cell,dite_eq_left hi,
    Fin.eta,Equiv.symm_apply_apply]

/-- A recursive job first uses scratch and then writes its destination.
In particular the gap between them is protected even on return. -/
def Produces (out z top : ℕ) (a b : Mem) (M : Sq ℕ d) : Prop :=
  (∃ u, Change z top a u ∧ Change out (out+d^2) u b) ∧ load d out b = M

theorem Produces.changes {out top : ℕ} {M : Sq ℕ d} (e : Produces out z top a b M)
    (hl : l ≤ out) (ho : out+d^2 ≤ z) (hh : top ≤ h) (hz : z ≤ top) :
    Change l h a b := by
  obtain ⟨u,t,s⟩ := e.1
  exact (t.widen (by omega) hh).trans (s.widen hl (by omega))

end DyadicRank.Shared.Ram
