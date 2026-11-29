import Mathlib

set_option linter.deprecated false
namespace URMCliquePorts

variable {V : Type*} [DecidableEq V]

structure IsMatching (G : V → V → Prop) (p : V → V) : Prop where
  inv : Function.Involutive p
  ne : ∀ x, p x ≠ x
  edge : ∀ x, G x (p x)

def conjugateSwap (p : V → V) (u v : V) (x : V) : V :=
  Equiv.swap u v (p (Equiv.swap u v x))

theorem conjugateSwapMatching {G : V → V → Prop} (hG : Symmetric G)
    {p : V → V} (hp : IsMatching G p) {u v : V} (_huv : u ≠ v)
    (hpuu : p u ≠ u) (hpuv : p u ≠ v)
    (hpvu : p v ≠ u) (hpvv : p v ≠ v)
    (hcrossU : G u (p v)) (hcrossV : G v (p u)) :
    IsMatching G (conjugateSwap p u v) := by
  constructor
  · intro x
    simp only [conjugateSwap, Equiv.swap_apply_self]; rw [hp.inv]; simp
  · intro x hx
    apply hp.ne (Equiv.swap u v x)
    have hh := congrArg (Equiv.swap u v) hx
    simpa [conjugateSwap] using hh
  · intro x
    by_cases hxu : x = u
    · subst x
      simpa [conjugateSwap, Equiv.swap_apply_of_ne_of_ne hpvu hpvv] using hcrossU
    by_cases hxv : x = v
    · subst x
      simpa [conjugateSwap, Equiv.swap_apply_of_ne_of_ne hpuu hpuv] using hcrossV
    have hswap : Equiv.swap u v x = x := Equiv.swap_apply_of_ne_of_ne hxu hxv
    by_cases hyu : p x = u
    · have hx : x = p u := by rw [← hyu, hp.inv]
      simpa [conjugateSwap, hswap, hyu, hx, Equiv.swap_apply_of_ne_of_ne hpuu hpuv, hp.inv u] using hG hcrossV
    by_cases hyv : p x = v
    · have hx : x = p v := by rw [← hyv, hp.inv]
      simpa [conjugateSwap, hswap, hyv, hx, Equiv.swap_apply_of_ne_of_ne hpvu hpvv, hp.inv v] using hG hcrossU
    · simpa [conjugateSwap, hswap, Equiv.swap_apply_of_ne_of_ne hyu hyv] using hp.edge x

theorem twin_ports {G : V → V → Prop} (hG : Symmetric G)
    {p : V → V} (hp : IsMatching G p)
    (unique : ∀ q, IsMatching G q → q = p)
    (inside : Set V) {u v : V} (hu : u ∈ inside) (hv : v ∈ inside)
    (hpu : p u ∉ inside) (hpv : p v ∉ inside)
    (twins : ∀ w ∉ inside, G u w ↔ G v w) : u = v := by
  by_contra huv
  have puu : p u ≠ u := fun h => hpu (by rw [h]; exact hu)
  have puv : p u ≠ v := fun h => hpu (h ▸ hv)
  have pvu : p v ≠ u := fun h => hpv (h ▸ hu)
  have pvv : p v ≠ v := fun h => hpv (by rw [h]; exact hv)
  have hm := conjugateSwapMatching hG hp huv puu puv pvu pvv
    ((twins (p v) hpv).mpr (hp.edge v)) ((twins (p u) hpu).mp (hp.edge u))
  have h := congrFun (unique _ hm) u
  have heq : p v = p u := by
    simpa [conjugateSwap, Equiv.swap_apply_of_ne_of_ne pvu pvv] using h
  exact huv (hp.inv.injective heq.symm)

/-- At most one active vertex in a single outside-neighborhood class
can have its partner outside. -/
theorem twin_class_subsingleton {G : V → V → Prop} (hG : Symmetric G)
    {p : V → V} (hp : IsMatching G p)
    (unique : ∀ q, IsMatching G q → q = p)
    (inside cls : Set V) (hc : cls ⊆ inside)
    (ht : ∀ u ∈ cls, ∀ v ∈ cls, ∀ w ∉ inside, G u w ↔ G v w) :
    Set.Subsingleton {u | u ∈ cls ∧ p u ∉ inside} := by
  intro u hu v hv
  exact twin_ports hG hp unique inside (hc hu.1) (hc hv.1) hu.2 hv.2 (ht u hu.1 v hv.1)

#print axioms conjugateSwapMatching
#print axioms twin_ports
#print axioms twin_class_subsingleton

/-- Any supplied finite set of crossing matched endpoints has cardinality
at most the number of outside-neighborhood labels. -/
theorem ports_card_le {L : Type*} [Fintype L] {G : V → V → Prop} (hG : Symmetric G)
    {p : V → V} (hp : IsMatching G p)
    (unique : ∀ q, IsMatching G q → q = p)
    (inside : Set V) (label : V → L) (ports : Finset V)
    (hin : ∀ u ∈ ports, u ∈ inside)
    (hout : ∀ u ∈ ports, p u ∉ inside)
    (twins : ∀ u v, u ∈ inside → v ∈ inside → label u = label v →
      ∀ w ∉ inside, G u w ↔ G v w) : ports.card ≤ Fintype.card L := by
  classical
  have h : Set.InjOn label (↑ports : Set V) := by
    intro u hu v hv huv
    exact twin_ports hG hp unique inside (hin u hu) (hin v hv)
      (hout u hu) (hout v hv) (twins u v (hin u hu) (hin v hv) huv)
  rw [← Finset.card_image_of_injOn h]
  exact Finset.card_le_univ _

#print axioms ports_card_le
end URMCliquePorts
