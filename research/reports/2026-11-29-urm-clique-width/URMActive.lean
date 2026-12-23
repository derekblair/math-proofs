import URMAccept

namespace URMPortEncoding.Machine
open URMCliquePorts
variable {V L : Type*} [DecidableEq V] [DecidableEq L]

def extend (A : Finset V) (p : A → A) (x : V) : V :=
  if h : x ∈ A then (p ⟨x,h⟩).val else x

variable {A : Finset V} {p : A → A}

omit [DecidableEq L] in
theorem extend_on (p : A → A) (x : A) : extend A p x = (p x).val := by
  simp [extend,x.property]

theorem extend_inv (hp : Function.Involutive p) : Function.Involutive (extend A p) := by
  intro x
  by_cases hx : x ∈ A
  · change extend A p (extend A p (⟨x,hx⟩ : A).val) = x
    rw [extend_on,extend_on,hp]
  · simp [extend,hx]

theorem extend_fixed (ne : ∀ x, p x ≠ x) (x : V) :
    extend A p x = x ↔ x ∉ A := by
  by_cases hx : x ∈ A
  · exact iff_of_false (fun eq => ne ⟨x,hx⟩ (Subtype.ext
      ((extend_on p ⟨x,hx⟩).symm.trans eq))) (fun h => h hx)
  · simp [extend,hx]

theorem evaluate_active (t : Term V L) (ok : t.Valid) (sub : ↑A ⊆ t.support)
    (sym : ∀ ⦃x y⦄, t.edge x y → t.edge y x)
    (h : UniqueMate (fun x y : A => t.edge x y) p) :
    evaluate (extend A p) t = some ∅ := by
  have safe : Safe (extend A p) t := by
    apply safe_of_ports _ _ ok
    intro S a c x hx y hy eq
    have active (z : V) (hz : OpenAt (extend A p) S z) : z ∈ A := by
      by_contra n
      exact hz.2 (by rw [(extend_fixed h.1.ne z).mpr n]; exact hz.1)
    let u : A := ⟨x,active x hx⟩
    let v : A := ⟨y,active y hy⟩
    have hu : (p u).val ∉ S := by rw [← extend_on]; exact hx.2
    have hv : (p v).val ∉ S := by rw [← extend_on]; exact hy.2
    have e : u = v := twin_ports (fun _ _ k => sym k) h.1 h.2
      {z : A | z.val ∈ S} hx.1 hy.1 hu hv
      (fun w hw => (outside c hx.1 hy.1 eq).2.2.2 w (sub w.property) hw)
    exact congrArg Subtype.val e
  have inv := extend_inv h.1.inv
  obtain ⟨w,out⟩ := evaluate_complete _ inv t ok safe
  have state := evaluate_sound _ inv t ok w out
  have empty : w = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro i hi
    obtain ⟨x,hx,_⟩ := (state.2 i).mp hi
    apply hx.2
    by_cases ha : x ∈ A
    · rw [show extend A p x = _ from extend_on p ⟨x,ha⟩]
      exact sub (p ⟨x,ha⟩).property
    · rw [(extend_fixed h.1.ne x).mpr ha]
      exact hx.1
  rwa [empty] at out

/-- Search on the covered subtype. All graph and set quantifiers
range over this subtype, while the port evaluator sees the original term. -/
def acceptedOn (A : Finset V) (G : V → V → Prop) [DecidableRel G]
    (t : Term V L) (rs : List (Finset (L × L))) : Finset (A → A) :=
  Finset.univ.filter fun q => (∀ x, q (q x) = x) ∧ (∀ x, q x ≠ x) ∧
    (∀ x : A, G x (q x)) ∧
    Monadic.test (fun x y : A => G x y) q Monadic.sentence Fin.elim0 Fin.elim0 = true ∧
    evaluate (extend A q) t = some ∅ ∧ stream (extend A q) t = rs

theorem acceptedOn_spec (G : V → V → Prop) [DecidableRel G] (t : Term V L)
    (ok : t.Valid) (sub : ↑A ⊆ t.support) (graph : G = t.edge)
    (sym : ∀ ⦃x y⦄, G x y → G y x) (rs : List (Finset (L × L))) :
    p ∈ acceptedOn A G t rs ↔
      UniqueMate (fun x y : A => G x y) p ∧ stream (extend A p) t = rs := by
  subst G
  simp only [acceptedOn,Finset.mem_filter,Finset.mem_univ,true_and,Monadic.test_bridges]
  constructor
  · rintro ⟨inv,ne,adj,b,_,eq⟩
    exact ⟨unique_of_bridges ⟨inv,ne,adj⟩ b,eq⟩
  · rintro ⟨h,eq⟩
    exact ⟨h.1.inv,h.1.ne,h.1.edge,bridges_of_unique h (fun _ _ e => sym e),
      evaluate_active t ok sub sym h,eq⟩

end URMPortEncoding.Machine
