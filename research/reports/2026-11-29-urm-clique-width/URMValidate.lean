import URMEndpoints
import URMCensus

namespace URMPortEncoding.Machine
variable {V L : Type} [DecidableEq V] [DecidableEq L]

/-- Missing or ambiguous active partners default to self and fail the loop test. -/
def partner (A : Finset V) (d : Finset (V × V)) (x : A) : A :=
  if h : ∃ y : A, (x.val,y.val) ∈ d ∧ ∀ z : A, (x.val,z.val) ∈ d → z = y then
    Finset.choose (fun y : A => (x.val,y.val) ∈ d) Finset.univ
      (by simpa only [Finset.mem_univ,true_and] using (show ∃! y : A, (x.val,y.val) ∈ d from h))
  else x

variable (A : Finset V) (G : V → V → Prop) [DecidableRel G] (t : Term V L)

def readMate (rs : List (Finset (L × L))) := partner A (endpoints A t rs).1

def validate (rs : List (Finset (L × L))) : Bool :=
  let p := readMate A t rs
  decide ((∀ x, p (p x) = x) ∧ (∀ x, p x ≠ x) ∧ (∀ x : A, G x (p x)) ∧
    Monadic.test (fun x y : A => G x y) p Monadic.sentence Fin.elim0 Fin.elim0 = true ∧
    stream (extend A p) t = rs)

variable (ok : t.Valid) (sub : ↑A ⊆ t.support) (graph : G = t.edge)
    (sym : ∀ ⦃x y⦄, G x y → G y x)
include ok sub graph sym

theorem readMate_encode (p : A → A) (h : UniqueMate (fun x y : A => G x y) p) :
    readMate A t (stream (extend A p) t) = p := by
  subst G
  have inv := extend_inv h.1.inv
  have safe := evaluate_safe inv t ok _ (evaluate_active t ok sub sym h)
  obtain ⟨d,e,k⟩ := endpoints_spec A inv (extend_fixed h.1.ne) t ok safe []
  rw [List.append_nil] at e
  funext x
  have rel (y : A) : (x.val,y.val) ∈ d ↔ p x = y := by
    rw [k,extend_on]
    exact ⟨fun h => Subtype.ext h.2.2,fun h => ⟨sub x.property,sub y.property,congrArg Subtype.val h⟩⟩
  have one : ∃ y : A, (x.val,y.val) ∈ d ∧ ∀ z : A, (x.val,z.val) ∈ d → z = y :=
    ⟨p x,(rel _).mpr rfl,fun y hy => ((rel y).mp hy).symm⟩
  unfold readMate
  rw [e]
  simp only [partner,dite_eq_left one]
  exact ((rel _).mp (Finset.choose_spec (fun y : A => (x.val,y.val) ∈ d) Finset.univ (by simpa only [Finset.mem_univ,true_and] using (show ∃! y : A, (x.val,y.val) ∈ d from one))).2).symm

theorem validate_spec (rs : List (Finset (L × L))) (p : A → A) :
    validate A G t rs = true ∧ readMate A t rs = p ↔
    UniqueMate (fun x y : A => G x y) p ∧ stream (extend A p) t = rs := by
  simp only [validate,decide_eq_true_eq,Monadic.test_bridges]
  constructor
  · rintro ⟨⟨i,n,a,b,e⟩,rfl⟩
    exact ⟨unique_of_bridges ⟨i,n,a⟩ b,e⟩
  · rintro ⟨h,rfl⟩
    rw [readMate_encode A G t ok sub graph sym p h]
    exact ⟨⟨h.1.inv,h.1.ne,h.1.edge,bridges_of_unique h (fun _ _ e => sym e),rfl⟩,rfl⟩

end URMPortEncoding.Machine
