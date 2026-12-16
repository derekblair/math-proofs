import MathProofs.PolyspacePoset.TerminalProgram
import MathProofs.PolyspacePoset.PrintRoot

/-! Assemble initialization and all terminal requests with the
structural scan and singleton cases. The predicate pending lists
the exact input classes still delegated by this construction. -/
namespace PolyspacePoset.Store.Physical.Builder
open Machine Serial

variable {n : ℕ} {s : Machine.Matrix n} {p q : Prog} {u v : ℕ → ℕ}

def pending : Request s → Bool
  | .core _ (_+1) [_] _ _ => false
  | .core .. => true
  | .terminal .. => false
  | .scan _ [] _ _ => true
  | .scan _ (_::_) _ _ => false
  | .pick .. => true

def Eligible (r : Request (shape n)) :=
  r.good ∧ r.base+stepSize n ≤ dataLimit n

def Needed (p : Prog) (u : ℕ → ℕ) :=
  ∀ (n : ℕ) (r : Request (shape n)), Eligible r → pending r = true → Completes p r (u n)

def routes (p q : Prog) := splitTag p q p p

def routeCost (u v : ℕ → ℕ) (n : ℕ) :=
  1+(6*taskBits n (dataLimit n)+2+(u n+v n))

theorem route_poly (a : Poly u) (b : Poly v) : Poly (routeCost u v) :=
  (Poly.const 1).add ((((Poly.const 6).mul task_poly).add (.const 2)).add (a.add b))

theorem route_run (h : RightReady q v) (r : Request (shape n)) (g : Eligible r)
    (a : pending r = true → Completes p r (u n)) (e : covered r = false) :
    Completes (routes p q) r (routeCost u v n) := by
  have len := putTask_len g.1 (b := dataLimit n) (by have := g.2; omega)
  have d : 1+(fee (putTask r)+(u n+v n)) ≤ routeCost u v n := by
    unfold fee routeCost
    omega
  unfold Completes routes
  refine Runs.more ?_ d
  cases r with
  | core w k xs o b =>
    have m : pending (.core w k xs o b) = true := by
      cases k with
      | zero => rfl
      | succ k =>
        cases xs with
        | nil => rfl
        | cons x xs => cases xs with
          | nil => contradiction
          | cons => rfl
    exact split_run _ _ _ _ false false ([w]++putNat k++putDomain xs++putDomain o++putNat b)
      rfl ((show Runs p _ _ _ from a m).more (Nat.le_add_right ..))
  | terminal z l b =>
    cases l with
    | cons x xs => cases z <;> contradiction
    | nil =>
      cases z with
      | left => contradiction
      | right j x i =>
        have t := h n j x i b g.1 g.2
        exact split_run _ _ _ _ false true (putHalf (.right j x i)++putDomain ([] : DomainList (shape n))
          ++putNat b) rfl ((show Runs q _ _ _ from t).more (Nat.le_add_left ..))
  | scan c xs l b =>
    cases xs with
    | cons => contradiction
    | nil =>
      exact split_run _ _ _ _ true false (putKind c++putDomain ([] : DomainList (shape n))++
        putDomain l++putNat b) rfl ((show Runs p _ _ _ from a rfl).more (Nat.le_add_right ..))
  | pick f xs l b =>
    exact split_run _ _ _ _ true true (putFilter f++putDomain xs++putDomain l++putNat b)
      rfl ((show Runs p _ _ _ from a rfl).more (Nat.le_add_right ..))

theorem assemble (hu : Poly u) (p : Prog) :
    ∃ t, Poly t ∧ ∃ d, (∀ n, Produces d n [] (sourceFor n []) (t n)) ∧
      ∀ n (r : Request (shape n)), Eligible r →
        (pending r = true → Completes p r (u n)) →
        Produces d n (putTask r).reverse (sourceFor n (putTask r).reverse) (t n) := by
  obtain ⟨w,hw,root,init⟩ := initial_program
  obtain ⟨v,hv,q,hq⟩ := right_program
  have poly := (route_poly hu hv).add hw
  refine ⟨_,cost_poly poly,device (generator root (routes p q)),?_,?_⟩
  · intro n
    apply produces
    change Runs _ _ (blank n [] (raw (mainPacket (shape n)))) _
    exact (Runs.no (g := ⟨.input,Option.isSome⟩) rfl (init n)).more (by dsimp only [cost]; omega)
  intro n r g a
  rw [sourceFor,child_packet]
  apply produces
  have len := putTask_len g.1 (b := dataLimit n) (by have := g.2; omega)
  exact (request_run r (route_run hq r g a)).more (by dsimp only [cost]; omega)

theorem handled_device :
    ∃ t, Poly t ∧ ∃ d, (∀ n, Produces d n [] (sourceFor n []) (t n)) ∧
      ∀ n (r : Request (shape n)), Eligible r → pending r = false →
        Produces d n (putTask r).reverse (sourceFor n (putTask r).reverse) (t n) := by
  obtain ⟨t,pt,d,h,m⟩ := assemble (Poly.const 0) skip
  exact ⟨t,pt,d,h,fun n r g a => m n r g (by simp [a])⟩

theorem generates_of_needed (hu : Poly u) (a : Needed p u) :
    ∃ t, ∃ d, Generates d t := by
  obtain ⟨t,pt,d,h,m⟩ := assemble hu p
  refine ⟨t,d,pt,?_⟩
  intro n q ok
  rcases ok with rfl|⟨r,g,b,rfl⟩
  · exact h n
  · exact m n r ⟨g,b⟩ (a n r ⟨g,b⟩)

theorem uniform_of_needed (hu : Poly u) (a : Needed p u) :
    ∃ (d : Device) (budget : ℕ → ℕ), Poly (linkedRate budget) ∧ Poly (linkedSpace d budget) ∧
      ∀ (n : ℕ) [PartialOrder (Point (shape n))] [DecidableLT (Point (shape n))]
        (x : Fin (n*n) → Bool), Reads false (inputBits n x) (shape n) →
        ∃ (t : ℕ) (r : Strip), fixedRun d n x t = .live (dimension n) (.run (ready [] r)) ∧
          answers n r ∧
          (t : ℚ) ≤ linkedRate budget n*(24889/10000 : ℚ)^n ∧
          ∀ i ≤ t, linkedBits (fixedRun d n x i) ≤ linkedSpace d budget n := by
  obtain ⟨budget,d,h⟩ := generates_of_needed hu a
  exact ⟨d,budget,uniform_of_generator h⟩

end PolyspacePoset.Store.Physical.Builder
