import MathProofs.DyadicRank.Batches
import MathProofs.DyadicRank.Packing

/-! The input arena and the bottom-up selection schedule. Each memory
transaction has a direction bit, a word address and a two-word payload.
The total includes word elimination and dot-product adder columns, but
excludes the controller, candidate storage and prime generation. -/
noncomputable section
namespace DyadicRank.Arena
open Route Sparse Bits Finset
variable {n : ℕ}

structure Bill where
  reads : ℕ
  adder : ℕ
  algebra : ℕ

def visit (h : Heap n) : ℕ → List (Fin n) → ℕ → Bill
  | 0, _, _ => ⟨0,0,0⟩
  | d+1, vs, p =>
    let child := h.read (p-1)
    let side := h.read p
    let l := visit h d (left vs) child.1
    let r := visit h d (right vs) child.2
    let x := directed h side.1 (left vs)
    let y := directed h side.2 (right vs)
    ⟨l.reads+r.reads+x.reads+y.reads+2,
      l.adder+r.adder+x.adder+y.adder,l.algebra+r.algebra+x.algebra+y.algebra⟩

theorem visit_spec (N : Input n) (d : ℕ) (vs : List (Fin n)) (h : Heap n) (p : ℕ)
    (t : Represents h d p (route N d vs).1) :
    let v := visit h d vs p
    let a := (route N d vs).1
    v.reads = probesAt N d vs a + directoryFee d ∧ v.adder ≤ probesAt N d vs a ∧
      v.algebra = selection d vs a := by
  induction d generalizing vs p with
  | zero => simp [visit,probesAt,selection,directoryFee]
  | succ d ih =>
    simp only [Represents,route] at t
    obtain ⟨hl,al,el⟩ := ih _ _ t.2.1
    obtain ⟨hr,ar,er⟩ := ih _ _ t.2.2.1
    obtain ⟨_,ex,hx,ax⟩ := directed_spec t.2.2.2.1
    obtain ⟨_,ey,hy,ay⟩ := directed_spec t.2.2.2.2
    simp only [visit,route,probesAt,selection,directoryFee,hl,hr,el,er,hx,hy,ex,ey]
    exact ⟨by omega,by omega,trivial⟩

def traffic (w : ℕ) := 1+3*w

def measured (w : ℕ) (o : Order (Fin n)) (v : Image n) :=
  let t := visit v.mem (depth o) o.vertices v.root
  (v.mem.ticks + t.reads)*traffic w + t.adder + t.algebra

def selectionBudget (o : Order (Fin n)) (N : Input n) (r : ℕ) : ℝ :=
  (probeRate n r * (entries N : ℝ) + rowRate (Fin n) n r 3 * n * depth o) *
    gramRate n (limit (Fin n))

def transferBudget (o : Order (Fin n)) (N : Input n) (r : ℕ) : ℝ :=
  let w := word n (entries N)
  ((setup n (entries N) : ℝ) + (accessBound N r + directoryFee (height n))) * traffic w +
    accessBound N r + selectionBudget o N r

theorem measured_le (o : Order (Fin n)) (N : Input n) (r : ℕ) (hr : 1 ≤ r)
    (h : bounded (host N) r (depth o) o.vertices) :
    (measured (word n (entries N)) o (restore n (compile o N)) : ℝ) ≤ transferBudget o N r := by
  let v := restore n (compile o N)
  have e : Ready o N v := (compiled o N).1
  obtain ⟨ha,hb,hc⟩ := visit_spec _ _ _ _ _ e.tree
  have hd := order_access N o r hr h
  have he := order_selection N o r hr h
  change (measured _ o v : ℝ) ≤ _
  simp only [measured,ha,hc,transferBudget,Nat.cast_add,Nat.cast_mul]
  rw [show directoryFee (depth o) = directoryFee (height n) by rw [depth_eq]]
  exact add_le_add (add_le_add
    (mul_le_mul_of_nonneg_right (add_le_add (Nat.cast_le.mpr e.cost)
      (add_le_add hd le_rfl)) (by positivity)) ((Nat.cast_le.mpr hb).trans hd)) he

theorem from_lists (o : Order (Fin n)) (N : Input n) (r R W : ℕ) (hr : 1 ≤ r)
    (h : bounded (host N) r (depth o) o.vertices)
    (ks : List (Hier.Weights (Fin n))) (u z : Fin n → ℤ)
    (hu : ∀ i, |u i| ≤ (W:ℤ)) (hz : ∀ i, |z i| ≤ (W:ℤ))
    (hk : ∀ ws ∈ ks, ∀ f ∈ ws, ∀ i, |f i| ≤ (W:ℤ)) :
    let a := Arena.compile o N
    let v := restore n a
    evaluate v o true R W ks u z = Hier.total N ks u z ∧
      sizeBits a ≤ (2*setup n (entries N)+3)*word n (entries N) ∧
      (measured (word n (entries N)) o v : ℝ) ≤ transferBudget o N r := by
  refine ⟨?_,(compiled o N).2,measured_le o N r hr h⟩
  rw [evaluate_eq (compiled o N).1,Hier.exactOn_eq _ _ _ _ _ _ _ _ hu hz hk,Hier.masked_true]

end DyadicRank.Arena
