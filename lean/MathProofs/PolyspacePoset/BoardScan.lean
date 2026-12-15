import MathProofs.PolyspacePoset.FilterScan
import MathProofs.PolyspacePoset.BoardImage
import MathProofs.PolyspacePoset.BitAdder

/-! In-place board sweep. The accumulator lies below two child output
slots. Either child and the update can reuse the entire higher region.
The update's output goes straight to the old accumulator. -/
namespace PolyspacePoset.Store
open Machine Serial Finset

variable {n q l a cap d : ℕ} {p : Machine.Matrix n}
  {Q L : Finset (Point p)} {m : Memory}

abbrev Table (p : Machine.Matrix n) := MatrixFile n (Point p)

def Saved (Q : Finset (Point p)) (q a : ℕ) (t : Table p) (m : Memory) :=
  Input m p ∧ Active m q Q ∧ Serial.Fits t ∧ Holds m a (image t)

structure Layout (n q l a cap : ℕ) : Prop where
  db : n*n ≤ q
  core : q+n ≤ l
  cursor : l+n ≤ a
  room : a+boardBits n+filterSpace n ≤ cap

theorem saved_frame (g : Layout n q l a cap) (Q : Finset (Point p)) :
    Frame Q q l (a+boardBits n) cap (Saved Q q a) := by
  obtain ⟨db,cq,cl,room⟩ := g
  refine ⟨⟨fun h => h.2.1,?_,by omega,by omega⟩,fun h => h.1,?_,by omega,by omega,by omega,room⟩
  · rintro t r ⟨mat,core,fit,h⟩ x z
    have e : Stable r (mark r l x z) (l+x.index.val) 1 :=
      fun j hj => ite_eq_right (by omega : j ≠ l+x.index.val)
    refine ⟨fun i j => (e _ (.inl ((addr_lt i j).trans_le (by omega)))).trans (mat i j),
      ?_,fit,h.stable e (.inr (by omega))⟩
    intro y
    rw [e _ (.inl (by omega))]
    exact core y
  · rintro t r s ⟨mat,core,fit,h⟩ e
    refine ⟨fun i j => (e _ ((addr_lt i j).trans_le (by omega))).symm.trans (mat i j),
      ?_,fit,h.agree e (by rw [image_size fit])⟩
    intro y
    rw [← e _ (by omega)]
    exact core y

theorem saved_read {t : Table p} (h : Saved Q q a t m) : readBoard p m a = t :=
  read_image h.2.2.1 h.2.2.2

def updateCode (n a : ℕ) (x y z : Code) :=
  let w := boardBits n
  let b := a+w
  Code.seq (siblings x y b w w) (call z (b+(w+w)) a w)

def updateFee (n t u v : ℕ) :=
  let w := boardBits n
  t+w+(u+w)+(v+w)

def updateSpace (n s : ℕ) := boardBits n+(boardBits n+boardBits n+s)

theorem update_slots {x y z : Code} {left right acc out : Table p} {s t u v : ℕ}
    (g : Layout n q l a cap) (sel : Active m l L) (ha : Saved Q q a acc m)
    (hl : Serial.Fits left) (hr : Serial.Fits right) (ho : Serial.Fits out)
    (room : a+updateSpace n s ≤ cap)
    (first : Returns m (a+boardBits n+(boardBits n+boardBits n)) (image left) t s (run x m))
    (second : ∀ r, Agree (a+boardBits n) m r →
      Returns r (a+boardBits n+(boardBits n+boardBits n)) (image right) u s (run y r))
    (merge : ∀ r, Agree (a+boardBits n) m r → Holds r a (image acc) →
      Holds r (a+boardBits n) (image left) → Holds r (a+boardBits n+boardBits n) (image right) →
      Returns r (a+boardBits n+(boardBits n+boardBits n)) (image out) v s (run z r)) :
    let r := run (updateCode n a x y z) m
    Active r.mem l L ∧ Saved Q q a out r.mem ∧ r.ticks ≤ updateFee n t u v ∧ r.top ≤ cap := by
  let w := boardBits n
  let b := a+w
  let r := run (siblings x y b w w) m
  obtain ⟨e,hx,hy,ticks,top⟩ := board_slots hl hr first second
  obtain ⟨mat,core,fit,h⟩ := ha
  have old := h.agree e (by rw [image_size fit])
  have k := merge r.mem e old hx hy
  obtain ⟨o,keep,f,d⟩ := k.call_spec (slot := a) (by rw [image_size ho]; omega)
  rw [image_size ho] at o keep f d
  let r' := run (call z (b+(w+w)) a w) r.mem
  have eq : Agree a m r'.mem := (e.less (Nat.le_add_right ..)).trans
    (fun i hi => (keep i (by omega) (.inl hi)).symm)
  obtain ⟨db,cq,cl,_⟩ := g
  have saved : Saved Q q a out r'.mem := by
    refine ⟨fun i j => (eq _ ((addr_lt i j).trans_le (by omega))).symm.trans (mat i j),
      ?_,ho,o⟩
    intro y
    rw [← eq _ (by omega)]
    exact core y
  have mask : Active r'.mem l L := by
    intro y
    rw [← eq _ (by omega)]
    exact sel y
  unfold updateSpace at room
  exact ⟨mask,saved,Nat.add_le_add ticks f,max_le (top.trans (by omega)) (d.trans (by omega))⟩

theorem update_code {x y z : Code} {left right acc out : Table p} {s t u v : ℕ}
    (g : Layout n q l a cap) (sel : Active m l L) (ha : Saved Q q a acc m)
    (hl : Serial.Fits left) (hr : Serial.Fits right) (ho : Serial.Fits out)
    (room : a+updateSpace n s ≤ cap)
    (first : Returns m (a+boardBits n+(boardBits n+boardBits n)) (image left) t s (run x m))
    (second : ∀ r, Agree (a+boardBits n) m r →
      Returns r (a+boardBits n+(boardBits n+boardBits n)) (image right) u s (run y r))
    (merge : ∀ r, Agree (a+boardBits n) m r → readBoard p r a = acc →
      readBoard p r (a+boardBits n) = left → readBoard p r (a+boardBits n+boardBits n) = right →
      Returns r (a+boardBits n+(boardBits n+boardBits n)) (image out) v s (run z r)) :
    let r := run (updateCode n a x y z) m
    Active r.mem l L ∧ Saved Q q a out r.mem ∧ r.ticks ≤ updateFee n t u v ∧ r.top ≤ cap := by
  apply update_slots g sel ha hl hr ho room first second
  intro r h i j k
  exact merge r h (read_image ha.2.2.1 i) (read_image hl j) (read_image hr k)

/-- Only successful candidates need an update implementation. The
frame, candidate test and loop, including all rejections, are fixed. -/
theorem board_sweep {step : Finset (Point p) → Table p → Table p}
    {cost : Finset (Point p) → ℕ} {body : Code} {acc : Table p}
    (g : Layout n q l a cap)
    (h : Updates (Saved Q q a) Q d l cap step cost body)
    (sel : Active m l (∅ : Finset (Point p))) (ha : Saved Q q a acc m) :
    let r := run (sweepCode p q l (a+boardBits n) d body) m
    readBoard p r.mem a = sweep (numbered p) Q d step acc ∧
    Input r.mem p ∧ Active r.mem q Q ∧ Active r.mem l (∅ : Finset (Point p)) ∧
    r.ticks ≤ (filterFee n+3*n)*2^Q.card + ∑ L ∈ ideals Q d, cost L ∧ r.top ≤ cap := by
  obtain ⟨a,s,t,k⟩ := sweep_code (saved_frame g Q) h sel ha
  exact ⟨saved_read s,s.1,s.2.1,a,t,k⟩

end PolyspacePoset.Store
