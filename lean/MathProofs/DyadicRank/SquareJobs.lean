import MathProofs.DyadicRank.SquareMemory

/-! In a batch of n products, use slots 0 through n-1 for the results
and slots n and n+1 for the inputs of the current job. The caller's
input readers are stable under changes above the base of the batch. -/
namespace DyadicRank.Shared.Ram
open SevenProduct
variable {d n : ℕ}

abbrev Job (d : ℕ) := View d → View d → ℕ → ℕ → Mem → Mem × ℕ
abbrev Op (d : ℕ) := Sq ℕ d → Sq ℕ d → Sq ℕ d

def Correct (K : Job d) (f : Op d) (space cost : ℕ) : Prop :=
  ∀ (A C : View d) (out z : ℕ) (a : Mem), Below z A → Below z C →
    out+d^2 ≤ z → z+space ≤ a.size →
    Produces out z (z+space) a (K A C out z a).1 (f (A a) (C a)) ∧
      (K A C out z a).2 = cost

def slot (d z i : ℕ) := z+i*d^2

theorem slot_next (d z i : ℕ) : slot d z (i+1) = slot d z i + d^2 := by
  rw [slot,slot,Nat.succ_mul,add_assoc]

theorem slot_ge (d z i : ℕ) : z ≤ slot d z i := Nat.le_add_right _ _

theorem slot_disjoint {i j : ℕ} (d z : ℕ) (h : i < j) :
    slot d z i + d^2 ≤ slot d z j := by
  rw [← slot_next]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _

def dispatch (K : Job d) (n z i : ℕ) (A C : View d) (a : Mem) :=
  let b := store (slot d z n) A a
  let c := store (slot d z (n+1)) C b
  K (load d (slot d z n)) (load d (slot d z (n+1))) (slot d z i) (slot d z (n+2)) c

/-- A product may overwrite its own slot, both input slots and nested
scratch. In particular every earlier product survives. -/
theorem dispatch_spec {K : Job d} {f : Op d} {space cost : ℕ} (hk : Correct K f space cost)
    {i : ℕ} (hi : i < n) (z : ℕ) (A C : View d) (a : Mem)
    (ha : Below z A) (hc : Below z C) (hs : slot d z (n+2) + space ≤ a.size) :
    let u := dispatch K n z i A C a
    Change (slot d z i) (slot d z (n+2)+space) a u.1 ∧
      load d (slot d z i) u.1 = f (A a) (C a) ∧ u.2 = cost := by
  -- Keep the three end addresses in the form used by the memory lemmas.
  have outEnd := slot_disjoint d z hi
  have leftEnd := (slot_next d z n).ge
  have rightEnd : slot d z (n+1) + d^2 ≤ slot d z (n+2) :=
    (slot_next d z (n+1)).ge
  have outLeft := (Nat.le_add_right _ _).trans outEnd
  have leftRight := (Nat.le_add_right _ _).trans leftEnd
  have leftScratch := leftEnd.trans ((Nat.le_add_right _ _).trans rightEnd)
  have outScratch := outEnd.trans ((Nat.le_add_right _ _).trans leftScratch)
  have top := Nat.le_add_right (slot d z (n+2)) space
  have fits := top.trans hs
  have base := slot_ge d z n
  let b := store (slot d z n) A a
  let c := store (slot d z (n+1)) C b
  obtain ⟨eb,rb⟩ := store_spec (a := a) (z := slot d z n) A (A a) (leftScratch.trans fits)
    (fun _ e => ha (e.widen base le_rfl))
  have hb : b.size = a.size := eb.size
  have hbC : C b = C a := hc (eb.widen base le_rfl)
  obtain ⟨ec,rc⟩ := store_spec (a := b) (z := slot d z (n+1)) C (C a)
    ((rightEnd.trans fits).trans_eq hb.symm)
    (fun _ e => (hc (e.widen (base.trans leftRight) le_rfl)).trans hbC)
  have ht : c.size = a.size := ec.size.trans hb
  have ra : load d (slot d z n) c = A a := (load_eq ec (Or.inl leftEnd)).trans rb
  obtain ⟨e,he⟩ := hk (load d (slot d z n)) (load d (slot d z (n+1))) (slot d z i)
    (slot d z (n+2)) c (load_below leftScratch) (load_below rightEnd)
    outScratch (hs.trans_eq ht.symm)
  have ed : Change (slot d z i) (slot d z (n+2)+space) a c :=
    (eb.widen outLeft (leftScratch.trans top)).trans
      (ec.widen (outLeft.trans leftRight) (rightEnd.trans top))
  exact ⟨ed.trans (e.changes le_rfl outScratch le_rfl top),
    e.2.trans (congrArg₂ f ra rc),he⟩

/-- One recursive invocation per index. The second component sums the
returned charges and a fixed allowance per pair of gathered inputs. -/
def loop (K : Job d) (fee z : ℕ) (X Y : Fin n → View d) (a : Mem) : ℕ → Mem × ℕ
  | 0 => (a,0)
  | k+1 =>
    let b := loop K fee z X Y a k
    if h : k < n then
      let c := dispatch K n z k (X ⟨k,h⟩) (Y ⟨k,h⟩) b.1
      (c.1,b.2+(c.2+fee))
    else b

theorem loop_spec {K : Job d} {f : Op d} {space cost : ℕ} (hk : Correct K f space cost)
    (fee z : ℕ) (X Y : Fin n → View d) (a : Mem)
    (hx : ∀ i, Below z (X i)) (hy : ∀ i, Below z (Y i))
    (hs : slot d z (n+2)+space ≤ a.size) (k : ℕ) (h : k ≤ n) :
    let b := loop K fee z X Y a k
    Change z (slot d z (n+2)+space) a b.1 ∧
      (∀ i : Fin n, i.val < k → load d (slot d z i.val) b.1 = f (X i a) (Y i a)) ∧
      b.2 = k*(cost+fee) := by
  induction k with
  | zero => exact ⟨Change.refl _ _ _,fun i hi => by omega,(Nat.zero_mul _).symm⟩
  | succ k ih =>
    obtain ⟨e,r,t⟩ := ih (by omega)
    let i : Fin n := ⟨k,h⟩
    obtain ⟨ec,rc,tc⟩ := dispatch_spec hk (show k < n from h) z (X i) (Y i)
      (loop K fee z X Y a k).1 (hx i) (hy i) (by rw [e.size]; exact hs)
    rw [hx i e,hy i e] at rc
    simp only [loop,dite_eq_left (show k < n from h)]
    refine ⟨e.trans (ec.widen (slot_ge d z k) le_rfl),?_,?_⟩
    · intro j hj
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with he|hl
      · have hij : j = i := Fin.ext he
        subst j
        exact rc
      · exact (load_eq ec (Or.inl (slot_disjoint d z hl))).trans (r j hl)
    · exact (congrArg₂ Nat.add t (congrArg (· + fee) tc)).trans (Nat.succ_mul k _).symm

end DyadicRank.Shared.Ram
