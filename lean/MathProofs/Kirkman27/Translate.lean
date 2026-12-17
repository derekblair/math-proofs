import MathProofs.Kirkman27.Grid

/-! Restricting the first row of a resolution by a checked automorphism.
We use a descending numbering within each class orbit. Even the symmetry
used for this pruning is checked against the actual incidence tables. -/
namespace Kirkman27.Cyclic

structure Shift where
  cyc27 : Nat
  cyc9 : Nat
  cyc3 : Nat
  fixed : Nat

def Shift.row (q : Shift) (i : Nat) : Nat :=
  if q.cyc27.testBit i then 26+i else if q.cyc9.testBit i then 8+i else
  if q.cyc3.testBit i then 2+i else if q.fixed.testBit i then i else i-1

def mux (m a b : Nat) := (m &&& a) ||| erase b m

theorem bit_mux (m a b i : Nat) : (mux m a b).testBit i =
    if m.testBit i then a.testBit i else b.testBit i := by
  cases h : m.testBit i <;> cases e : b.testBit i <;> simp [mux, erase, h, e]

def Shift.pull (q : Shift) (s : Nat) : Nat :=
  mux q.cyc27 (s >>> 26) (mux q.cyc9 (s >>> 8)
    (mux q.cyc3 (s >>> 2) (mux (q.fixed ||| 1) s (s <<< 1))))

theorem bit_pull (q : Shift) (s i : Nat) : (q.pull s).testBit i = s.testBit (q.row i) := by
  simp only [Shift.pull, bit_mux, Shift.row, Nat.testBit_shiftRight]
  have h1 : (1 : Nat).testBit i = decide (0 = i) := Nat.testBit_two_pow (n := 0) (m := i)
  simp only [Nat.testBit_or,h1,Nat.testBit_shiftLeft]
  cases i <;> simp <;> repeat
    first | rfl | split
  simp

def Shift.links (q : Shift) (n a b : Nat) : Bool :=
  (q.pull b &&& low n) == a

theorem link {q : Shift} {n a b i : Nat} (h : q.links n a b = true) (hi : i < n) :
    Hit b (q.row i) ↔ Hit a i := by
  have e := beq_iff_eq.mp h
  rw [← show q.pull b &&& low n = a from e, hit_and, hit_low, and_iff_left hi]
  unfold Hit
  rw [bit_pull]

def plus (x : Nat) := if x = 8 then 0 else if x ≥ 9 && (x-9)%27 == 26 then x-26 else x+1
def prev (x : Nat) := if x = 0 then 8 else if x ≥ 9 && (x-9)%27 == 0 then x+26 else x-1

theorem plus_onto (x : Nat) (hx : x < 117) : prev x < 117 ∧ plus (prev x) = x := by
  have h : allBelow (fun i => prev i < 117 && plus (prev i) == i) 117 = true := by decide +kernel
  simpa using allBelow_get h x hx

def Symmetric (t : Index) (q : Shift) : Bool :=
  let g := t.grid
  allBelow (fun x => q.links t.n (g.p.col x) (g.p.col (plus x))) 117 &&
  allBelow (fun i => q.row i < t.n &&
    q.links t.n (g.p.clash i) (g.p.clash (q.row i)) &&
    q.links t.n (g.ok i) (g.ok (q.row i))) t.n

theorem translate {t : Index} {q : Shift} {s u : Nat} (sym : Symmetric t q = true)
    (h : Line t.grid s u) :
    Line t.grid (imageBits t.n q.row s) (imageBits t.n q.row u) := by
  simp only [Symmetric, Bool.and_eq_true] at sym
  have col (x i : Nat) (hx : x < 117) (hi : i < t.n) :
      Hit (t.grid.p.col (plus x)) (q.row i) ↔ Hit (t.grid.p.col x) i :=
    link (allBelow_get sym.1 x hx) hi
  have row (i : Nat) (hi : i < t.n) := allBelow_get sym.2 i hi
  simp only [Bool.and_eq_true, decide_eq_true_eq] at row
  have cl (i j : Nat) (hi : i < t.n) (hj : j < t.n) :
      Hit (t.grid.p.clash (q.row i)) (q.row j) ↔ Hit (t.grid.p.clash i) j :=
    link (row i hi).1.2 hj
  have valid (v i : Nat) (hi : Hit (imageBits t.n q.row v) i) : Hit t.grid.p.live i := by
    obtain ⟨j,hj,_,rfl⟩ := hit_image.mp hi
    exact hit_low.mpr (row j hj).1.1
  refine ⟨⟨valid s, ?_, ?_⟩, ?_, valid u, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨hb,eq⟩ := plus_onto x hx
    rw [← eq]
    obtain ⟨j,hj,hc⟩ := h.base.total _ hb
    have v := hit_low.mp (h.base.valid j hj)
    exact ⟨_, hit_image.mpr ⟨j,v,hj,rfl⟩, (col _ _ hb v).mpr hc⟩
  · intro i hi j hj ne
    obtain ⟨a,ha,sa,rfl⟩ := hit_image.mp hi
    obtain ⟨b,hb,sb,rfl⟩ := hit_image.mp hj
    exact fun he => h.base.apart a sa b sb (fun e => ne (congrArg _ e)) ((cl a b ha hb).mp he)
  · obtain ⟨i,hi⟩ := h.someClass
    exact ⟨_, hit_image.mpr ⟨i,hit_low.mp (h.valid i hi),hi,rfl⟩⟩
  · intro i hi j hj
    obtain ⟨a,ha,sa,rfl⟩ := hit_image.mp hi
    obtain ⟨b,hb,sb,rfl⟩ := hit_image.mp hj
    exact (link (row a ha).2 hb).mpr (h.cross a sa b sb)
  · intro i hi j hj e k hk
    obtain ⟨a,ha,sa,rfl⟩ := hit_image.mp hi
    obtain ⟨b,hb,sb,rfl⟩ := hit_image.mp hj
    obtain ⟨c,hc,sc,rfl⟩ := hit_image.mp hk
    exact (cl a c ha hc).mpr (h.uniform a sa b sb ((cl a b ha hb).mp e) c sc)
  · intro i hi j hj e x hx hm
    obtain ⟨a,ha,sa,rfl⟩ := hit_image.mp hi
    obtain ⟨b,hb,sb,rfl⟩ := hit_image.mp hj
    obtain ⟨hy,eq⟩ := plus_onto x hx
    rw [← eq] at hm ⊢
    obtain ⟨c,hc,hc'⟩ := h.fill a sa b sb ((cl a b ha hb).mp e) _ hy ((col _ _ hy ha).mp hm)
    have v := hit_low.mp (h.valid c hc)
    exact ⟨_, hit_image.mpr ⟨c,v,hc,rfl⟩, (col _ _ hy v).mpr hc'⟩

end Kirkman27.Cyclic
