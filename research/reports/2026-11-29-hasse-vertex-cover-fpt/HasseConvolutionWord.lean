import HasseCellOperand

/-! The extra term of (C) is the level times the sampled active entry
times one old cell. The table reader and the entry routine take turns
using the slot register. -/
namespace HasseCounting.Stack.SampleSweep.SystemTables
open Reg Arith Odometer Routines Records CoMoMRecursiveEvaluator CoMoMSquareSystem CoMoMContraction
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
local notation:max v "[" k " ↦ " t "]" => Function.update v k t

variable {s : Store Reg} {w M r h t i : ℕ}

structure EquationFrame (s : Store Reg) (M r w h t i : ℕ) : Prop where
  ports : Dot.Workspace s w
  sweep : SweepReady M r s
  free : CellPorts s
  high : High s 46
  size : s core = unary h
  point : s z = enc (w+1) t
  level : s (work 37) = unary i
  spare : s (work 9) = []
  src : s source = []
  saved : s save = []
  divisor : s den = []
  dest : s total = []

def activeEntry : Flow Reg :=
  .seq (borrow (work 10) (work 55) (work 9))
    (.seq Dot.entry (repay (work 10) (work 9)))

def activeCost (w h M r : ℕ) :=
  M+1+(M+1) + (Dot.entryCost w h M r + (M+1+(M+1)))

def activeEntryTicks (w h r : ℕ) (k : Fin M) :=
  M+1+(k.val+1) + (Dot.entryTicks w h k.val r + (k.val+1+(M+1)))

theorem activeEntryTicks_le (w h r : ℕ) (k : Fin M) :
    activeEntryTicks w h r k ≤ activeCost w h M r := by
  have small := k.isLt.le
  have ha := Layout.acceptCost_mono w h small (le_refl r)
  have hb := Layout.powCost_mono w small (le_refl r)
  unfold activeEntryTicks activeCost
  refine Nat.add_le_add (by omega) (Nat.add_le_add ((Dot.entryTicks_le w h k.val r).trans ?_) (by omega))
  unfold Dot.entryCost
  gcongr

theorem activeEntry_exact (p : Dot.Workspace s w) (slots : s (work 10) = unary M)
    (col : s (work 11) = unary r) (size : s core = unary h) (point : s z = enc (w+1) t)
    (spare : s (work 9) = []) (tag : s (work 55) = []) (hs : s source = [])
    (hd : s den = []) (hv : s save = []) (k : Fin M) (hm : M ≤ 2*h+2) :
    Runs activeEntry (s[work 55 ↦ unary k.val])
      (s[save ↦ enc (w+1) (sampleEntry h t k.val r)]) (activeEntryTicks w h r k) := by
  let v := borrowed s (work 10) (work 9) M k.val
  have take := borrow_exact (X := work 10) (Y := work 55) (T := work 9)
    (by decide) slots tag spare k.val
  have pv : Dot.Workspace v w :=
    (p.update (k := work 9) (by simp) _).update (k := work 10) (by simp) _
  have run := Dot.entry_exact (q := k.val) pv col rfl size point (k.isLt.trans_le hm) hs hd hv
  let val := enc (w+1) (sampleEntry h t k.val r)
  have back := repay_exact (X := work 10) (T := work 9) (s := s[save ↦ val])
    (x := M) (by decide) slots spare k.val
  have eq : v[save ↦ val] = borrowed (s[save ↦ val]) (work 10) (work 9) M k.val := by
    funext b
    cases b <;> first | rfl | simp [v,borrowed,Function.update_apply]
  exact take.seq ((run.congr eq rfl).seq back)

theorem activeEntry_runs (p : Dot.Workspace s w) (slots : s (work 10) = unary M)
    (col : s (work 11) = unary r) (size : s core = unary h) (point : s z = enc (w+1) t)
    (spare : s (work 9) = []) (tag : s (work 55) = []) (hs : s source = [])
    (hd : s den = []) (hv : s save = []) (k : Fin M) (hm : M ≤ 2*h+2) :
    RunsLE activeEntry (s[work 55 ↦ unary k.val])
      (s[save ↦ enc (w+1) (sampleEntry h t k.val r)]) (activeCost w h M r) :=
  (activeEntry_exact p slots col size point spare tag hs hd hv k hm).le (activeEntryTicks_le w h r k)

/-- Operands outside the unit are consumed. This form keeps intermediate
store expressions small when multiplying a chain of words. -/
theorem product_exact {X Y Z : Reg} (h : (X :: Y :: Z :: tmp :: alu.list).Nodup)
    (p : Dot.Workspace s w) (hx : s X = []) (hy : s Y = []) (hz : s Z = [])
    (x y : ℤ) :
    Runs (mulInto alu X Y Z tmp) (s[X ↦ enc (w+1) x][Y ↦ enc (w+1) y])
      (s[Z ↦ enc (w+1) (x*y)]) (Dot.productCost (w+1)) := by
  have ne := h
  simp only [Wiring.list,alu] at ne
  nodup_ne ne
  let v := s[X ↦ enc (w+1) x][Y ↦ enc (w+1) y]
  have clear : alu.Clear v :=
    (p.clear.upd (A := X) (by simp [alu,Wiring.list,*])).upd (A := Y) (by simp [alu,Wiring.list,*])
  have temp : v tmp = [] := by
    unfold v
    rw [Function.update_of_ne (show tmp ≠ Y by assumption),
      Function.update_of_ne (show tmp ≠ X by assumption),p.temp]
  have run := mulInto_runs alu h (w+1) x y (s := v)
    (by simp [v,*]) (by simp [v]) clear temp
  rw [show v Z = [] by simp [v,*],List.append_nil] at run
  refine run.congr ?_ rfl
  funext b
  simp only [v]
  chain_at b [X,Y,Z]

theorem product_runs {X Y Z : Reg} (h : (X :: Y :: Z :: tmp :: alu.list).Nodup)
    (p : Dot.Workspace s w) (hx : s X = []) (hy : s Y = []) (hz : s Z = [])
    (x y : ℤ) :
    RunsLE (mulInto alu X Y Z tmp) (s[X ↦ enc (w+1) x][Y ↦ enc (w+1) y])
      (s[Z ↦ enc (w+1) (x*y)]) (Dot.productCost (w+1)) :=
  (product_exact h p hx hy hz x y).le le_rfl

def levelProduct : Flow Reg :=
  .seq levelWord (.seq (mulInto alu save source den tmp) (mulInto alu total den source tmp))

def levelProductCost (w : ℕ) :=
  levelWordCost w w + (Dot.productCost (w+1) + Dot.productCost (w+1))

def levelProductTicks (w i : ℕ) :=
  levelWordCost w i + (Dot.productCost (w+1) + Dot.productCost (w+1))

theorem levelProductTicks_le (le : i ≤ w) : levelProductTicks w i ≤ levelProductCost w := by
  unfold levelProductTicks levelProductCost levelWordCost
  gcongr

theorem levelProduct_exact (p : Dot.Workspace s w) (hl : s (work 37) = unary i)
    (hs : s source = []) (hv : s save = []) (hd : s den = [])
    (empty : s total = []) (x y : ℤ) :
    Runs levelProduct (s[total ↦ enc (w+1) x][save ↦ enc (w+1) y])
      (s[source ↦ enc (w+1) ((i+1 : ℤ)*y*x)]) (levelProductTicks w i) := by
  let u := s[total ↦ enc (w+1) x]
  let v := u[save ↦ enc (w+1) y]
  have pu : Dot.Workspace u w := p.update (k := total) (by simp) _
  have pv : Dot.Workspace v w := pu.update (k := save) (by simp) _
  have lv := levelWordAt_runs (v := v) (l := i) hl pv.width pv.wide pv.six
    pv.unit hs pv.clear pv.temp pv.spare
  have first := product_exact (X := save) (Y := source) (Z := den) (by decide) pu hv hs hd
    y (i+1 : ℤ)
  have second := product_exact (X := total) (Y := den) (Z := source) (by decide) p empty hd hs
    x (y*(i+1 : ℤ))
  rw [show (i+1 : ℤ)*y*x = x*(y*(i+1 : ℤ)) by ring]
  exact lv.seq (first.seq second)

theorem levelProduct_runs (p : Dot.Workspace s w) (hl : s (work 37) = unary i)
    (le : i ≤ w) (hs : s source = []) (hv : s save = []) (hd : s den = [])
    (empty : s total = []) (x y : ℤ) :
    RunsLE levelProduct (s[total ↦ enc (w+1) x][save ↦ enc (w+1) y])
      (s[source ↦ enc (w+1) ((i+1 : ℤ)*y*x)]) (levelProductCost w) :=
  (levelProduct_exact p hl hs hv hd empty x y).le (levelProductTicks_le le)

def convolutionTerm : Flow Reg := .seq extraCell (.seq activeEntry levelProduct)

def termCost (w h M r : ℕ) := extraCost M r (w+1) + (activeCost w h M r + levelProductCost w)

def termTicks (w h i : ℕ) (x : Alphabet r → ℕ) (k : Fin M) :=
  extraTicks (w+1) x k + (activeEntryTicks w h r k + levelProductTicks w i)

theorem termTicks_le (h : ℕ) (hi : i ≤ w) (x : Alphabet r → ℕ) (ok : deg x ≤ M) (k : Fin M) :
    termTicks w h i x k ≤ termCost w h M r :=
  Nat.add_le_add (extraTicks_le (w+1) x ok k)
    (Nat.add_le_add (activeEntryTicks_le w h r k) (levelProductTicks_le hi))

theorem convolutionTerm_exact (p : EquationFrame s M r w h t i)
    (f : (Alphabet r → ℕ) → Fin M → ℤ) (old : List ℤ)
    (bank : s (work 25) = levelBits (w+1) f ++ cellWords (w+1) old)
    (hm : M ≤ 2*h+2) (x : Alphabet r → ℕ) (ok : deg x ≤ M)
    (k : Fin M) (acc : List Bool) :
    let v := s[work 60 ↦ acc]
    Runs convolutionTerm (decoded v x k.val)
      (v[source ↦ enc (w+1) ((i+1 : ℤ)*sampleEntry h t k.val r*f x k)]) (termTicks w h i x k) := by
  intro v
  have b := p.ports
  have pv : Dot.Workspace v w := ⟨b.width,b.clear.upd (by decide),b.wide,b.unit,b.temp,
    b.spare,b.six,b.seven,b.eight,b.x,b.divisor,b.quotient,b.parity,b.count,b.half⟩
  have ready : SweepReady M r v := by
    refine ⟨p.sweep.empty,p.sweep.bound,p.sweep.count,?_⟩
    intro j lo up
    have ne : j ≠ 60 := by omega
    simp [v,ne,p.sweep.scratch j lo up]
  have cp := p.free
  have rd := extraCell_exact f old pv ready
    ⟨cp.idx,cp.count,cp.buf,cp.scratch,cp.rank,cp.left,cp.right⟩ bank p.dest
    (p.high 54 (by decide)) x ok k
  let u := v[total ↦ enc (w+1) (f x k)]
  have pu : Dot.Workspace u w := pv.update (k := total) (by simp) _
  have eq : v[work 55 ↦ unary k.val][total ↦ enc (w+1) (f x k)] =
      u[work 55 ↦ unary k.val] := by
    funext q
    cases q <;> first | rfl | simp [u,Function.update_apply]
  have entry := activeEntry_exact pu ready.bound ready.count p.size p.point p.spare
    (p.high 55 (by decide)) p.src p.divisor p.saved k hm
  have prod := levelProduct_exact pv p.level p.src p.saved p.divisor p.dest (f x k)
    (sampleEntry h t k.val r)
  exact (rd.congr eq rfl).seq (entry.seq prod)

theorem convolutionTerm_runs (p : EquationFrame s M r w h t i)
    (f : (Alphabet r → ℕ) → Fin M → ℤ) (old : List ℤ)
    (bank : s (work 25) = levelBits (w+1) f ++ cellWords (w+1) old)
    (hm : M ≤ 2*h+2) (hi : i ≤ w) (x : Alphabet r → ℕ) (ok : deg x ≤ M)
    (k : Fin M) (acc : List Bool) :
    let v := s[work 60 ↦ acc]
    RunsLE convolutionTerm (decoded v x k.val)
      (v[source ↦ enc (w+1) ((i+1 : ℤ)*sampleEntry h t k.val r*f x k)]) (termCost w h M r) :=
  (convolutionTerm_exact p f old bank hm x ok k acc).le (termTicks_le h hi x ok k)

end HasseCounting.Stack.SampleSweep.SystemTables
