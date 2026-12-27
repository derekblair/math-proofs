import HasseRowBranch

/-! A population row uses a forward digit index and a backward target
index. Read both from the frame and subtract as signed words. -/
namespace HasseCounting.Stack.SampleSweep.SystemTables
open Reg Arith Odometer Routines Records CoMoMRecursiveEvaluator CoMoMSquareSystem CoMoMContraction
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
local notation:max v "[" k " ↦ " t "]" => Function.update v k t

variable {s : Store Reg} {M r w : ℕ}

def targetTable : Table Reg := ⟨work 0,work 56,pw,work 6,work 7,base,den⟩

def readTarget : Flow Reg :=
  .seq (copyAll (work 11) (work 56) tmp) <|
  .seq (drop (work 56)) <|
  .seq (times (work 55) (work 50) (drop (work 56))) (readFlow targetTable)

def targetCost (r W : ℕ) := 2*r+2 + (1 + (r*(1+1)+r+2 + readCost r W))

/-- The counter consumes the forward index, but the record reader
crosses the complementary number of packed words. -/
def targetTicks (r W k : ℕ) := 2*r+2 + (1 + (k*(1+1)+k+2 + readCost (r-1-k) W))

theorem targetTicks_le (W : ℕ) (j : Alphabet r) :
    targetTicks r W (Exec.number r j).val ≤ targetCost r W := by
  have lt := (Exec.number r j).isLt
  unfold targetTicks targetCost readCost
  gcongr <;> omega

theorem readTarget_exact (p : Dot.Workspace s w) (N : Alphabet r → ℤ) (j : Alphabet r)
    (target : s (work 0) = Child.packed (w+1) r N) (count : s (work 11) = unary r)
    (tag : s (work 55) = unary (Exec.number r j).val) (t : s (work 50) = [])
    (idxFree : s (work 56) = []) (hd : s den = []) :
    Runs readTarget s (s[den ↦ enc (w+1) (N j)]) (targetTicks r (w+1) (Exec.number r j).val) := by
  let k := (Exec.number r j).val
  let i := r-1-k
  have lt : k < r := (Exec.number r j).isLt
  have hi : i < r := by unfold i; omega
  let rs := (Child.rows r N).map (enc (w+1))
  have len : rs.length = r := by simp [rs,Child.rows_length]
  have mem : i < rs.length := by rwa [len]
  have words : ∀ z ∈ rs, z.length = w+1 := by
    intro z hz
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hz
    exact enc_length _ _
  have get : rs[i] = enc (w+1) (N j) := by
    have eq := rows_number r N j
    rw [List.getElem_reverse] at eq
    unfold rs
    rw [List.getElem_map]
    exact congrArg (enc (w+1)) (by simpa only [Child.rows_length,i,k] using eq)
  have cp := Layout.copyU_exact (X := work 11) (Y := work 56) (T := tmp)
    (by decide) (s := s) (x := r) (y := 0) count idxFree p.temp rfl
  have dec := drop_runs (work 56) (s[work 56 ↦ unary r])
  rw [Function.update_self,Layout.tail_unary,Function.update_idem] at dec
  have sub := subtractU_exact (X := work 55) (Y := work 56) (T := work 50)
    (by decide) (x := k) (y := r-1) (s := s[work 56 ↦ unary (r-1)]) tag rfl t
  rw [Function.update_idem] at sub
  let v := s[work 56 ↦ unary i]
  have read := readFlow_runs targetTable (by decide) (w+1) rs words i mem
    (s := v) target rfl p.width p.six p.seven p.wide
  have back : v[targetTable.idx ↦ []] = s := by
    change s[work 56 ↦ unary i][work 56 ↦ []] = s
    rw [Function.update_idem,← idxFree,Function.update_eq_self]
  rw [get,show v targetTable.io = [] from hd,List.append_nil,back] at read
  exact cp.seq (dec.seq (sub.seq read))

theorem readTarget_runs (p : Dot.Workspace s w) (N : Alphabet r → ℤ) (j : Alphabet r)
    (target : s (work 0) = Child.packed (w+1) r N) (count : s (work 11) = unary r)
    (tag : s (work 55) = unary (Exec.number r j).val) (t : s (work 50) = [])
    (idxFree : s (work 56) = []) (hd : s den = []) :
    RunsLE readTarget s (s[den ↦ enc (w+1) (N j)]) (targetCost r (w+1)) :=
  (readTarget_exact p N j target count tag t idxFree hd).le (targetTicks_le (w+1) j)

def readDigit : Flow Reg :=
  .seq (nth (work 54) (work 55) den (work 6) (work 7) tmp)
    (.seq (natWordFlow alu pw base den (work 6) one source tmp aux) (dropAll den))

def digitTicks (w : ℕ) (x : Alphabet r → ℕ) (j : Alphabet r) :=
  Dot.multiplicityTicks w (fun i => x ((Exec.number r).symm i)) (Exec.number r j)

theorem digitTicks_le (w : ℕ) (x : Alphabet r → ℕ) (ok : deg x ≤ M) (j : Alphabet r) :
    digitTicks w x j ≤ Dot.multiplicityCost w r M := by
  have mass : (digitsOf x).sum ≤ M := by
    rw [digitsOf,List.sum_ofFn]
    exact (Equiv.sum_comp (Exec.number r).symm x).le.trans ok
  have bound := (Exec.number r j).isLt.le
  refine (Dot.multiplicityTicks_le w (fun i => x ((Exec.number r).symm i)) (Exec.number r j)).trans ?_
  change Dot.multiplicityCost w (Exec.number r j).val (digitsOf x).sum ≤ _
  unfold Dot.multiplicityCost
  gcongr

theorem readDigit_exact (p : Dot.Workspace s w) (x : Alphabet r → ℕ)
    (j : Alphabet r) (digits : s (work 54) = ulist (digitsOf x))
    (tag : s (work 55) = unary (Exec.number r j).val) (hd : s den = []) (hs : s source = []) :
    Runs readDigit s (s[source ↦ enc (w+1) (x j)]) (digitTicks w x j) := by
  have regs : NthRegs (work 54) (work 55) den (work 6) (work 7) tmp := by
    constructor <;> decide
  have lt : (Exec.number r j).val < (digitsOf x).length := by simp [digitsOf]
  have rd := nth_exact regs (digitsOf x) _ lt digits tag p.six p.seven p.temp
  have digit : (digitsOf x)[(Exec.number r j).val] = x j := by simp [digitsOf]
  rw [digit,hd,List.append_nil] at rd
  let v := s[den ↦ unary (x j)]
  have port : Dot.Workspace v w := p.update (k := den) (by simp) _
  have word := natWordFlow_runs alu (W := pw) (W' := base) (N := den) (N' := work 6)
    (One := one) (C := source) (T := tmp) (T' := aux) (by decide) w (x j) (s := v)
    port.width port.wide rfl port.six port.unit hs port.clear port.temp port.spare
  have clean := Layout.dropU_exact (A := den) (a := x j)
    (s := v[source ↦ enc (w+1) (x j)]) rfl
  refine (rd.seq (word.seq clean)).congr ?_ ?_
  · funext i
    cases i <;> first | rfl | exact hd.symm
  · simp only [digitTicks,Dot.multiplicityTicks,digitsOf,Equiv.symm_apply_apply]

theorem readDigit_runs (p : Dot.Workspace s w) (x : Alphabet r → ℕ) (ok : deg x ≤ M)
    (j : Alphabet r) (digits : s (work 54) = ulist (digitsOf x))
    (tag : s (work 55) = unary (Exec.number r j).val) (hd : s den = []) (hs : s source = []) :
    RunsLE readDigit s (s[source ↦ enc (w+1) (x j)]) (Dot.multiplicityCost w r M) :=
  (readDigit_exact p x j digits tag hd hs).le (digitTicks_le w x ok j)

def eraseRow : Flow Reg := .seq (dropAll (work 54)) (dropAll (work 55))

def eraseRowTicks (x : Alphabet r → ℕ) (j : ℕ) :=
  (ulist (digitsOf x)).length+1 + (j+1)

theorem eraseRow_exact (x : Alphabet r → ℕ) (j : ℕ)
    (d0 : s (work 54) = []) (t0 : s (work 55) = []) :
    Runs eraseRow (decoded s x j) s (eraseRowTicks x j) := by
  have first := erase_exact (X := work 54) (s := s[work 55 ↦ unary j]) d0 (ulist (digitsOf x))
  have second := erase_exact t0 (unary j)
  rw [length_unary] at second
  exact first.seq second

theorem eraseRow_runs (x : Alphabet r → ℕ) (ok : deg x ≤ M) (j : ℕ)
    (d0 : s (work 54) = []) (t0 : s (work 55) = []) :
    RunsLE eraseRow (decoded s x j) s (M+r+1 + (j+1)) :=
  (eraseRow_exact x j d0 t0).le (Nat.add_le_add (Nat.add_le_add_right (digitsSize x ok) _) le_rfl)

def targetDiff : Flow Reg :=
  .seq readDigit (.seq readTarget (.seq (subInto alu den source save tmp) eraseRow))

def diffCost (M r w : ℕ) :=
  Dot.multiplicityCost w r M + (targetCost r (w+1) + (8*(w+1)+8 + (M+r+1 + (r+1))))

def diffTicks (w : ℕ) (x : Alphabet r → ℕ) (j : Alphabet r) :=
  let k := (Exec.number r j).val
  digitTicks w x j + (targetTicks r (w+1) k + (8*(w+1)+8 + eraseRowTicks x k))

theorem diffTicks_le (w : ℕ) (x : Alphabet r → ℕ) (ok : deg x ≤ M) (j : Alphabet r) :
    diffTicks w x j ≤ diffCost M r w := by
  unfold diffTicks diffCost
  refine Nat.add_le_add (digitTicks_le w x ok j)
    (Nat.add_le_add (targetTicks_le (w+1) j) (Nat.add_le_add le_rfl ?_))
  have := digitsSize x ok
  have lt := (Exec.number r j).isLt
  unfold eraseRowTicks
  omega

theorem targetDiff_exact (p : Dot.Workspace s w) (N : Alphabet r → ℤ) (j : Alphabet r)
    (x : Alphabet r → ℕ)
    (target : s (work 0) = Child.packed (w+1) r N) (count : s (work 11) = unary r)
    (t : s (work 50) = []) (d0 : s (work 54) = []) (t0 : s (work 55) = [])
    (idxFree : s (work 56) = []) (hd : s den = []) (hs : s source = []) (hv : s save = []) :
    Runs targetDiff (decoded s x (Exec.number r j).val)
      (s[save ↦ enc (w+1) (N j - x j)]) (diffTicks w x j) := by
  let k := (Exec.number r j).val
  let v := decoded s x k
  have clr : alu.Clear v :=
    (p.clear.upd (A := work 55) (by decide)).upd (A := work 54) (by decide)
  have ports : Dot.Workspace v w := ⟨p.width,clr,p.wide,p.unit,p.temp,p.spare,p.six,p.seven,
    p.eight,p.x,p.divisor,p.quotient,p.parity,p.count,p.half⟩
  have rd := readDigit_exact ports x j rfl rfl hd hs
  let u := v[source ↦ enc (w+1) (x j)]
  have pu : Dot.Workspace u w := ports.update (k := source) (by simp) _
  have rt := readTarget_exact pu N j target count rfl t idxFree hd
  let z := u[den ↦ enc (w+1) (N j)]
  have sub := subInto_runs alu (A := den) (B := source) (C := save) (T := tmp)
    (by decide) (w+1) (N j) (x j) (s := z) rfl rfl (pu.clear.upd (by decide)) p.temp
  rw [show z save = [] from hv,List.append_nil] at sub
  let y := enc (w+1) (N j - x j)
  have back : z[den ↦ []][source ↦ []][save ↦ y] = decoded (s[save ↦ y]) x k := by
    funext i
    cases i with
    | work i => simp [z,u,v,decoded,Function.update_apply]
    | _ => first | rfl | exact hd.symm | exact hs.symm
  rw [back] at sub
  have clean := eraseRow_exact (s := s[save ↦ y]) x k d0 t0
  exact rd.seq (rt.seq (sub.seq clean))

theorem targetDiff_runs (p : Dot.Workspace s w) (N : Alphabet r → ℤ) (j : Alphabet r)
    (x : Alphabet r → ℕ) (ok : deg x ≤ M)
    (target : s (work 0) = Child.packed (w+1) r N) (count : s (work 11) = unary r)
    (t : s (work 50) = []) (d0 : s (work 54) = []) (t0 : s (work 55) = [])
    (idxFree : s (work 56) = []) (hd : s den = []) (hs : s source = []) (hv : s save = []) :
    RunsLE targetDiff (decoded s x (Exec.number r j).val)
      (s[save ↦ enc (w+1) (N j - x j)]) (diffCost M r w) :=
  (targetDiff_exact p N j x target count t d0 t0 idxFree hd hs hv).le (diffTicks_le w x ok j)

end HasseCounting.Stack.SampleSweep.SystemTables
