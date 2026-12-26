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

theorem readTarget_runs (p : Dot.Workspace s w) (N : Alphabet r → ℤ) (j : Alphabet r)
    (target : s (work 0) = Child.packed (w+1) r N) (count : s (work 11) = unary r)
    (tag : s (work 55) = unary (Exec.number r j).val) (t : s (work 50) = [])
    (idxFree : s (work 56) = []) (hd : s den = []) :
    RunsLE readTarget s (s[den ↦ enc (w+1) (N j)]) (targetCost r (w+1)) := by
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
  have cp := Layout.copyU_runs (X := work 11) (Y := work 56) (T := tmp)
    (by decide) (s := s) (x := r) (y := 0) count idxFree p.temp rfl
  have dec := drop_runs (work 56) (s[work 56 ↦ unary r])
  rw [Function.update_self,Layout.tail_unary,Function.update_idem] at dec
  have sub := subtractU_runs (X := work 55) (Y := work 56) (T := work 50)
    (by decide) (x := k) (y := r-1) (s := s[work 56 ↦ unary (r-1)]) tag rfl t
  rw [Function.update_idem] at sub
  let v := s[work 56 ↦ unary i]
  have read := readFlow_runs targetTable (by decide) (w+1) rs words i mem
    (s := v) target rfl p.width p.six p.seven p.wide
  have back : v[targetTable.idx ↦ []] = s := by
    change s[work 56 ↦ unary i][work 56 ↦ []] = s
    rw [Function.update_idem,← idxFree,Function.update_eq_self]
  rw [get,show v targetTable.io = [] from hd,List.append_nil,back] at read
  refine (cp.seq ((dec.le le_rfl).seq (sub.seq (read.le le_rfl)))).mono ?_
  unfold targetCost readCost
  gcongr <;> omega

def readDigit : Flow Reg :=
  .seq (nth (work 54) (work 55) den (work 6) (work 7) tmp)
    (.seq (natWordFlow alu pw base den (work 6) one source tmp aux) (dropAll den))

theorem readDigit_runs (p : Dot.Workspace s w) (x : Alphabet r → ℕ) (ok : deg x ≤ M)
    (j : Alphabet r) (digits : s (work 54) = ulist (digitsOf x))
    (tag : s (work 55) = unary (Exec.number r j).val) (hd : s den = []) (hs : s source = []) :
    RunsLE readDigit s (s[source ↦ enc (w+1) (x j)]) (Dot.multiplicityCost w r M) := by
  have regs : NthRegs (work 54) (work 55) den (work 6) (work 7) tmp := by
    constructor <;> decide
  have lt : (Exec.number r j).val < (digitsOf x).length := by simp [digitsOf]
  have rd := nth_runs regs (digitsOf x) _ lt digits tag p.six p.seven p.temp
  have digit : (digitsOf x)[(Exec.number r j).val] = x j := by simp [digitsOf]
  rw [digit,hd,List.append_nil] at rd
  let v := s[den ↦ unary (x j)]
  have port : Dot.Workspace v w := p.update (k := den) (by simp) _
  have word := natWordFlow_runs alu (W := pw) (W' := base) (N := den) (N' := work 6)
    (One := one) (C := source) (T := tmp) (T' := aux) (by decide) w (x j) (s := v)
    port.width port.wide rfl port.six port.unit hs port.clear port.temp port.spare
  have clean := Layout.dropU_runs (A := den) (a := x j)
    (s := v[source ↦ enc (w+1) (x j)]) rfl
  refine (rd.seq ((word.le le_rfl).seq clean)).congr rfl ?_ ?_
  · funext i
    cases i <;> first | rfl | exact hd.symm
  · have mass : (digitsOf x).sum ≤ M := by
      rw [digitsOf,List.sum_ofFn]
      exact (Equiv.sum_comp (Exec.number r).symm x).le.trans ok
    have le : x j ≤ M :=
      (Finset.single_le_sum (f := x) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans ok
    have bound := (Exec.number r j).isLt.le
    unfold Dot.multiplicityCost
    gcongr

def eraseRow : Flow Reg := .seq (dropAll (work 54)) (dropAll (work 55))

theorem eraseRow_runs (x : Alphabet r → ℕ) (ok : deg x ≤ M) (j : ℕ)
    (d0 : s (work 54) = []) (t0 : s (work 55) = []) :
    RunsLE eraseRow (decoded s x j) s (M+r+1 + (j+1)) := by
  have first := erase_runs (X := work 54) (s := s[work 55 ↦ unary j]) d0 (ulist (digitsOf x))
  have second := erase_runs t0 (unary j)
  rw [length_unary] at second
  exact (first.seq second).mono (Nat.add_le_add (Nat.add_le_add_right (digitsSize x ok) _) le_rfl)

def targetDiff : Flow Reg :=
  .seq readDigit (.seq readTarget (.seq (subInto alu den source save tmp) eraseRow))

def diffCost (M r w : ℕ) :=
  Dot.multiplicityCost w r M + (targetCost r (w+1) + (8*(w+1)+8 + (M+r+1 + (r+1))))

theorem targetDiff_runs (p : Dot.Workspace s w) (N : Alphabet r → ℤ) (j : Alphabet r)
    (x : Alphabet r → ℕ) (ok : deg x ≤ M)
    (target : s (work 0) = Child.packed (w+1) r N) (count : s (work 11) = unary r)
    (t : s (work 50) = []) (d0 : s (work 54) = []) (t0 : s (work 55) = [])
    (idxFree : s (work 56) = []) (hd : s den = []) (hs : s source = []) (hv : s save = []) :
    RunsLE targetDiff (decoded s x (Exec.number r j).val)
      (s[save ↦ enc (w+1) (N j - x j)]) (diffCost M r w) := by
  let k := (Exec.number r j).val
  let v := decoded s x k
  have clr : alu.Clear v :=
    (p.clear.upd (A := work 55) (by decide)).upd (A := work 54) (by decide)
  have ports : Dot.Workspace v w := ⟨p.width,clr,p.wide,p.unit,p.temp,p.spare,p.six,p.seven,
    p.eight,p.x,p.divisor,p.quotient,p.parity,p.count,p.half⟩
  have rd := readDigit_runs ports x ok j rfl rfl hd hs
  let u := v[source ↦ enc (w+1) (x j)]
  have pu : Dot.Workspace u w := ports.update (k := source) (by simp) _
  have rt := readTarget_runs pu N j target count rfl t idxFree hd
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
  have clean := eraseRow_runs (s := s[save ↦ y]) x ok k d0 t0
  exact (rd.seq (rt.seq ((sub.le le_rfl).seq clean))).mono (by
    have h : k ≤ r := (Exec.number r j).isLt.le
    unfold diffCost
    omega)

end HasseCounting.Stack.SampleSweep.SystemTables
