import HasseDotEntry

/-! Indexed reads for the active population equation. Both readers use
the current slot on 10 and leave the slot, the list and the bank intact. -/
namespace HasseCounting.Stack.SampleSweep.Dot
open Reg Arith Routines Records
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
local notation:max v "[" k " ↦ " t "]" => Function.update v k t

def multiplicity : Flow Reg :=
  .seq (nth (work 4) (work 10) den (work 6) (work 7) tmp)
    (.seq (natWordFlow alu pw base den (work 6) one source tmp aux) (dropAll den))

def multiplicityCost (w q S : ℕ) :=
  2*(q*(2*S+3+1)+q+2) + (2*S+3) +
    ((S*(9*(w+1)+10) + S + 7*w + 16) + (S+1))

variable {M w : ℕ} {s : Store Reg}

/-- Seek and restore exactly the preceding slots. The conversion and
drain use only the multiplicity of the selected slot. -/
def multiplicityTicks (w : ℕ) (m : Fin M → ℕ) (k : Fin M) :=
  2*seekTicks (List.ofFn m) k.val + (2*m k+3) +
    ((m k*(9*(w+1)+10) + m k + 7*w + 16) + (m k+1))

theorem multiplicityTicks_le (w : ℕ) (m : Fin M → ℕ) (k : Fin M) :
    multiplicityTicks w m k ≤ multiplicityCost w k.val (List.ofFn m).sum := by
  have prefixBound := seekTicks_le (List.ofFn m) k.val
  have le : m k ≤ (List.ofFn m).sum := List.le_sum_of_mem (List.mem_ofFn.mpr ⟨k,rfl⟩)
  unfold multiplicityTicks multiplicityCost
  gcongr

theorem multiplicity_exact (m : Fin M → ℕ) (k : Fin M) (u : Workspace s w)
    (hm : s (work 4) = ulist (List.ofFn m)) (hq : s (work 10) = unary k.val)
    (hd : s den = []) (hs : s source = []) :
    Runs multiplicity s (s[source ↦ enc (w+1) (m k)])
      (multiplicityTicks w m k) := by
  have regs : NthRegs (work 4) (work 10) den (work 6) (work 7) tmp := by
    constructor <;> decide
  have r1 := nth_exact regs (List.ofFn m) k.val (by simp) hm hq u.six u.seven u.temp
  rw [List.getElem_ofFn,hd,List.append_nil] at r1
  let v := s[den ↦ unary (m k)]
  have v0 : Workspace v w := u.update (.inr (.inl rfl)) _
  have r2 := natWordFlow_runs alu (W := pw) (W' := base) (N := den) (N' := work 6)
    (One := one) (C := source) (T := tmp) (T' := aux) (by decide) w (m k)
    (s := v) v0.width v0.wide rfl v0.six v0.unit hs v0.clear v0.temp v0.spare
  have r3 := dropAll_eq (A := den) (unary (m k)) (s := v[source ↦ enc (w+1) (m k)]) rfl
  rw [length_unary] at r3
  refine (r1.seq (r2.seq r3)).congr ?_ rfl
  funext i
  cases i <;> first | rfl | exact hd.symm

theorem multiplicity_runs (m : Fin M → ℕ) (k : Fin M) (u : Workspace s w)
    (hm : s (work 4) = ulist (List.ofFn m)) (hq : s (work 10) = unary k.val)
    (hd : s den = []) (hs : s source = []) :
    RunsLE multiplicity s (s[source ↦ enc (w+1) (m k)])
      (multiplicityCost w k.val (List.ofFn m).sum) := by
  exact (multiplicity_exact m k u hm hq hd hs).le (multiplicityTicks_le w m k)

def originTable : Table Reg := ⟨work 25,work 6,pw,work 7,work 8,base,source⟩

def readOrigin : Flow Reg :=
  .seq (copyAll (work 10) (work 6) tmp) (readFlow originTable)

def originCost (w q : ℕ) := 2*q+2 + readCost q (w+1)

theorem readOrigin_runs (x : Fin M → ℤ) (k : Fin M) (tail : List ℤ) (u : Workspace s w)
    (bank : s (work 25) = cellWords (w+1) (List.ofFn x ++ tail))
    (hq : s (work 10) = unary k.val) (hs : s source = []) :
    Runs readOrigin s (s[source ↦ enc (w+1) (x k)]) (originCost w k.val) := by
  have r1 := copyAll_runs (X := work 10) (Y := work 6) (T := tmp)
    (by decide) (by decide) (by decide) u.temp
  rw [hq,reverse_unary,u.six,List.append_nil,length_unary] at r1
  let rs := (List.ofFn x ++ tail).map (enc (w+1))
  have hw : ∀ a ∈ rs, a.length = w+1 := by
    intro a ha
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp ha
    exact enc_length _ _
  have lt : k.val < (List.ofFn x).length := by simp
  have hi : k.val < rs.length := by
    unfold rs
    rw [List.length_map,List.length_append]
    omega
  let v := s[work 6 ↦ unary k.val]
  have r2 := readFlow_runs originTable (by decide) (w+1) rs hw k.val hi
    (s := v) bank rfl u.width u.seven u.eight u.wide
  have eq : rs[k.val] = enc (w+1) (x k) := by
    unfold rs
    rw [List.getElem_map,List.getElem_append_left lt,List.getElem_ofFn]
  rw [eq,show v originTable.io = [] from hs,List.append_nil] at r2
  have back : v[originTable.idx ↦ []] = s := by
    change s[work 6 ↦ unary k.val][work 6 ↦ []] = s
    rw [Function.update_idem,← u.six,Function.update_eq_self]
  rw [back] at r2
  exact r1.seq r2

end HasseCounting.Stack.SampleSweep.Dot
