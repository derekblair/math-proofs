import HasseDotLoop

/-! Temporarily expose a block of the previous level. Compute the length
of the preceding records in bits from rank, slots and width, then move
that many bits to an empty stack. The words can contain arbitrary zeros. -/
namespace HasseCounting.Stack.SampleSweep
open Reg Arith
set_option maxRecDepth 4096
set_option maxHeartbeats 2500000
local notation:max v "[" k " ↦ " t "]" => Function.update v k t

variable {s : Store Reg} {i M W : ℕ}

def exposeBlock : Flow Reg :=
  .seq (Layout.mulU (work 31) tmp (work 10) (work 46) aux)
    (.seq (Layout.mulU (work 46) tmp pw (work 47) aux)
      (.seq (Grid.popWord (work 47) tmp (work 25) (work 48) aux)
        (.seq (dropAll (work 47)) (dropAll (work 46)))))

def exposeCost (i M W : ℕ) :=
  Layout.mulUCost i M + (Layout.mulUCost (i*M) W +
    (4*(i*M*W)+3 + (i*M*W+1 + (i*M+1))))

def exposed (s : Store Reg) (front rest : List Bool) :=
  s[work 25 ↦ rest][work 48 ↦ front]

theorem exposeBlock_exact (front rest : List Bool) (len : front.length = i*M*W)
    (bank : s (work 25) = front ++ rest) (rank : s (work 31) = unary i)
    (slots : s (work 10) = unary M) (width : s pw = unary W)
    (ht : s tmp = []) (ha : s aux = []) (a0 : s (work 46) = [])
    (b0 : s (work 47) = []) (c0 : s (work 48) = []) :
    Runs exposeBlock s (exposed s front rest) (exposeCost i M W) := by
  have r1 := Layout.mulU_exact' (X := work 31) (X' := tmp) (Y := work 10) (Z := work 46)
    (T := aux) (z := 0) (v := i*M) (by decide) rank ht slots a0 ha rfl
  let v := s[work 46 ↦ unary (i*M)]
  have r2 := Layout.mulU_exact' (X := work 46) (X' := tmp) (Y := pw) (Z := work 47)
    (T := aux) (s := v) (x := i*M) (z := 0) (v := i*M*W) (by decide) rfl ht width b0 ha rfl
  let u := v[work 47 ↦ unary (i*M*W)]
  have r3 := Grid.popWord_runs (I := work 47) (I' := tmp) (A := work 25) (B := work 48)
    (T := aux) (by decide) front rest (s := u) bank (by rw [len] <;> rfl) ht ha
  rw [show u (work 48) = [] from c0,List.append_nil,len] at r3
  let y := exposed u front rest
  have r4 := dropAll_eq (A := work 47) (unary (i*M*W)) (s := y) rfl
  have r5 := dropAll_eq (A := work 46) (unary (i*M)) (s := y[work 47 ↦ List.nil]) rfl
  rw [length_unary] at r4 r5
  refine (r1.seq (r2.seq (r3.seq (r4.seq r5)))).congr ?_ rfl
  funext k
  by_cases h46 : k = work 46
  · subst k; exact a0.symm
  by_cases h47 : k = work 47
  · subst k; exact b0.symm
  simp [y,exposed,u,v,Function.update_apply,h46,h47]

theorem exposeBlock_runs (front rest : List Bool) (len : front.length = i*M*W)
    (bank : s (work 25) = front ++ rest) (rank : s (work 31) = unary i)
    (slots : s (work 10) = unary M) (width : s pw = unary W)
    (ht : s tmp = []) (ha : s aux = []) (a0 : s (work 46) = [])
    (b0 : s (work 47) = []) (c0 : s (work 48) = []) :
    RunsLE exposeBlock s (exposed s front rest) (exposeCost i M W) :=
  (exposeBlock_exact front rest len bank rank slots width ht ha a0 b0 c0).le le_rfl

def restoreBlock := moveWord (work 48) (work 25) tmp

theorem restoreBlock_runs (front rest : List Bool) (bank : s (work 25) = front ++ rest)
    (ht : s tmp = []) (c0 : s (work 48) = []) (out : List Bool) :
    Runs restoreBlock ((exposed s front rest)[a ↦ out]) (s[a ↦ out]) (2*front.length+2) := by
  let v := (exposed s front rest)[a ↦ out]
  have run := moveWord_runs (A := work 48) (B := work 25) (T := tmp)
    (by decide) front (s := v) rfl ht
  rw [show v (work 25) = rest from rfl,← bank] at run
  refine run.congr ?_ rfl
  funext k
  by_cases h25 : k = work 25
  · subst k; rfl
  by_cases h48 : k = work 48
  · subst k; exact c0.symm
  simp [v,exposed,Function.update_apply,h25,h48]

end HasseCounting.Stack.SampleSweep
