import HasseCellBank

namespace HasseCounting.Stack.SampleSweep
open Reg Arith Routines Records
local notation:max v "[" k " ↦ " t "]" => Function.update v k t

/-- One block of M consecutive records per accepted offset. The caller
supplies the block number on 31 and the slot on 27. -/
def cellIndex : Flow Reg :=
  Layout.mulU (work 31) (work 32) (work 10) (work 27) (work 33)

structure BlockReady (other : Bool) (s : Store Reg) (M W a k : ℕ)
    (xs older : List ℤ) : Prop extends CellAddress other s W k xs older where
  block : s (work 31) = unary a
  slots : s (work 10) = unary M
  temp : s (work 32) = []
  auxEmpty : s (work 33) = []

variable {other : Bool} {s : Store Reg} {M W a k : ℕ} {xs older : List ℤ}

theorem BlockReady.indexed_exact (h : BlockReady other s M W a k xs older) :
    Runs cellIndex s (s[work 27 ↦ unary (a*M+k)]) (Layout.mulUCost a M) ∧
    CellAddress other (s[work 27 ↦ unary (a*M+k)]) W (a*M+k) xs older := by
  refine ⟨Layout.mulU_exact' (X := work 31) (X' := work 32) (Y := work 10) (Z := work 27) (T := work 33) (by decide) h.block h.temp h.slots h.index h.auxEmpty rfl, ?_⟩
  refine ⟨?_, rfl, h.width, h.count, h.buffer, h.scratch⟩
  cases other <;> exact h.table

theorem BlockReady.indexed (h : BlockReady other s M W a k xs older) :
    RunsLE cellIndex s (s[work 27 ↦ unary (a*M+k)]) (Layout.mulUCost a M) ∧
    CellAddress other (s[work 27 ↦ unary (a*M+k)]) W (a*M+k) xs older :=
  ⟨h.indexed_exact.1.le le_rfl, h.indexed_exact.2⟩

theorem block_lt {N : ℕ} (ha : a < N) (hk : k < M) (size : xs.length = N*M) :
    a*M+k < xs.length := by
  rw [size]
  have le := Nat.mul_le_mul_right M (show a.succ ≤ N from ha)
  rw [Nat.succ_mul] at le
  omega

theorem BlockReady.readBlock_exact (h : BlockReady other s M W a k xs older)
    {N : ℕ} (ha : a < N) (hk : k < M) (size : xs.length = N*M) :
    Runs (.seq cellIndex (readFlow (cellsOn other))) s
      (s[work 27 ↦ []][total ↦ enc W (xs.get ⟨a*M+k,block_lt ha hk size⟩) ++ s total])
      (Layout.mulUCost a M + readCost (a*M+k) W) := by
  obtain ⟨run,addr⟩ := h.indexed_exact
  have step := run.seq (addr.read (block_lt ha hk size))
  simp only [Function.update_idem,Function.update_of_ne (show total ≠ work 27 by decide)] at step
  exact step

theorem BlockReady.readBlock (h : BlockReady other s M W a k xs older)
    {N : ℕ} (ha : a < N) (hk : k < M) (size : xs.length = N*M) :
    RunsLE (.seq cellIndex (readFlow (cellsOn other))) s
      (s[work 27 ↦ []][total ↦ enc W (xs.get ⟨a*M+k,block_lt ha hk size⟩) ++ s total])
      (Layout.mulUCost a M + readCost (a*M+k) W) :=
  (h.readBlock_exact ha hk size).le le_rfl

theorem BlockReady.writeBlock (h : BlockReady other s M W a k xs older)
    {N : ℕ} (ha : a < N) (hk : k < M) (size : xs.length = N*M)
    (y : ℤ) (tail : List Bool) (word : s total = enc W y ++ tail) :
    RunsLE (.seq cellIndex (writeFlow (cellsOn other))) s
      (s[(cellsOn other).tab ↦ cellWords W (xs.set (a*M+k) y ++ older)]
        [work 27 ↦ []][total ↦ tail])
      (Layout.mulUCost a M + writeCost (a*M+k) W) := by
  obtain ⟨run,addr⟩ := h.indexed
  refine (run.seq ((addr.write (block_lt ha hk size) y tail word).le le_rfl)).congr rfl ?_ le_rfl
  funext x
  by_cases hx : x = work 27
  · subst x; rfl
  simp [Function.update_apply,hx]

end HasseCounting.Stack.SampleSweep
