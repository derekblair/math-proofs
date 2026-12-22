import HasseSampleSweep

namespace HasseCounting.Stack.SampleSweep
open Arith Routines Reg HasseVertexCoverFPT
local notation:max v "[" k " ↦ " t "]" => Function.update v k t

def evaluate (p : Flow Reg) : Flow Reg :=
  .seq (transferAll source samples tmp) (.seq (sweep p) (oneWord pw tmp den))

def input (u : Context) (W : ℕ) (ts : List ℕ) :=
  (bank u W ts.length List.nil List.nil)[source ↦ ulist ts]

def output (u : Context) (W : ℕ) (ts : List ℕ) (num : ℕ → ℤ) :=
  (bank u W ts.length List.nil (Lagrange.lagRecords W (fun i => ts.getD i 0)
    (fun i => num (ts.getD i 0)) ts.length).flatten)[den ↦ enc W 1]

def cost (w G B : ℕ) :=
  (G*(2*G+4)+1) + (G*(overhead w G + B + 1)+1 + (3*w+7))

theorem records_eq (W : ℕ) (ts : List ℕ) (num : ℕ → ℤ) :
    (ts.map (record W num)).flatten = (Lagrange.lagRecords W (fun i => ts.getD i 0)
      (fun i => num (ts.getD i 0)) ts.length).flatten := by
  unfold Lagrange.lagRecords
  congr 1
  apply List.ext_getElem
  · simp
  · intro i hi _
    have h : i < ts.length := by simpa using hi
    simp only [List.getElem_map,List.getElem_range,record,List.getD_eq_getElem _ _ h]

variable {p : Flow Reg} {u : Context} {w G B : ℕ} {num : ℕ → ℤ} {ts : List ℕ}

theorem evaluate_runs (H : Kernel p u (w+1) ts.length ts num B)
    (hg : ∀ t ∈ ts, t ≤ G) (hl : ts.length ≤ G) :
    RunsLE (evaluate p) (input u (w+1) ts) (output u (w+1) ts num) (cost w G B) := by
  have h := transferAll_runs (A := source) (B := samples) (T := tmp)
    (by decide) (by decide) (by decide) ts (s := input u (w+1) ts) rfl rfl
  have eq : (input u (w+1) ts)[source ↦ List.nil][samples ↦
      ulist ts.reverse ++ input u (w+1) ts samples] =
      bank u (w+1) ts.length ts.reverse List.nil := by
    rw [show input u (w+1) ts samples = List.nil from rfl,List.append_nil]
    funext A
    cases A <;> rfl
  rw [eq] at h
  have rev : Kernel p u (w+1) ts.length ts.reverse num B :=
    fun t ht => H t (List.mem_reverse.mp ht)
  have s := sweep_runs rev G List.nil (fun t ht => hg t (List.mem_reverse.mp ht))
  rw [List.reverse_reverse,List.append_nil,List.length_reverse,records_eq] at s
  have b := PointEval.Two.map_sum_bound ts (fun t => 2*t+4) (2*G+4)
    (fun t ht => by have := hg t ht; omega)
  unfold cost
  refine (h.le ?_).seq ((s.mono ?_).seq ((oneWord_runs (W := pw) (W' := tmp) (A := den)
    (by decide) w (s := bank u (w+1) ts.length List.nil _) rfl rfl rfl).le le_rfl))
  · exact Nat.add_le_add_right (b.trans (Nat.mul_le_mul_right _ hl)) _
  · gcongr

def fromMask (p : Flow Reg) : Flow Reg :=
  .seq (Reader.reader mask grid save source idx aux) (evaluate p)

def masked (u : Context) (W G : ℕ) (test : ℕ → Bool) :=
  (bank u W 0 List.nil List.nil)[mask ↦ Reader.bits test G][grid ↦ unary G]

theorem fromMask_runs (test : ℕ → Bool)
    (H : Kernel p u (w+1) (Reader.kept test G).length (Reader.kept test G) num B) :
    RunsLE (fromMask p) (masked u (w+1) G test)
      (output u (w+1) (Reader.kept test G) num) (Reader.readerCost G + cost w G B) := by
  let v := masked u (w+1) G test
  have read := Reader.reader_runs (Mask := mask) (G := grid) (F := save) (P := source)
    (C := idx) (T := aux) (by decide) test G v rfl rfl rfl rfl
  rw [show v source = List.nil from rfl,show v idx = List.nil from rfl,
    List.append_nil,List.append_nil] at read
  refine RunsLE.seq (read.congr rfl ?_ le_rfl) (evaluate_runs H ?_ (Reader.kept_length_le _ _))
  · funext A
    cases A <;> rfl
  · intro t ht
    obtain ⟨j,hj,_,rfl⟩ := Reader.mem_kept.mp ht
    exact hj

end HasseCounting.Stack.SampleSweep
