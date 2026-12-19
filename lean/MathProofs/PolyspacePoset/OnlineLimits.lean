import MathProofs.PolyspacePoset.GlobalRun

/-! Whole-program space and number of transitions. The run starts
with the same strip for every input of the given dimension. -/
namespace PolyspacePoset.Store
open Machine Serial

def dataLimit (n : ℕ) := n*n+rootSize n+maxDepth n*stepSize n+dataSpace n
def stripLimit (n : ℕ) := (rootSize n+maxDepth n*stepSize n)*wordRoom n (dataLimit n)
def onlineRate (n : ℕ) := rootSize n + streamRate n*stepSize n

theorem limit_poly : Poly dataLimit :=
  (((Poly.var.mul .var).add poly_rootSize).add (depth_poly.mul poly_stepSize)).add data_poly

theorem word_poly : Poly (fun n => wordRoom n (dataLimit n)) := by
  have l : Poly domainBits := (Poly.var.add (.const 1)).add (Poly.var.mul (Poly.var.add (.const 1)))
  have a : Poly (fun n => taskBits n (dataLimit n)) :=
    ((((Poly.const 4).mul .var).add (.const 11)).add ((Poly.const 5).mul l)).add limit_poly
  exact (a.add ((Poly.const 3).mul limit_poly)).add (.const 5)

theorem strip_poly : Poly stripLimit :=
  (poly_rootSize.add (depth_poly.mul poly_stepSize)).mul word_poly

theorem online_poly : Poly onlineRate := poly_rootSize.add (stream_rate_poly.mul poly_stepSize)

def startBits (n : ℕ) (m : Memory) : Online (dataLimit n) :=
  restrictTo (dataLimit n) (flatten (mainPacket (shape n))) m

theorem online_run (n : ℕ) (m : Memory) :
    Within (shape n) (stripLimit n) (rootSize n+(stream n m).calls*stepSize n)
      (startBits n m) (restrictTo (dataLimit n) [] (stream n m).out.mem) := by
  obtain ⟨sz,e⟩ := small_root (shape n)
  have cap : n*n+rootSize n+maxDepth n*stepSize n ≤ dataLimit n := Nat.le_add_right ..
  have b := flatten_room (e.more (b := dataLimit n) (by omega)) (by omega)
  have l := le_trans b (Nat.mul_le_mul_right (wordRoom n (dataLimit n)) sz)
  have r := realizes (room := stripLimit n) cap _ m [] e (by
    rw [stripLimit,Nat.add_mul,List.length_nil,Nat.add_zero]
    exact Nat.add_le_add_right l _) (stream_agrees n m).2.2
  unfold Executes at r
  rw [List.append_nil] at r
  exact r.more (Nat.add_le_add_right sz _)

theorem online_time {n u c t : ℕ} (s : u ≤ rootSize n+c*stepSize n)
    (b : ((c+t : ℕ) : ℚ) ≤ streamRate n * (24889/10000 : ℚ)^n) :
    (u : ℚ) ≤ onlineRate n * (24889/10000 : ℚ)^n := by
  have h : (c : ℚ) ≤ streamRate n * (24889/10000 : ℚ)^n :=
    le_trans (by exact_mod_cast Nat.le_add_right c t) b
  have a : (1:ℚ) ≤ (24889/10000 : ℚ)^n := one_le_pow₀ (by norm_num)
  calc
    _ ≤ (rootSize n : ℚ)+c*stepSize n := by exact_mod_cast s
    _ ≤ rootSize n * (24889/10000 : ℚ)^n +
        (streamRate n * (24889/10000 : ℚ)^n)*stepSize n :=
      add_le_add (le_mul_of_one_le_right (by positivity) a)
        (mul_le_mul_of_nonneg_right h (by positivity))
    _ = _ := by unfold onlineRate; push_cast; ring

end PolyspacePoset.Store
