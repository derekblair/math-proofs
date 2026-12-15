import MathProofs.PolyspacePoset.WriterFlight

/-! Refine each interpreter move by a bounded run of the combined
machine. The proof includes initialization, writes to the program
stack, all counter updates and all reads of the input and work tape. -/
namespace PolyspacePoset.Store.Physical
open Machine Serial

variable {n : ℕ}

theorem realize_move (s : Heads) (a : (controller n).size s ≤ totalRoom n)
    (l : (controller n).legal s) (b : (controller n).size ((controller n).step s) ≤ totalRoom n) :
    Flight (runtime n) (allBits n) (perMove n) (.run s) (.run ((controller n).step s)) := by
  cases h : port s with
  | some q =>
    change Allowed (producer n) s at l
    rw [Allowed,h] at l
    exact producer_flight a h l
  | none =>
    refine (Flight.one (run_fits a) ?_ ?_ (run_fits b)).more (by unfold perMove; omega)
    · intro q g
      change port s = some q at g
      rw [h] at g
      contradiction
    · simp only [runtime,stroke,h,controller,ordinary h (fun _ => []) (producer n).issue]

theorem path_run {x y : Heads} {t : ℕ} (p : Path (producer n) (totalRoom n) t x y) :
    Flight (controller n) (totalRoom n) t x y := by
  induction p with
  | done g => exact Flight.done g
  | next g v h ih => exact (Flight.one g v rfl h.start).trans ih |>.more (by omega)

def rawRate (n : ℕ) := moveRate n * perMove n

theorem room_poly : Poly totalRoom :=
  ((limit_poly.add root_poly).add (depth_poly.mul child_poly)).add (.const 1)

theorem per_poly : Poly perMove :=
  ((Poly.const 3).mul source_poly).add (.const 3)

theorem raw_poly : Poly rawRate := move_poly.mul per_poly

theorem all_poly : Poly allBits :=
  ((Poly.const 4).mul ((room_poly.add source_poly).add ((Poly.const 2).mul per_poly))).add
    (.const 8)

theorem raw_time {u t : ℕ} (a : u ≤ t*perMove n)
    (h : (t : ℚ) ≤ moveRate n*(24889/10000 : ℚ)^n) :
    (u : ℚ) ≤ rawRate n*(24889/10000 : ℚ)^n := by
  calc
    _ ≤ (t : ℚ)*perMove n := by exact_mod_cast a
    _ ≤ moveRate n*(24889/10000 : ℚ)^n*perMove n :=
      mul_le_mul_of_nonneg_right h (by positivity)
    _ = _ := by unfold rawRate; rw [Nat.cast_mul,mul_right_comm]

def runSteps (n : ℕ) (m : Memory) :=
  (1+(2*rootBound n+(stream n m).calls*(2*childBound n)))*perMove n

theorem measured_run (n : ℕ) [PartialOrder (Point (shape n))] [DecidableLT (Point (shape n))]
    (x : Fin (n*n) → Bool) (pm : Reads false (inputBits n x) (shape n)) :
    ∃ r : Strip, outputs n r ∧
      Flight (runtime n) (allBits n) (runSteps n (inputBits n x)) (.run (initialState n x)) (.run (ready [] r)) := by
  let m := inputBits n x
  obtain ⟨_,a,b,c,_,_⟩ := stream_execution n m pm
  have cap : outBase n+digits n+(n+1) ≤ dataLimit n := by
    unfold dataLimit dataSpace readFee seekFee
    omega
  have init : initialState n x = start n m := by rw [initialState,padded_ok]; rfl
  have g := physical_run n m
  dsimp only at g
  rw [← init] at g
  have h := (path_run g).lift State.run (fun _ => run_fits) realize_move
  refine ⟨_,?_,h⟩
  dsimp only [outputs]
  rw [data_length,slice_data _ cap,slice_data _ (by omega)]
  exact ⟨rfl,a,b,c⟩

theorem integrated_run (n : ℕ) [PartialOrder (Point (shape n))] [DecidableLT (Point (shape n))]
    (x : Fin (n*n) → Bool) (pm : Reads false (inputBits n x) (shape n)) :
    ∃ (t : ℕ) (r : Strip), outputs n r ∧ (t : ℚ) ≤ rawRate n*(24889/10000 : ℚ)^n ∧
      Flight (runtime n) (allBits n) t (.run (initialState n x)) (.run (ready [] r)) := by
  obtain ⟨r,out,h⟩ := measured_run n x pm
  have tm := (stream_execution n _ pm).2.2.2.2.1
  exact ⟨_,r,out,raw_time le_rfl (move_time le_rfl tm),h⟩

end PolyspacePoset.Store.Physical
