import URMPostorderGraphClocks
import URMPostorderGraphMachine

/-!
A planner contract ending before the final setup passes. Decode
commands directly from the client's tape. The table representation
and local event implementation are still parameters.
-/
namespace URMBitRun.Graph.Clocks
open Trial Setup Script Width
variable {p w : Nat} {α : Type}

def read (w t : Nat) (tables : α → List Table × Table) (s : Client (Data α)) :
    Env t × Table :=
  let z := s.2.2
  ((Tape.view w t z.script,(tables z.payload).1),(tables z.payload).2)

theorem read_start {t : Nat} (tail : Word) (d : Code p w t)
    (tables : α → List Table × Table) (x : α) (empty : tables x = ([],[])) :
    read w t tables (client tail d x) = ((emit d [],[]),[]) := by
  simp only [read,client,Tape.recover,empty]

variable {make : Planner α} {cost : α → Nat} {z x : α}
  {call : Handler (Client (Data α))} {good : Client (Data α) → Prop}
  {act : Word → Client (Data α) → Client (Data α)} {U L P T : Nat}

theorem launch (es : List (Row p w)) (tail : Word) (best : Keyed.Best)
    (branch : Keyed.Branch (width es) (key (width es+1)))
    (tables : α → List Table × Table)
    (build : Span (prep (step make)) (Process.used (size (bits cost))) L
      (ready es tail (blank z)) U (serial es tail (tree es) x))
    (service : Service call (size (bits cost)) (total (width es+1)) P T good act)
    (hx : good (client tail (tree es) x)) (empty : tables x = ([],[]))
    (event : let b := width es+1
             let decode := read w (width es) tables
             ∀ pre u post, rounds (total b) (tree es).nodes = pre ++ u::post →
              u.length = total b → ∀ y, good y → y = post.foldr act (client tail (tree es) x) →
              decode (act u y) =
                (jobs (Keyed.rules best branch)).event (key b) (proposal b) (value u) (decode y)) :
    let N := (packet es).length
    let b := width es+1
    let C := (Tape.file (tree es)).length
    let a := total b
    let D := (tree es).nodes
    let M := max (serial_space N tail.length C b (cost x)) (space N tail.length C D b (cost x))
    ∃ n y, n ≤ 7*N + (U + Serial.time (tree es) + time N tail.length C b) + 4 + D*cycle a + (D*2^a)*T ∧
      Run (run (blank z) (step make) call) (input es tail) n (.solve (Trial.start 0 a,y)) ∧
      read w (width es) tables y =
        (([],[table (Keyed.rules best branch) (proposal b) (tree es)]),[]) ∧
      ∀ k s, Run (run (blank z) (step make) call) (input es tail) k s → k ≤ n ∧
        Process.space (size (bits cost)) s ≤
          max (5*N+tail.length+8+bits cost (blank z)) (max (max L M) (D+a+2+P)) + 2 := by
  intro N b C a D M
  obtain ⟨i,hi,script⟩ := produce make cost es tail (tree es) x
  obtain ⟨k,le,r⟩ := install make cost es tail (tree es) x
  have first := build.lift (g := prep (step make)) (space := Process.used (size (bits cost)))
    (limit := max L M) id (fun _ h => Nat.le_trans h (Nat.le_max_left _ _)) (fun _ _ e => e)
  have middle := script.lift (g := prep (step make)) (space := Process.used (size (bits cost)))
    (limit := max L M) id (fun _ h =>
      Nat.le_trans h (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)))
    (fun _ _ e => e)
  have last := r.lift (g := prep (step make)) (space := Process.used (size (bits cost)))
    (limit := max L M) id (fun _ h =>
      Nat.le_trans h (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))
    (fun _ _ e => e)
  obtain ⟨n,y,small,trace,result,peak⟩ := machine es tail best branch (read w (width es) tables)
    (h := proposal b) ((first.append middle).append last) (stop make tail (tree es) x)
    service hx (read_start tail (tree es) tables x empty) event
  refine ⟨n,y,?_,trace,result,peak⟩
  have le' : k ≤ time N tail.length C b := le
  have core : 7*N + (U + i + k) + 4 + D*cycle a + (D*2^a)*T ≤
      7*N + (U + Serial.time (tree es) + time N tail.length C b) + 4 + D*cycle a + (D*2^a)*T := by
    omega
  exact Nat.le_trans small core

/-- A polynomial envelope for the new passes. No assertion about
the running time or storage of the planner. The two products bound
the script length and the serial time separately. -/
def envelope (N : Nat) :=
  let b := 8*N+5
  let d := (2*N+1)*(3*b+2)
  let C := d*(2*b+N+6)
  let S := d*(2*b+N+8)
  let W := 121*b+22+(b+1)*(42*b+12)
  3*N+10*C+6*S+14*d+10*b+W+70

theorem polynomial (es : List (Row p w)) (s X : Nat) :
    let N := (packet es).length
    let b := width es+1
    let C := (Tape.file (tree es)).length
    time N s C b + Serial.time (tree es) ≤ envelope N + s ∧
    space N s C (tree es).nodes b X ≤ envelope N + s + X ∧
    serial_space N s C b X ≤ envelope N + s + X := by
  intro N b C
  have size : es.length ≤ N ∧ w ≤ N := by
    simp only [N,packet,Packet.file,Packet.unary,List.length_append,List.length_replicate]
    omega
  obtain ⟨hw,hd⟩ := resources es
  have ht := URMSeparator.Build.treewidth_bound names es
  have hb : b ≤ 8*N+5 := by
    unfold b
    have h := resources es
    have t := URMSeparator.Build.treewidth_bound names es
    omega
  have nodes : (tree es).nodes ≤ (2*es.length+1)*(3*b+2) := by
    have h := resources es
    rw [length_emit,List.length_nil,Nat.add_zero,URMSeparator.Slots.budget] at h
    exact h.2
  have d : (tree es).nodes ≤ (2*N+1)*(3*(8*N+5)+2) :=
    Nat.le_trans nodes (Nat.mul_le_mul (by omega) (by omega))
  have c : C ≤ (2*N+1)*(3*(8*N+5)+2)*(2*(8*N+5)+N+6) :=
    Nat.le_trans (Tape.bound _) (Nat.mul_le_mul d (show 2*b+w+6 ≤ 2*(8*N+5)+N+6 by omega))
  have hb' : b = width es+1 := rfl
  have se : Serial.time (tree es) ≤ Serial.envelope (width es) w (tree es).nodes :=
    Serial.time_bound (tree es)
  have e : Serial.envelope (width es) w (tree es).nodes ≤
      (b+2) + 6*((b+2) + (2*N+1)*(3*(8*N+5)+2)*(2*(8*N+5)+N+8)) := by
    have m : (tree es).nodes*(2*(width es+1)+w+6) ≤
        (tree es).nodes*(2*(8*N+5)+N+8) :=
      Nat.mul_le_mul_left _ (by omega)
    have n : (tree es).nodes*(2*(8*N+5)+N+8) ≤
        (2*N+1)*(3*(8*N+5)+2)*(2*(8*N+5)+N+8) :=
      Nat.mul_le_mul_right _ d
    have q := Nat.le_trans m n
    unfold Serial.envelope
    omega
  have l : (b+1).log2 ≤ 8*N+5+1 :=
    Nat.le_trans (Nat.log2_le_self (b+1)) (show b+1 ≤ 8*N+5+1 by omega)
  have v : (b+1).log2*(42*b+12) ≤ (8*N+5+1)*(42*(8*N+5)+12) :=
    Nat.mul_le_mul l (show 42*b+12 ≤ 42*(8*N+5)+12 by omega)
  simp only [time,space,Width.time,serial_space,Serial.envelope,envelope] at *
  omega

end URMBitRun.Graph.Clocks

#print axioms URMBitRun.Graph.Clocks.read_start
#print axioms URMBitRun.Graph.Clocks.launch
#print axioms URMBitRun.Graph.Clocks.polynomial
