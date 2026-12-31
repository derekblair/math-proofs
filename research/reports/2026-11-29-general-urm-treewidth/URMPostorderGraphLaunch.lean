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
      (ready es tail (blank z)) U (handoff es tail (tree es) x))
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
    let M := space N tail.length C D b (cost x)
    ∃ n y, n ≤ 7*N + (U + time N tail.length C b) + 4 + D*cycle a + (D*2^a)*T ∧
      Run (run (blank z) (step make) call) (input es tail) n (.solve (Trial.start 0 a,y)) ∧
      read w (width es) tables y =
        (([],[table (Keyed.rules best branch) (proposal b) (tree es)]),[]) ∧
      ∀ k s, Run (run (blank z) (step make) call) (input es tail) k s → k ≤ n ∧
        Process.space (size (bits cost)) s ≤
          max (5*N+tail.length+8+bits cost (blank z)) (max (max L M) (D+a+2+P)) + 2 := by
  intro N b C a D M
  obtain ⟨k,le,r⟩ := install make cost es tail (tree es) x
  have first := build.lift (g := prep (step make)) (space := Process.used (size (bits cost)))
    (limit := max L M) id (fun _ h => Nat.le_trans h (Nat.le_max_left _ _)) (fun _ _ e => e)
  have last := r.lift (g := prep (step make)) (space := Process.used (size (bits cost)))
    (limit := max L M) id (fun _ h => Nat.le_trans h (Nat.le_max_right _ _)) (fun _ _ e => e)
  obtain ⟨n,y,small,trace,result,peak⟩ := machine es tail best branch (read w (width es) tables)
    (h := proposal b) (first.append last) (stop make tail (tree es) x)
    service hx (read_start tail (tree es) tables x empty) event
  refine ⟨n,y,Nat.le_trans small ?_,trace,result,peak⟩
  exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.add_le_add_left (Nat.add_le_add_left le _) _) _) _) _

/-- A polynomial envelope for the new passes. No assertion about
the running time or storage of the planner. -/
def envelope (N : Nat) :=
  let b := 8*N+5
  let d := (2*N+1)*(3*b+2)
  let C := d*(2*b+N+6)
  let W := 121*b+22+(b+1)*(42*b+12)
  3*N+2*C+d+b+W+22

theorem polynomial (es : List (Row p w)) (s X : Nat) :
    let N := (packet es).length
    let b := width es+1
    let C := (Tape.file (tree es)).length
    time N s C b ≤ envelope N + s ∧
    space N s C (tree es).nodes b X ≤ envelope N + s + X := by
  intro N b C
  have small : es.length ≤ N ∧ w ≤ N := by
    simp only [N,packet,Packet.file,Packet.unary,List.length_append,List.length_replicate]
    omega
  obtain ⟨hw,hd⟩ := resources es
  have ht := URMSeparator.Build.treewidth_bound names es
  have hb : b ≤ 8*N+5 := by unfold b; omega
  rw [length_emit,List.length_nil,Nat.add_zero,URMSeparator.Slots.budget] at hd
  have d : (tree es).nodes ≤ (2*N+1)*(3*(8*N+5)+2) :=
    Nat.le_trans hd (Nat.mul_le_mul (by omega) (by unfold b at hb; omega))
  have c : C ≤ (2*N+1)*(3*(8*N+5)+2)*(2*(8*N+5)+N+6) :=
    Nat.le_trans (Tape.bound _) (Nat.mul_le_mul d (show 2*b+w+6 ≤ 2*(8*N+5)+N+6 by omega))
  have l := Nat.le_trans (Nat.log2_le_self (b+1)) (show b+1 ≤ 8*N+5+1 by omega)
  have v := Nat.mul_le_mul l (show 42*b+12 ≤ 42*(8*N+5)+12 by omega)
  simp only [time,space,Width.time,envelope]
  omega

end URMBitRun.Graph.Clocks

#print axioms URMBitRun.Graph.Clocks.read_start
#print axioms URMBitRun.Graph.Clocks.launch
#print axioms URMBitRun.Graph.Clocks.polynomial
