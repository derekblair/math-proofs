import URMPostorderGraphDispatch

/-!
Identify the exact physical state after every full block of offers.
The word with value zero occurs last in execution order. The positive
suffix of the list fold leaves the command mounted. The single close
therefore always has a live, correctly decoded script.
-/
set_option autoImplicit false
namespace URMBitRun.Graph.Offers
open Trial Script Commit Ledger Dispatch
variable {σ : Type} {p w t j R D C : Nat} {best : Keyed.Best} {branch : Keyed.Branch t j}
  {e : Env t} {x : Table} {d : DeskOf σ}

private theorem splitBlock (k : Nat) :
    ∃ u us, block k [] = u::us ∧ value u = 0 ∧ ∀ v ∈ us, value v ≠ 0 := by
  have all : (block k []).map value = List.range (2^k) := by simpa [value] using indices k []
  obtain ⟨n,q⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.pow_pos (by decide : 0 < 2) (n := k)))
  rw [q,List.range_succ_eq_map] at all
  cases a : block k [] with
  | nil => rw [a,List.map_nil] at all; contradiction
  | cons u us =>
    rw [a,List.map_cons] at all
    obtain ⟨head,tail⟩ := List.cons.inj all
    refine ⟨u,us,rfl,head,?_⟩
    intro v m z
    have hit := List.mem_map_of_mem (f := value) m
    rw [tail,z] at hit
    simp at hit

variable (lim : Limited best branch R) (h : Nat)
include lim

private theorem take (u : Word) (s : Valid w j R D C e x) (live : e.1 ≠ [])
    (eq : Handoff.decode w t read d = (e,x)) :
    let z := (work best branch).event j h (value u) (e,x)
    Valid w j R D C z.1 z.2 ∧ act w h best branch u d = result w z.1 z.2 := by
  exact ⟨advance s live lim h (value u),by simp [act,eq,live]⟩

/-- Positive offers preserve the physical script and permit another
offer on the same operands, with the new accumulator. -/
theorem positives (us : List Word) (pos : ∀ u ∈ us, value u ≠ 0)
    (s : Valid w j R D C e x) (live : e.1 ≠ []) (eq : Handoff.decode w t read d = (e,x)) :
    let a := us.foldr (fun u => (work best branch).event j h (value u)) (e,x)
    let r := us.foldr (act w h best branch) d
    Valid w j R D C a.1 a.2 ∧ a.1 = e ∧ Handoff.decode w t read r = a := by
  induction us with
  | nil => exact ⟨s,rfl,eq⟩
  | cons u us ih =>
    obtain ⟨ok,same,q⟩ := ih (fun v m => pos v (List.mem_cons_of_mem _ m))
    obtain ⟨next,desk⟩ := take lim h u ok (by rw [same]; exact live) q
    simp only [List.foldr_cons]
    refine ⟨next,?_,?_⟩
    · rw [Jobs.event,ite_eq_right (pos u List.mem_cons_self)]
      exact same
    · rw [desk,decoded _ _ next.safe next.code]

theorem pass (s : Valid w j R D C e []) (live : e.1 ≠ [])
    (eq : Handoff.decode w t read d = (e,[]))
    (l : (args e).1.length ≤ 2^j) (r : (args e).2.1.length ≤ 2^j) :
    let y := (work best branch).node h e
    Valid w j R D C y [] ∧
      (block (j+(j+h)) []).foldr (act w h best branch) d = result w y [] := by
  obtain ⟨u,us,part,_,pos⟩ := splitBlock (j+(j+h))
  obtain ⟨ok,same,q⟩ := positives lim h us pos s live eq
  obtain ⟨next,desk⟩ := take lim h u ok (by rw [same]; exact live) q
  have close := (work best branch).close j h e l r
  rw [part,List.foldr_cons] at close
  rw [part,List.foldr_cons]
  let output (z : Env t × Table) :=
    Valid w j R D C z.1 z.2 ∧
      act w h best branch u (us.foldr (act w h best branch) d) = result w z.1 z.2
  change output ((work best branch).node h e,(work best branch).empty)
  rw [← close]
  exact ⟨next,desk⟩

private theorem walk (n : Nat) (s : Valid w j R D C e [])
    (len : e.1.length = n+1) (eq : Handoff.decode w t read d = (e,[]))
    (room : (work best branch).Fits j h (n+1) e) :
    (rounds (j+(j+h)) (n+1)).foldr (act w h best branch) d =
      result w ((work best branch).eval h (n+1) e) [] := by
  induction n generalizing e d with
  | zero =>
    have live : e.1 ≠ [] := List.length_pos_iff.mp (by omega)
    rw [rounds,List.foldr_append,rounds,List.foldr_nil,Jobs.eval,Jobs.eval]
    exact (pass lim h s live eq room.1 room.2.1).2
  | succ n ih =>
    have live : e.1 ≠ [] := List.length_pos_iff.mp (by omega)
    obtain ⟨ok,r⟩ := pass lim h s live eq room.1 room.2.1
    rw [rounds,List.foldr_append,r,Jobs.eval]
    refine ih ok ?_ (decoded _ _ ok.safe ok.code) room.2.2
    change e.1.tail.length = _
    rw [List.length_tail]; omega

/-- The waiting stack holds exactly one stashed table, including its
delimiter when the result has no rows. No local work state survives. -/
theorem root (d : Code p w t) :
    let a := Keyed.rules best branch
    let e := (([] : List (Cmd t)),[table a h d])
    (rounds (j+(j+h)) d.nodes).foldr (act w h best branch) (Handoff.empty d) =
      result (σ := σ) w e [] := by
  have block := Script.execute (Keyed.rules best branch) j h d
    (Keyed.fits best branch h d) [] []
  have exactRun (n : Nat) (len : d.nodes = n+1) :
      (rounds (j+(j+h)) d.nodes).foldr (act w h best branch) (Handoff.empty d) =
        result (σ := σ) w ((work best branch).eval h d.nodes (emit d [],[])) [] := by
    have g := Ledger.start d j R
    have fit : (work best branch).Fits j h d.nodes (emit d [],[]) := block.1
    rw [len] at fit ⊢
    refine walk lim h n g ?_ ?_ fit
    · simp [length_emit,len]
    · change ((Tape.view w t (Tape.file d),[]),[]) = _
      rw [Tape.recover]
  have nonzero : d.nodes ≠ 0 := by cases d <;> simp [URMSeparator.Slots.Tree.nodes]
  obtain ⟨n,len⟩ := Nat.exists_eq_succ_of_ne_zero nonzero
  have eq := exactRun n len
  rw [work,block.2] at eq
  exact eq

end URMBitRun.Graph.Offers

#print axioms URMBitRun.Graph.Offers.positives
#print axioms URMBitRun.Graph.Offers.pass
#print axioms URMBitRun.Graph.Offers.root
