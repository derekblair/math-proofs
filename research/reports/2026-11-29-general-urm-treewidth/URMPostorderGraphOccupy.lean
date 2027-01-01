import URMPostorderGraphAllot

/-!
Build the vacancy tape for a junction from just the unary slot
count and the request stack. Clear every inherited slot before
allocating any new slot, even if its owner is the very last name.
Return an assignment with no request or vacancy stacks left.
-/
set_option autoImplicit false
namespace URMBitRun.Graph.Occupy
open URMSeparator.Slots
open Trial (Word)
open Allot (bank marks requests)
variable {t : Nat}

inductive State where
  | seed (input : Word) (count : Nat) (avail : Word)
  | ask (input avail rev : Word)
  | read (input avail rev spent : Word)
  | write (input avail rev spent : Word)
  | back (input avail rev spent : Word)
  | turn (rev avail input : Word)
  | run (s : Allot.State)
  deriving DecidableEq, Repr

def step : State → Option State
  | .seed xs (n+1) a => some (.seed xs n (true::a))
  | .seed xs 0 a => some (.ask xs a [])
  | .ask (false::xs) a o => some (.ask xs a (false::o))
  | .ask (true::xs) a o => some (.read xs a (true::o) [])
  | .ask [] a o => some (.turn o a [])
  | .read (true::xs) (b::a) o d => some (.read xs a (true::o) (b::d))
  | .read (false::xs) (_::a) o d => some (.write xs a (false::o) d)
  | .read .. => none
  | .write xs a o d => some (.back xs (false::a) o d)
  | .back xs a o (b::d) => some (.back xs (b::a) o d)
  | .back xs a o [] => some (.ask xs a o)
  | .turn (b::o) a xs => some (.turn o a (b::xs))
  | .turn [] a xs => some (.run (.ask xs a [] 0))
  | .run s => (Allot.step s).map .run

def cells : State → Nat
  | .seed xs n a => xs.length+n+a.length+4
  | .ask xs a o | .turn o a xs => xs.length+a.length+o.length+4
  | .read xs a o d | .write xs a o d | .back xs a o d =>
    xs.length+a.length+o.length+d.length+4
  | .run s => Allot.cells s+1

theorem growth (s u : State) (e : step s = some u) : cells u ≤ cells s+1 := by
  unfold step at e
  split at e
  all_goals first
    | contradiction
    | (obtain ⟨z,h,rfl⟩ := Option.map_eq_some_iff.mp e
       have := Allot.growth _ _ h
       simp only [cells]; omega)
    | (cases e; simp only [cells,Allot.cells,List.length_cons,List.length_nil]; omega)

private theorem seed (xs a : Word) (n : Nat) :
    Run step (.seed xs n a) (n+1) (.ask xs (List.replicate n true ++ a) []) := by
  induction n generalizing a with
  | zero => exact .one rfl
  | succ n ih =>
    rw [List.replicate_succ',List.append_assoc,List.singleton_append]
    exact .next rfl (ih _)

private theorem empty (k n : Nat) : bank [] k n = List.replicate n true := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    rw [bank,List.replicate_succ,ih]
    simp

private theorem same {a b : List Nat} {k : Nat}
    (e : ∀ v, k ≤ v → (v ∈ a ↔ v ∈ b)) (n : Nat) : bank a k n = bank b k n := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    rw [bank,bank,ih (k := k+1) (by intro v hv; exact e _ (by omega))]
    simp only [e k (Nat.le_refl k)]

/-- Stop just before the return from a unary index. At depth i the
saved bits are exactly those above the selected slot. -/
private theorem mark (xs o d : Word) (used : List Nat) (i k n : Nat) (ok : i < n) :
    Run step (.read (Packet.unary i ++ xs) (bank used k n) o d) (2*i+2)
      (.back xs (bank ((k+i)::used) k n) ((Packet.unary i).reverse ++ o) d) := by
  induction i generalizing o d k n with
  | zero =>
    cases n with
    | zero => omega
    | succ n =>
      have e : bank (k::used) (k+1) n = bank used (k+1) n := by
        apply same
        intro v hv
        simp [show v ≠ k by omega]
      rw [Nat.add_zero k,bank,bank,e]
      have no : decide (k ∉ k::used) = false := by simp
      rw [no]
      exact .next rfl (.one rfl)
  | succ i ih =>
    cases n with
    | zero => omega
    | succ n =>
      have u := ih (true::o) (decide (k ∉ used)::d) (k+1) n (by omega)
      have keep : decide (k ∉ (k+(i+1))::used) = decide (k ∉ used) := by
        simp
      rw [bank,bank,keep,show k+(i+1) = k+1+i by omega,
        show Packet.unary (i+1) = true::Packet.unary i from rfl,
        List.reverse_cons,List.append_assoc,List.singleton_append,
        show 2*(i+1)+2 = (2*i+2+1)+1 by omega]
      exact .next rfl (u.append (.one rfl))

def inherited (j out : List Nat) (r : Map t) :=
  marks (j.filter fun x => decide (x ∈ out)) r

private theorem prepare (j out : List Nat) (r : Map t) (used : List Nat) (o : Word) :
    ∃ n, n ≤ j.length*(2*t+4) ∧
      Run step (.ask (requests out r j) (bank used 0 (t+1)) o) n
        (.ask [] (bank (inherited j out r ++ used) 0 (t+1)) ((requests out r j).reverse ++ o)) := by
  induction j generalizing used o with
  | nil => exact ⟨0,Nat.zero_le _,.nil _⟩
  | cons x xs ih =>
    rw [List.length_cons,Nat.succ_mul,requests]
    by_cases h : x ∈ out
    · have keep : inherited (x::xs) out r = (r x).val :: inherited xs out r := by
        simp [inherited,marks,h]
      have eq : bank (inherited xs out r ++ (r x).val::used) 0 (t+1) =
          bank (((r x).val::inherited xs out r) ++ used) 0 (t+1) := by
        apply same
        intro v _
        simp only [List.mem_append,List.mem_cons]
        grind
      have a := mark (requests out r xs) (true::o) [] used (r x).val 0 (t+1) (r x).isLt
      rw [Nat.zero_add] at a
      obtain ⟨m,b,u⟩ := ih ((r x).val::used) ((Tape.slot (r x)).reverse ++ true::o)
      rw [eq] at u
      simp only [ite_eq_left h,keep,List.reverse_cons,List.reverse_append,List.append_assoc,
        List.singleton_append]
      refine ⟨_,?_,.next rfl (a.append (.next rfl u))⟩
      have := (r x).isLt
      omega
    · have skip : inherited (x::xs) out r = inherited xs out r := by simp [inherited,h]
      obtain ⟨m,b,u⟩ := ih used (false::o)
      rw [ite_eq_right h,skip,List.reverse_cons,List.append_assoc,List.singleton_append]
      exact ⟨m+1,by omega,.next rfl u⟩

private theorem turn (o a xs : Word) :
    Run step (.turn o a xs) (o.length+1) (.run (.ask (o.reverse ++ xs) a [] 0)) := by
  induction o generalizing xs with
  | nil => exact .one rfl
  | cons b o ih =>
    rw [List.length_cons,List.reverse_cons,List.append_assoc,List.singleton_append]
    exact .next rfl (ih _)

private theorem run {s u : Allot.State} {n : Nat} (a : Run Allot.step s n u) :
    Run step (.run s) n (.run u) := by
  induction a with
  | nil => exact .nil _
  | next e _ ih => exact .next (by simp only [step,e,Option.map_some]) ih

def start (j out : List Nat) (r : Map t) := State.seed (requests out r j) (t+1) []

def finish (j out : List Nat) (r : Map t) := State.run (Allot.finish j out r)

def time (q t : Nat) := q*(6*t+10)+2*t+7

theorem pass (j out : List Nat) (r : Map t) (nd : j.Nodup) (room : j.length ≤ t+1) :
    ∃ m, m ≤ time j.length t ∧ Run step (start j out r) m (finish j out r) := by
  have s := seed (requests out r j) [] (t+1)
  rw [List.append_nil,← empty 0] at s
  obtain ⟨n,b,p⟩ := prepare j out r [] []
  rw [List.append_nil,List.append_nil] at p
  have z := turn (requests out r j).reverse (bank (inherited j out r) 0 (t+1)) []
  rw [List.length_reverse,List.reverse_reverse,List.append_nil] at z
  obtain ⟨m,c,a⟩ := Allot.pass j out r nd room
  refine ⟨_,?_,s.append (p.append (.next rfl (z.append (run a))))⟩
  have l := Allot.size j out r
  unfold time
  unfold Allot.time at c
  rw [show 6*t+10 = (2*t+4)+(t+2)+(3*t+4) by omega,
    Nat.mul_add j.length _ (3*t+4),Nat.mul_add j.length _ (t+2)]
  omega

theorem peak {j out : List Nat} {r : Map t} (nd : j.Nodup) (room : j.length ≤ t+1)
    {i : Nat} {s : State} (u : Run step (start j out r) i s) :
    i ≤ time j.length t ∧ cells s ≤ j.length*(t+2)+t+5+time j.length t := by
  obtain ⟨m,b,q⟩ := pass j out r nd room
  have l := Nat.le_trans (q.split rfl u).1 b
  have c := u.growth cells growth
  simp only [start,cells,List.length_nil] at c
  have := Allot.size j out r
  exact ⟨l,Nat.le_trans c (by omega)⟩

end URMBitRun.Graph.Occupy

#print axioms URMBitRun.Graph.Occupy.step
#print axioms URMBitRun.Graph.Occupy.growth
#print axioms URMBitRun.Graph.Occupy.pass
#print axioms URMBitRun.Graph.Occupy.peak
