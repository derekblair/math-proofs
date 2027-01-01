import URMPostorderGraphVacant
import URMPostorderGraphTape

/-!
Least-free assignment at a junction. A true request carries the
inherited slot as a terminated unary word. A false request consumes
the first remaining vacancy. The vacancy tape starts at index zero
and never rewinds. The output is the reversal of the concatenated
slot words, including all inherited slots in their original places.
-/
set_option autoImplicit false
namespace URMBitRun.Graph.Allot
open URMSeparator.Slots
open Trial (Word)
variable {t : Nat}

/-- Only these stacks participate in the scan. Both counters are unary. -/
inductive State where
  | ask (input avail out : Word) (k : Nat)
  | copy (input avail out : Word) (k : Nat)
  | seek (input avail out : Word) (k : Nat)
  | emit (input avail out : Word) (k spent : Nat)
  | reset (input avail out : Word) (spent k : Nat)
  | clean (avail out : Word) (k : Nat)
  | done (out : Word)
  deriving DecidableEq, Repr

def step : State → Option State
  | .ask [] a o k => some (.clean a o k)
  | .ask (true::xs) a o k => some (.copy xs a o k)
  | .ask (false::xs) a o k => some (.seek xs a o k)
  | .copy (true::xs) a o k => some (.copy xs a (true::o) k)
  | .copy (false::xs) a o k => some (.ask xs a (false::o) k)
  | .seek xs (false::a) o k => some (.seek xs a o (k+1))
  | .seek xs (true::a) o k => some (.emit xs a o k 0)
  | .emit xs a o (k+1) d => some (.emit xs a (true::o) k (d+1))
  | .emit xs a o 0 d => some (.reset xs a (false::o) d 0)
  | .reset xs a o (d+1) k => some (.reset xs a o d (k+1))
  | .reset xs a o 0 k => some (.ask xs a o (k+1))
  | .clean (_::a) o k => some (.clean a o k)
  | .clean [] o (k+1) => some (.clean [] o k)
  | .clean [] o 0 => some (.done o)
  | _ => none

def cells : State → Nat
  | .ask xs a o k | .copy xs a o k | .seek xs a o k => xs.length+a.length+o.length+k+3
  | .emit xs a o k d | .reset xs a o d k => xs.length+a.length+o.length+k+d+3
  | .clean a o k => a.length+o.length+k+3
  | .done o => o.length+3

theorem growth (s u : State) (e : step s = some u) : cells u ≤ cells s+1 := by
  unfold step at e
  split at e <;> first | contradiction | (cases e; simp only [cells,List.length_cons,List.length_nil]; omega)

private theorem copy (xs a o : Word) (k i : Nat) :
    Run step (.copy (Packet.unary i ++ xs) a o k) (i+1)
      (.ask xs a ((Packet.unary i).reverse ++ o) k) := by
  induction i generalizing o with
  | zero => exact .one rfl
  | succ i ih =>
    rw [show Packet.unary (i+1) = true::Packet.unary i from rfl,
      List.reverse_cons,List.append_assoc,List.singleton_append]
    exact .next rfl (ih _)

private theorem emit (xs a o : Word) (k d : Nat) :
    Run step (.emit xs a o k d) (k+1)
      (.reset xs a ((Packet.unary k).reverse ++ o) (d+k) 0) := by
  induction k generalizing d o with
  | zero => exact .one rfl
  | succ k ih =>
    rw [show Packet.unary (k+1) = true::Packet.unary k from rfl,
      List.reverse_cons,List.append_assoc,List.singleton_append,
      show d+(k+1) = d+1+k by omega]
    exact .next rfl (ih _ _)

private theorem reset (xs a o : Word) (d k : Nat) :
    Run step (.reset xs a o d k) (d+1) (.ask xs a o (k+d+1)) := by
  induction d generalizing k with
  | zero => exact .one rfl
  | succ d ih =>
    rw [show k+(d+1) = k+1+d by omega]
    exact .next rfl (ih _)

private theorem clean (a o : Word) (k : Nat) :
    Run step (.clean a o k) (a.length+k+1) (.done o) := by
  induction a with
  | nil =>
    rw [List.length_nil,Nat.zero_add]
    induction k with
    | zero => exact .one rfl
    | succ k ih => exact .next rfl ih
  | cons x a ih =>
    rw [List.length_cons,show a.length+1+k = a.length+k+1 by omega]
    exact .next rfl ih

/-- Specification of the suffix of the availability tape. -/
def bank (used : List Nat) (k : Nat) : Nat → Word
  | 0 => []
  | n+1 => decide (k ∉ used) :: bank used (k+1) n

theorem bank_length (used : List Nat) (k n : Nat) : (bank used k n).length = n := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih => rw [bank,List.length_cons,ih]

private theorem passed {i k : Nat} (h : i < k) (used : List Nat) (n : Nat) :
    bank (i::used) k n = bank used k n := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    rw [bank,bank,ih (by omega)]
    simp [show k ≠ i by omega]

private theorem seek (xs o : Word) {used : List Nat} {i : Nat} (miss : i ∉ used)
    (before : ∀ v < i, v ∈ used) (k n : Nat) (lo : k ≤ i) (hi : i < k+n) :
    ∃ m, m ≤ n ∧ Run step (.seek xs (bank used k n) o k) m
      (.emit xs (bank used (i+1) (k+n-(i+1))) o i 0) := by
  induction n generalizing k with
  | zero => omega
  | succ n ih =>
    rw [bank]
    by_cases eq : k = i
    · subst k
      rw [decide_eq_true miss,show i+(n+1)-(i+1) = n by omega]
      exact ⟨1,by omega,.one rfl⟩
    · have h := before k (by omega)
      obtain ⟨m,b,r⟩ := ih (k+1) (by omega) (by omega)
      rw [show k+(n+1) = k+1+n by omega]
      simp only [h,not_true_eq_false,decide_false]
      exact ⟨m+1,by omega,.next rfl r⟩

def marks (seen : List Nat) (r : Map t) := seen.map fun x => (r x).val

private theorem vacancy {seen : List Nat} (r : Map t) (room : seen.length < t+1) :
    let i := (fresh (seen.map r)).val
    i ∉ marks seen r ∧ ∀ v < i, v ∈ marks seen r := by
  intro i
  obtain ⟨miss,before⟩ := least (r := r) room
  constructor
  · intro bad
    obtain ⟨x,h,e⟩ := List.mem_map.mp bad
    exact miss x h (Fin.ext e)
  · intro v h
    have lt : i < t+1 := (fresh (seen.map r)).isLt
    obtain ⟨x,hx,e⟩ := before ⟨v,by omega⟩ h
    exact List.mem_map.mpr ⟨x,hx,congrArg Fin.val e⟩

private theorem installed {x : Nat} {seen : List Nat} (r : Map t) (miss : x ∉ seen) :
    marks (x::seen) (install r seen x) = (fresh (seen.map r)).val :: marks seen r := by
  rw [marks,List.map_cons,marks]
  rw [List.cons.injEq]
  constructor
  · simp [install]
  · apply List.map_congr_left
    intro y hy
    simp [install,show y ≠ x from fun e => miss (e ▸ hy)]

def requests (out : List Nat) (r : Map t) : List Nat → Word
  | [] => []
  | x::xs => if x ∈ out then true::(Tape.slot (r x) ++ requests out r xs)
    else false::requests out r xs

def words (r : Map t) (j : List Nat) : Word := j.flatMap fun x => Tape.slot (r x)

private theorem untouched (out seen : List Nat) (r : Map t) {x : Nat} {xs : List Nat}
    (h : x ∉ xs) : requests out (install r seen x) xs = requests out r xs := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    obtain ⟨ne,m⟩ := not_or.mp (mt List.mem_cons.mpr h)
    rw [requests,requests,ih m,show install r seen x y = r y by simp [install,Ne.symm ne]]

private theorem keep (todo seen : List Nat) (r : Map t) (x : Nat) (h : x ∈ seen) :
    fill todo seen r x = r x := by
  induction todo generalizing seen r with
  | nil => rfl
  | cons y ys ih =>
    rw [fill]
    split
    · exact ih _ _ h
    · rename_i miss
      rw [ih _ _ (List.mem_cons_of_mem _ h)]
      simp [install,show x ≠ y from fun e => miss (e ▸ h)]

/-- The consumed prefix of the tape has no vacancy left. The
unconsumed suffix represents the updated map without a second scan. -/
private theorem scan {j out todo seen : List Nat} (r : Map t) (o : Word) (k n : Nat)
    (total : k+n = t+1) (full : ∀ v < k, v ∈ marks seen r)
    (nd : todo.Nodup) (ns : seen.Nodup) (sub : todo ⊆ j) (incl : seen ⊆ j)
    (room : j.length ≤ t+1) (same : ∀ x ∈ todo, x ∈ seen ↔ x ∈ out) :
    ∃ m, m ≤ todo.length*(3*t+4)+t+3 ∧
      Run step (.ask (requests out r todo) (bank (marks seen r) k n) o k) m
        (.done ((words (fill todo seen r) todo).reverse ++ o)) := by
  induction todo generalizing seen r o k n with
  | nil =>
    have a := clean (bank (marks seen r) k n) o k
    rw [bank_length] at a
    refine ⟨_,?_,.next rfl a⟩
    rw [List.length_nil,Nat.zero_mul]; omega
  | cons x xs ih =>
    obtain ⟨absent,nd'⟩ := List.nodup_cons.mp nd
    have tail : xs ⊆ j := fun _ h => sub (List.mem_cons_of_mem _ h)
    have a := same x List.mem_cons_self
    have b (y) (hy : y ∈ xs) := same y (List.mem_cons_of_mem _ hy)
    rw [List.length_cons,Nat.succ_mul,requests,fill,words,List.flatMap_cons,
      List.reverse_append,List.append_assoc]
    by_cases hx : x ∈ seen
    · rw [ite_eq_left (a.mp hx),ite_eq_left hx,keep xs seen r x hx]
      have c := copy (requests out r xs) (bank (marks seen r) k n) o k (r x).val
      obtain ⟨m,le,u⟩ := ih r ((Tape.slot (r x)).reverse ++ o) k n total full nd' ns
        tail incl b
      refine ⟨_,?_,.next rfl (c.append u)⟩
      have := (r x).isLt
      omega
    · rw [ite_eq_right (mt a.mpr hx),ite_eq_right hx,keep xs (x::seen) _ x List.mem_cons_self,
        show install r seen x x = fresh (seen.map r) by simp [install]]
      have ns' := List.nodup_cons.mpr ⟨hx,ns⟩
      have incl' : x::seen ⊆ j := List.cons_subset.mpr ⟨sub List.mem_cons_self,incl⟩
      have short := Nat.le_trans (ns'.length_le_of_subset incl') room
      obtain ⟨miss,before⟩ := vacancy (seen := seen) r short
      let i := (fresh (seen.map r)).val
      have lo : k ≤ i := Nat.le_of_not_gt (fun h => miss (full i h))
      have hi : i < t+1 := (fresh (seen.map r)).isLt
      let xs' := requests out r xs
      let a' := bank (marks seen r) (i+1) (k+n-(i+1))
      let o' := (Packet.unary i).reverse ++ o
      obtain ⟨l,le,s⟩ := seek xs' o miss before k n lo (by omega)
      have e := emit xs' a' o i 0
      have z := reset xs' a' o' i 0
      rw [Nat.zero_add] at e z
      have full' : ∀ v < i+1, v ∈ marks (x::seen) (install r seen x) := by
        rw [installed r hx]
        intro v hv
        by_cases eq : v = i
        · exact List.mem_cons.mpr (.inl eq)
        · exact List.mem_cons.mpr (.inr (before v (by omega)))
      obtain ⟨m,c,u⟩ := ih (install r seen x) o' (i+1) (k+n-(i+1)) (by omega)
        full' nd' ns' tail incl' (by
          intro y hy
          rw [List.mem_cons,or_iff_right (show y ≠ x from fun e => absent (e ▸ hy)),b y hy])
      rw [untouched out seen r absent,installed r hx,passed (Nat.lt_succ_self i)] at u
      refine ⟨_,?_,.next rfl (s.append (e.append (z.append u)))⟩
      omega

def start (j out : List Nat) (r : Map t) :=
  State.ask (requests out r j) (bank (marks (j.filter fun x => decide (x ∈ out)) r) 0 (t+1)) [] 0

def finish (j out : List Nat) (r : Map t) :=
  State.done (words (assign j out r) j).reverse

def time (q t : Nat) := q*(3*t+4)+t+3

theorem pass (j out : List Nat) (r : Map t) (nd : j.Nodup) (room : j.length ≤ t+1) :
    ∃ m, m ≤ time j.length t ∧ Run step (start j out r) m (finish j out r) := by
  obtain ⟨m,b,u⟩ := scan (j := j) (out := out)
    (seen := j.filter fun x => decide (x ∈ out)) r [] 0 (t+1) (by omega) (by intros; omega)
    nd (nd.filter _) (fun _ h => h) (fun _ h => (List.mem_filter.mp h).1)
    room (by intro x hx; simp [hx])
  rw [List.append_nil] at u
  exact ⟨m,b,u⟩

theorem size (j out : List Nat) (r : Map t) :
    (requests out r j).length ≤ j.length*(t+2) := by
  induction j with
  | nil => simp [requests]
  | cons x xs ih =>
    rw [requests,List.length_cons,Nat.succ_mul]
    have := (r x).isLt
    split <;> simp only [List.length_cons,List.length_append,Tape.slot,Packet.unary,
      List.length_replicate,List.length_nil] <;> omega

theorem peak {j out : List Nat} {r : Map t} (nd : j.Nodup) (room : j.length ≤ t+1)
    {i : Nat} {s : State} (u : Run step (start j out r) i s) :
    i ≤ time j.length t ∧ cells s ≤ j.length*(t+2)+t+4+time j.length t := by
  obtain ⟨m,b,q⟩ := pass j out r nd room
  have l := Nat.le_trans (q.split rfl u).1 b
  have c := u.growth cells growth
  simp only [start,cells,bank_length,List.length_nil] at c
  have := size j out r
  exact ⟨l,Nat.le_trans c (by omega)⟩

end URMBitRun.Graph.Allot

#print axioms URMBitRun.Graph.Allot.step
#print axioms URMBitRun.Graph.Allot.growth
#print axioms URMBitRun.Graph.Allot.bank_length
#print axioms URMBitRun.Graph.Allot.pass
#print axioms URMBitRun.Graph.Allot.size
#print axioms URMBitRun.Graph.Allot.peak
