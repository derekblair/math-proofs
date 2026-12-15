import MathProofs.PolyspacePoset.StreamScan

/-! A core frame carries the two domains and the current cursor.
Only the accepted candidate constructs the two child requests. -/
namespace PolyspacePoset.Store
open Machine Serial

variable {n a d k : ℕ} {p : Machine.Matrix n} {q o : DomainList p} {v : Bool}

def coreDepth (n k : ℕ) := k*(n+n+4)+1

def CoreReady (p : Machine.Matrix n) (k : ℕ) :=
  ∀ (v : Bool) (q o : DomainList p), q.length ≤ n → o.length ≤ n →
    Matches expand (coreDepth n k) (fun a => .ask (.core v k q o a)) (descendCode v p k q o)

theorem minus_size (q r : DomainList p) (s : q.length ≤ n) :
    (minus (labels p) q r).length ≤ n := (List.length_filter_le ..).trans s

theorem board_pos (n : ℕ) : 0 < boardBits n := by unfold boardBits recordBits; positivity

def fullFork (v : Bool) (k : ℕ) (q o l e : DomainList p) (a : ℕ) :=
  let r := minus (labels p) q l
  forkCode v q o l e (descendCode v p k l e) (descendCode v p k r (minus (labels p) o e)) a

theorem fork_stream (ih : CoreReady p k) (hq : q.length ≤ n) (ho : o.length ≤ n)
    (l e : DomainList p) (hl : l.length ≤ n) (he : e.length ≤ n) :
    Simulates expand (coreDepth n k) (forkPacket v k q o l e a) (fullFork v k q o l e a) ∧
      Productive (fullFork v k q o l e a) := by
  have x := ih v l e hl he
  have y := ih v _ _ (minus_size q l hq) (minus_size o e ho)
  exact ⟨(((x _).returning _ _ _).seq ((y _).returning _ _ _)).seq (block_ok _),
    productive_right _ (productive_right _ (productive_copy _ _ (board_pos n)))⟩

theorem inner_probe (ih : CoreReady p k) (hq : q.length ≤ n) (ho : o.length ≤ n)
    (l : DomainList p) (hl : l.length ≤ n) :
    let c := ScanKind.inner v k q o
    let z := tryCode v q o l (q.length/2) (descendCode v p k) a
    Simulates expand (coreDepth n k+o.length+1) (c.probe l a) z ∧ Productive z := by
  have h := choices_stream (a := a) (.fork v k q o l) (fun e => fullFork v k q o l e a)
    (fun e he => fork_stream ih hq ho l e hl he) o [] (by simpa using ho)
  exact ⟨h.switched _ _ (block_ok _),productive_switch _ _ _ _⟩

theorem core_stream (p : Machine.Matrix n) (k : ℕ) : CoreReady p k := by
  induction k with
  | zero =>
    intro v q o _ _ a
    rw [coreDepth,zero_mul,descendCode]
    apply charge
    · rw [expand]; exact block_ok _
    · exact productive_file _ _ _ _
  | succ k ih =>
    intro v q o hq ho a
    rw [coreDepth,Nat.succ_mul k,descendCode]
    apply charge
    · rw [expand]
      split
      · exact block_ok _
      split
      · have u := choices_stream (d := 0) (a := a) (.single v q o)
          (fun e => singletonCode v q o e a)
          (fun _ _ => ⟨block_ok _,productive_file _ _ _ _⟩) o [] (by simpa using ho)
        exact u.more (by omega)
      · have u := open_stream (a := a) (.inner v k q o)
          (fun l => tryCode v q o l (q.length/2) (descendCode v p k) a)
          (inner_probe ih hq ho) q (boardWrite q o (fun _ => constant n 0) a)
        exact u.1.more (by unfold coreDepth; omega)
    · split
      · exact productive_file _ _ _ _
      split
      · cases o with
        | nil => exact productive_file _ _ _ _
        | cons => exact productive_switch _ _ _ _
      · exact (open_stream (a := a) (.inner v k q o)
          (fun l => tryCode v q o l (q.length/2) (descendCode v p k) a)
          (inner_probe ih hq ho) q (boardWrite q o (fun _ => constant n 0) a)).2

end PolyspacePoset.Store
