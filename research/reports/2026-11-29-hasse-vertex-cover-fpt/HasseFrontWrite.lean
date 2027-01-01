import HasseAffineProgress

/-! Install the output of a compiled single step into the live file.
The path finder supplies only the addressed digits. Neither its exit
label nor any of its predicted stack writes is used for resumption. -/
namespace HasseCounting.Stack.Replay.Batch

private def discardBits : ℕ → Tape → Tape
  | 0, t => t
  | n+1, t => discardBits n (popOne t).2

private theorem discard_bits (n : ℕ) (t : Tape) :
    bitsAt 0 (discardBits n t) = (bitsAt 0 t).drop n := by
  induction n generalizing t with
  | zero => rw [discardBits,List.drop_zero]
  | succ n ih =>
    rw [discardBits,ih,(pop_one t).2]
    have one (xs : List Bool) : xs.tail = xs.drop 1 := by cases xs <;> rfl
    rw [one,List.drop_drop,Nat.add_comm 1]

private def putBits : List Bool → Tape → Tape
  | [], t => t
  | b :: bs, t => push 0 Span.one b (putBits bs t)

private theorem put_bits (bs : List Bool) (t : Tape) :
    bitsAt 0 (putBits bs t) = bs ++ bitsAt 0 t := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    rw [putBits,push_bits le_rfl (by decide : 0 < Span.one.val 0),ih]
    rfl

variable {K L : Type} [DecidableEq K]

private def install (f : K → Tape) : List K → File K → File K
  | [], v => v
  | k :: ks, v => install f ks (writeTape k (f k) v)

private theorem install_eq (f : K → Tape) (ks : List K) (v : File K) (j : K) :
    memory (install f ks v) 0 j = if j ∈ ks then bitsAt 0 (f j) else memory v 0 j := by
  induction ks generalizing v with
  | nil => simp [install]
  | cons k ks ih =>
    rw [install,ih,memory_write]
    by_cases eq : j = k
    · subst j
      simp
    · simp [eq]

/-- The caller supplies a path, either discovered on the live file or
decoded from a claimed word. Its validity is checked separately. -/
def writePath (P : Program K L) (l : L) (v : File K) (ds : Path K) : Exit K L :=
  let r := frontStep P l ds
  let patch := fun k => putBits (r.stk k) (discardBits (front ds k).length (read k v))
  (r.l,install patch (ds.map Prod.fst) v,ds)

def compiledWrite (P : Program K L) (l : L) (v : File K) : Exit K L :=
  writePath P l v (literal (P l) v).2.2

theorem compiledWrite_effect (P : Program K L) (l : L) (v : File K) :
    let r := compiledWrite P l v
    Effect (P l) (memory v 0) (memory r.2.1 0) r.1 r.2.2 := by
  let x := literal (P l) v
  let ds := x.2.2
  let r := frontStep P l ds
  let patch := fun k => putBits (r.stk k) (discardBits (front ds k).length (read k v))
  have h : Effect (P l) (memory v 0) (memory x.2.1 0) x.1 ds := literal_effect _ _
  have step := h.compiled (P := P) (l := l)
  have file : memory (install patch (ds.map Prod.fst) v) 0 = memory x.2.1 0 := by
    funext k
    rw [install_eq]
    split
    · unfold patch
      rw [put_bits,discard_bits]
      exact (step.2.2.2 k).symm
    · rename_i fresh
      exact (h.untouched fresh).symm
  change Effect (P l) (memory v 0) (memory (install patch (ds.map Prod.fst) v) 0) r.l ds
  have label : r.l = x.1 := step.1
  rw [file,label]
  exact h

end HasseCounting.Stack.Replay.Batch
