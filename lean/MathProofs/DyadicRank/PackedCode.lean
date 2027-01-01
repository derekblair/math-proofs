import MathProofs.DyadicRank.PackedRange
import MathProofs.DyadicRank.TemplateWriter

/-! The instruction consumer sees the same sequence as with a private
reversed array. Charge reads of the fixed template at the point of use.
The source and the writer each keep their own counter. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Packed
open Template
open Tape.Formula (File)
open Tape.Ram (Writer Work playLoaded sealProgram)
open Arena (Word narrow)
open Cache.Slots.Deferred (Segment)
variable {n p b k : ℕ} {S : Type}

def counted {I : Type} (step : S → Op I → S) (v : S × ℕ) (op : Op I) :=
  (step v.1 op,v.2+1)

theorem iteration_counted (step : S → Op (InputId n p) → S) (s : ℕ)
    (body : List (Op (Fin p))) (x : Fin n) (w : S) (c : ℕ) :
    iteration (counted step) s body (w,c) x =
      (iteration step s body w x,c+(body.length+1)) := by
  have h (ops : List (Op (Fin p))) (a : S) (i : ℕ) :
      ops.foldl (fun v op => counted step v (resolve (Template.middle x) op)) (a,i) =
        (ops.foldl (fun z op => step z (resolve (Template.middle x) op)) a,i+ops.length) := by
    induction ops generalizing a i with
    | nil => rfl
    | cons op ops ih =>
      rw [List.foldl_cons,counted,ih,List.foldl_cons,List.length_cons]
      exact Prod.ext rfl (by omega)
  exact (congrArg (fun v => counted step v (.join s false)) (h body w c)).trans
    (Prod.ext rfl (Nat.add_assoc c body.length 1))

def runBlock (step : S → Op (InputId n p) → S) (src : Array (Fin n)) (key : Key n)
    (lo hi : Word (dataWidth n)) (w : S) : Block p → S × ℕ
  | .fixed op => (step w (resolve (endpoint key) op),1)
  | .loop s body =>
    let z := readBack (iteration (counted step) s body) src lo hi (step w (.lit s 0),2)
    (z.1.1,z.1.2+z.2)

private theorem repeat_cost (step : S → Op (InputId n p) → S)
    (s : ℕ) (body : List (Op (Fin p))) (xs : List (Fin n)) (w : S) (c : ℕ) :
    xs.foldl (iteration (counted step) s body) (w,c) =
      (xs.foldl (iteration step s body) w,c+(body.length+1)*xs.length) := by
  induction xs generalizing w c with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons,iteration_counted,List.foldl_cons,ih,List.length_cons,Nat.mul_succ]
    exact Prod.ext rfl (Nat.add_right_comm _ _ _ |>.trans (Nat.add_assoc _ _ _))

theorem runBlock_spec (step : S → Op (InputId n p) → S) {src : Array (Fin n)}
    {lo hi : Word (dataWidth n)} {j : Job n} (hs : Segment (dataWidth n) src lo.val j.2)
    (he : hi.val = lo.val+j.2.length) (w : S) (op : Block p) :
    runBlock step src j.1 lo hi w op =
      (execute step (turn j) w op,
        1+weight op*j.2.length+header op*(1+rangeFee n (dataWidth n) j.2.length)) := by
  cases op with
  | fixed op => simp only [runBlock,execute,turn,weight,header,zero_mul,add_zero]
  | loop s body =>
    simp only [runBlock,readBack_spec _ hs he,repeat_cost,List.length_reverse,execute,
      turn,readImages_spec,reversePush_list,weight,header,one_mul]
    exact Prod.ext rfl (by omega)

def interpret (step : S → Op (InputId n p) → S) (src : Array (Fin n)) (key : Key n)
    (lo hi : Word (dataWidth n)) : List (Block p) → S → ℕ → S × ℕ
  | [], w, c => (w,c)
  | op::ops, w, c =>
    let z := runBlock step src key lo hi w op
    interpret step src key lo hi ops z.1 (c+z.2)

def sourceFee (n : ℕ) (code : List (Block p)) (d : ℕ) :=
  code.length+slope code*d+loops code*(1+rangeFee n (dataWidth n) d)

theorem interpret_spec (step : S → Op (InputId n p) → S) {src : Array (Fin n)}
    {lo hi : Word (dataWidth n)} {j : Job n} (hs : Segment (dataWidth n) src lo.val j.2)
    (he : hi.val = lo.val+j.2.length) (code : List (Block p)) (w : S) (c : ℕ) :
    interpret step src j.1 lo hi code w c =
      (stream step code (turn j) w,c+sourceFee n code j.2.length) := by
  unfold stream sourceFee Template.slope loops
  induction code generalizing w c with
  | nil => simp [interpret]
  | cons op ops ih =>
    rw [interpret,runBlock_spec step (j := j) hs he,ih,List.foldl_cons,List.length_cons]
    simp only [List.map_cons,List.sum_cons,Nat.add_mul]
    exact Prod.ext rfl (by omega)

def issue (q L : ℕ) (neg : Word b) (code : List (Block p)) (src : Array (Fin n))
    (lo : Word (dataWidth n)) (h : Header n) (s : Work (InputId n p) k b) :=
  let w : Writer (File (InputId n p) k) b L := ⟨s.mem,narrow L 0,0⟩
  let z := interpret (send neg) src h.1 lo h.2 code w 0
  let y := playLoaded q L s (sealProgram z.1)
  (y.1,y.2+z.2)

theorem issue_spec (q L : ℕ) (neg : Word b) (code : List (Block p))
    {src : Array (Fin n)} {lo hi : Word (dataWidth n)} {j : Job n}
    (hs : Segment (dataWidth n) src lo.val j.2) (he : hi.val = lo.val+j.2.length)
    (s : Work (InputId n p) k b) :
    let u := runJob q L neg code (turn j) s
    issue q L neg code src lo (j.1,hi) s = (u.1,u.2+sourceFee n code j.2.length) := by
  simp only [issue,interpret_spec _ (j := j) hs he,zero_add,runJob,writeJob]

end DyadicRank.Sieve.Pinned.Discovery.Packed
