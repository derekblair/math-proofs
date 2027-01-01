import MathProofs.DyadicRank.StoredTranslateMachine

/-! A guarded frame read selects the subsequent register commands.
Failed guards do not touch memory or supply a register number. -/
noncomputable section
namespace DyadicRank.StoredTranslate.Machine
open Arena (Word narrow)
open Batch (bits lt_two_pow)
open StoredReserve (Program Files localRun)
open StoredBatch.Packed (guard_eq stride encode)
open Tape (Frame)
open Tape.Ram (Record addrBits decodeFrame)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
variable {ws : List ℕ} {m b : ℕ} {I : Type} [Fintype I] (x : Machine ws I m b)

def peek (i : Word (bits m)) : Program ws (Option (Record I b)) :=
  if h : i.val < m then
    chain (x.tape.get ⟨i.val,h⟩) fun v => .done (some (StoredBatch.Packed.decode I b v))
  else .done none

def save (i : Word (bits m)) (v : Record I b) : Program ws Unit :=
  if h : i.val < m then x.tape.put ⟨i.val,h⟩ (encode v) else .done ()

theorem peek_run (A : ℕ) (f : Files ws) (d a : Bank) (i : Word (bits m)) :
    Runs A (x.mount f d a) (x.peek i) (StoredBatch.Packed.peek I b x.G 0 m i a).1
      (x.mount f d a) (x.tape.rate A) := by
  have h : 0+m*stride b (addrBits I) < 2^x.G := x.tape.room.trans_lt (lt_two_pow _)
  by_cases hi : i.val < m
  · refine ⟨_,le_rfl,?_⟩
    simp only [peek,dite_eq_left hi,chain_run,Block.get_run,tape_at,localRun,Nat.add_zero,
      StoredBatch.Packed.peek,guard_eq,MomentLink.pointer,MomentPacked.Cursor.get_eq _ _ h]
  · simp only [peek,dite_eq_right hi,StoredBatch.Packed.peek,guard_eq,MomentLink.pointer]
    exact Runs.done _ _ _ _

theorem save_run (A : ℕ) (f : Files ws) (d a : Bank) (i : Word (bits m)) (v : Record I b) :
    Runs A (x.mount f d a) (x.save i v) ()
      (x.mount f d (StoredBatch.Packed.replace x.G 0 m i v a).1) (x.tape.rate A) := by
  have h : 0+m*stride b (addrBits I) < 2^x.G := x.tape.room.trans_lt (lt_two_pow _)
  by_cases hi : i.val < m
  · refine ⟨_,le_rfl,?_⟩
    simp only [save,dite_eq_left hi,Block.put_run,tape_at,update_tape,frame_edit h i hi]
  · simp only [save,dite_eq_right hi,StoredBatch.Packed.replace,guard_eq,MomentLink.pointer]
    exact Runs.done _ _ _ _

abbrev Result (I : Type) (b : ℕ) := Option (I × (ℕ × ℕ) × Frame I (Word b))

def issue (q : ℕ) (v : Record I b) : Program ws (Result I b) :=
  match decodeFrame v with
  | none => .done none
  | some (.clear j) => .done (some (j,(v.fst.val,0),.clear j))
  | some (.add j i l) =>
    chain (x.read i) fun u => chain (x.read l) fun w =>
      .done (some (j,Bits.plus b q u w,.add j i l))
  | some (.mul j i l _ _) =>
    chain (x.read i) fun u => chain (x.read l) fun w =>
      .done (some (j,Bits.times b q u b w,.mul j i l (narrow b u) (narrow b w)))

theorem issue_run (A q : ℕ) (f : Files ws) (d a : Bank) (v : Record I b) :
    Runs A (x.mount f d a) (x.issue q v) (StoredFile.issue x.D 0 q d v).1
      (x.mount f d a) (2*x.regs.rate A) := by
  cases he : decodeFrame v with
  | none =>
    simp only [issue,he,StoredFile.issue]
    exact Runs.done _ _ _ _
  | some fr =>
    cases fr with
    | clear j =>
      simp only [issue,he,StoredFile.issue]
      exact Runs.done _ _ _ _
    | add j i l =>
      refine ⟨_,le_rfl,?_⟩
      simp only [issue,he,StoredFile.issue,chain_run,read_run,localRun,Nat.add_zero,two_mul]
    | mul j i l u w =>
      refine ⟨_,le_rfl,?_⟩
      simp only [issue,he,StoredFile.issue,chain_run,read_run,localRun,Nat.add_zero,two_mul]

def fetch (q : ℕ) (i : Word (bits m)) : Program ws (Result I b) :=
  chain (x.peek i) fun v => match v with
    | none => .done none
    | some r => x.issue q r

theorem fetch_run (A q : ℕ) (f : Files ws) (d a : Bank) (i : Word (bits m)) :
    Runs A (x.mount f d a) (x.fetch q i) (StoredFile.fetch I x.D 0 b q x.G 0 m d a i).1
      (x.mount f d a) (x.tape.rate A+2*x.regs.rate A) := by
  unfold fetch
  refine Runs.thenDo (x.peek_run A f d a i) ?_
  cases he : (StoredBatch.Packed.peek I b x.G 0 m i a).1 with
  | none =>
    simp only [StoredFile.fetch,he]
    exact Runs.done _ _ _ _
  | some v =>
    simp only [StoredFile.fetch,he]
    exact x.issue_run A q f d a v

def frame (i : Word (bits m)) : Program ws (Option (Frame I (Word b))) :=
  chain (x.peek i) fun v => .done (v.bind decodeFrame)

theorem frame_run (A : ℕ) (f : Files ws) (d a : Bank) (i : Word (bits m)) :
    Runs A (x.mount f d a) (x.frame i) (StoredBatch.Packed.frame I b x.G 0 m a i).1
      (x.mount f d a) (x.tape.rate A) := by
  obtain ⟨u,hu,he⟩ := x.peek_run A f d a i
  refine ⟨u,hu,?_⟩
  simp only [frame,chain_run,he,localRun,Nat.add_zero,StoredBatch.Packed.frame]

end DyadicRank.StoredTranslate.Machine
