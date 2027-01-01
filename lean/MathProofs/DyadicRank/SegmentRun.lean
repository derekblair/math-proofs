import MathProofs.DyadicRank.SegmentAdjoints
import MathProofs.DyadicRank.TapeLoops

/-! A segment leaves its scratch values in the primal file. The input
adjoints accumulate in place. A single seed write starts each reverse
pass, and all frame cells can be reused at the next segment. -/
noncomputable section
namespace DyadicRank.Tape.Ram
open Arena Cache.Slots Cache.Slots.Deferred Formula
variable {I : Type} {b q k d : ℕ}

structure Work (I : Type) [Fintype I] (k b : ℕ) where
  primal : Array (Word b)
  adj : Array (Word b)
  mem : Store (File I k) b

def stepRate (b a L : ℕ) := upRate b a L + downRate b a L

theorem stepRate_eq (b a L : ℕ) :
    stepRate b a L = 3*Words.price b + 9*transfer a b + 2*framePort b a L + 2*(L+1) := by
  unfold stepRate upRate downRate
  omega

def partFee (b a L l : ℕ) := l*stepRate b a L + (transfer a b+L+2)

variable [Fintype I]

/-- The invariant records the scaled answer without actually multiplying
the adjoints until the last segment has been consumed. -/
def Ready (d : ℕ) (x v : I → ZMod q) (s : Work I k b) : Prop :=
  s.mem.size = d ∧ ∃ (y : File I k → ZMod q) (u : I → ZMod q),
    Matches s.primal y ∧ (fun i => y (.inl i)) = x ∧
    Matches s.adj (initial k u) ∧ ∀ i, x i * u i = v i

def beginRun (x : I → ℕ) (m : Store (File I k) b) : Work I k b :=
  ⟨pack b (Sum.elim x (fun _ : Fin (k+1) => 0)),
   pack b (fun _ : File I k => 0),m⟩

theorem beginRun_spec [NeZero q] (hq : q ≤ 2^b) (x : I → ZMod q)
    {m : Store (File I k) b} (hm : m.size = d) :
    Ready d x (fun _ => 0) (beginRun (Words.regs x) m) := by
  refine ⟨hm,initial k x,(fun _ => 0),?_,rfl,?_,fun i => mul_zero (x i)⟩
  · have h : Sum.elim (Words.regs x) (fun _ : Fin (k+1) => 0) = Words.regs (initial k x) := by
      funext j
      cases j <;> simp [Words.regs,initial]
    change Matches (pack b (Sum.elim (Words.regs x) (fun _ : Fin (k+1) => 0))) _
    rw [h]
    exact pack_spec hq _
  · have h : (fun _ : File I k => 0) = Words.regs (initial k (fun _ : I => (0 : ZMod q))) := by
      funext j
      cases j <;> simp [Words.regs,initial]
    change Matches (pack b (fun _ : File I k => 0)) _
    rw [h]
    exact pack_spec hq _

def one (q a L : ℕ) (f : Formula I) (s : Work I k b) : Work I k b × ℕ :=
  let z := fill q a (emit k f 0) s.primal s.mem (narrow L 0)
  let r := set s.adj (slot I k 0) 1
  let y := drain q a z.frames (s.mem.size+1) z.pos r
  (⟨z.file,y.1,z.frames⟩,z.fee+y.2+transfer a b)

variable [DecidableEq I] [Fact q.Prime]

set_option maxHeartbeats 800000 in
theorem one_spec (hq : q ≤ 2^b) (a L : ℕ) (hd : d < 2^L)
    (f : Formula I) (hf : f.peak ≤ k) (hl : f.size ≤ d)
    {x v : I → ZMod q} {s : Work I k b} (hs : Ready d x v s) :
    let z := one q a L f s
    Ready d x (fun i => v i + (value (jet x (mark x i)) f).snd) z.1 ∧
      z.2 ≤ partFee b a L f.size := by
  obtain ⟨hm,y,u,hy,rfl,hu,hv⟩ := hs
  let ps := emit k f 0
  have he : ps.length = f.size := emit_length _ _ _
  have hz := narrow_ok L 0 (by positivity)
  obtain ⟨hp,ht,hsize,hpos,hup⟩ := fill_spec hq a ps hy
    (m := s.mem) (t := []) trivial (narrow L 0) hz
    (by rw [hz,zero_add,he,hm]; exact hl) (hm.trans_lt hd)
  have hs' : Matches (set s.adj (slot I k 0) 1) (seeded k u) := by
    simpa only [seeded,ZMod.val_one'' (Fact.out : q.Prime).ne_one] using
      hu.set hq (slot I k 0) 1
  have len : (forward ps y []).2.length = ps.length := (storage ps y []).2.1
  obtain ⟨hr,hdown⟩ := drain_spec hq a _ ht (s.mem.size+1)
    (by rw [len,he,hm]; exact Nat.lt_succ_of_le hl) _ hpos hs' 0
  have hin : (fun i => (forward ps y []).1 (.inl i)) = (fun i => y (.inl i)) := by
    rw [(storage ps y []).1]
    exact funext (emit_spec k f 0 y ((Nat.zero_add _).trans_le hf)).2.1
  let g := fun i => reversePart f y u (.inl i)
  have hg : reversePart f y u = initial k g := by
    funext j
    cases j with
    | inl i => rfl
    | inr j => exact part_clear f hf y u j
  refine ⟨⟨hsize.trans hm,_,g,hp,hin,?_,?_⟩,?_⟩
  · rw [← hg]
    exact hr
  · intro i
    exact (part_entry f hf y u i).trans (congrArg₂ (· + ·) (hv i) rfl)
  · rw [len,he] at hdown
    rw [he] at hup
    unfold partFee stepRate
    rw [Nat.mul_add]
    exact (Nat.add_le_add_right (Nat.add_le_add hup hdown) (transfer a b)).trans_eq (by omega)

end DyadicRank.Tape.Ram
