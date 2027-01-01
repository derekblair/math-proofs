import MathProofs.DyadicRank.ProgramReader

/-! First write the instructions and stop, then replace instructions by
frames and run the same reverse pass. The old register invariant survives
arbitrary changes of the frame store between segments. -/
noncomputable section
namespace DyadicRank.Tape.Ram
open Arena Cache.Slots Formula
variable {I : Type} [Fintype I] {b k q d : ℕ}

def deliveredRate (b a L : ℕ) := stepRate b a L + (writeRate b a L + framePort b a L)
def boundary (b a L : ℕ) := transfer a b + L + 2 + 2*framePort b a L

theorem deliveredRate_eq (b a L : ℕ) :
    deliveredRate b a L =
      3*Words.price b + 9*transfer a b + 4*framePort b a L + 3*L + 4 := by
  rw [deliveredRate,stepRate_eq,writeRate]
  omega

theorem boundary_le (b a L : ℕ) : boundary b a L + 1 ≤ deliveredRate b a L := by
  rw [boundary,deliveredRate_eq]
  omega

def playLoaded (q L : ℕ) (s : Work I k b) (u : Store (File I k) b × ℕ) : Work I k b × ℕ :=
  let a := addrBits (File I k)
  let z := play q a u.1.size s.primal u.1 (narrow L 0)
  let r := set s.adj (slot I k 0) 1
  let y := drain q a z.1.frames (u.1.size+1) z.1.pos r
  (⟨z.1.file,y.1,z.1.frames⟩,z.1.fee+y.2+transfer a b+(u.2+z.2))

def deliver (q L : ℕ) (neg : Word b) (f : Formula I) (s : Work I k b) : Work I k b × ℕ :=
  playLoaded q L s (assemble neg L k f s.mem)

theorem Ready.replace {s : Work I k b} {x v : I → ZMod q} (hs : Ready d x v s)
    (m : Store (File I k) b) (hm : m.size = d) : Ready d x v {s with mem := m} :=
  ⟨hm,hs.2⟩

private theorem delivery_sum (b a L l : ℕ) :
    partFee b a L l + (l*writeRate b a L + framePort b a L + (l+1)*framePort b a L) =
      l*deliveredRate b a L + boundary b a L := by
  unfold partFee deliveredRate boundary
  ring

variable [DecidableEq I] [Fact q.Prime]

set_option maxHeartbeats 800000 in
theorem deliver_spec (hq : q ≤ 2^b) {neg : Word b} (hn : neg.val = q-1)
    (L : ℕ) (hd : d < 2^L) (f : Formula I)
    (hf : f.peak ≤ k) (hl : f.size < d) (hp : SimpleCode (emit k f 0))
    {x v : I → ZMod q} {s : Work I k b} (hs : Ready d x v s) :
    let a := addrBits (File I k)
    let z := deliver q L neg f s
    Ready d x (fun i => v i + (value (jet x (mark x i)) f).snd) z.1 ∧
      z.2 ≤ f.size * deliveredRate b a L + boundary b a L := by
  let a := addrBits (File I k)
  let u := assemble neg L k f s.mem
  have hm := hs.1
  obtain ⟨hsize,hload,hfee⟩ := assemble_spec neg L k f s.mem (hl.trans_eq hm.symm) (hm.trans_lt hd)
  have hu : u.1.size = d := hsize.trans hm
  have hz : (narrow L 0).val = 0 := narrow_ok _ _ (by positivity)
  have he := play_spec hq hn a (emit k f 0) hp u.1.size (by rw [hu,emit_length]; exact hl)
    s.primal u.1 (narrow L 0) (by rw [hz]; exact hload)
    (by rw [hz,zero_add,emit_length]; exact hl.trans hd)
  obtain ⟨hr,hc⟩ := one_spec hq a L hd f hf hl.le (hs.replace u.1 hu)
  dsimp only [deliver,playLoaded]
  rw [he,hfee,emit_length]
  exact ⟨hr,(Nat.add_le_add_right hc _).trans_eq (delivery_sum b a L f.size)⟩

end DyadicRank.Tape.Ram
