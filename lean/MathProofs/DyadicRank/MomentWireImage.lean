import MathProofs.DyadicRank.MomentWireFrame

/-! The stack comes first for the next opening. Store its count
in the cursor field after the two files. -/
noncomputable section
namespace DyadicRank.MomentWire
open Tape.Ram (Work Ready)
open Sieve.Pinned (Role)
open MomentSingle (Registers slots)
open Batch (bits)
variable {n p K L b q : ℕ}

abbrev State (n K p b : ℕ) := Work (Role p × Fin n) K b

def count (L : ℕ) : Arena.Word (bits (L+1)) :=
  ⟨L+1,Batch.lt_two_pow (L+1)⟩

def image (L : ℕ) (u : State n K p b) : Cells :=
  dump (frame (Registers n K p) b) u.mem ++
    (dump (word b) u.primal ++ (dump (word b) u.adj ++ digits _ (count L)))

def reload (n K L p b : ℕ) (s : Cells) : State n K p b × Arena.Word (bits (L+1)) :=
  let m := readBank n K L p b s
  let x := load (word b) (slots n K p) m.2
  let y := load (word b) (slots n K p) x.2
  (⟨x.1,y.1,m.1⟩,(fetch (bits (L+1)) y.2).1)

variable {x v : Role p × Fin n → ZMod q} {u : State n K p b}

theorem dimensions (h : Ready (L+1) x v u) :
    u.primal.size = slots n K p ∧ u.adj.size = slots n K p ∧ u.mem.size = L+1 := by
  obtain ⟨hx,hy,hm⟩ := h.sizes
  have hp : u.primal.size = slots n K p := hx.trans (by
    simp only [slots,Role,Fintype.card_prod,Fintype.card_sum,Fintype.card_bool,Fintype.card_fin])
  exact ⟨hp,hy.trans hp,hm⟩

theorem image_size (h : Ready (L+1) x v u) :
    (image L u).length = MomentEmit.footprint n K L p b := by
  simp only [image,List.length_append,dump_size,digits_size,frame_width]
  change u.mem.size*Tape.Ram.frameBits b (MomentSingle.width n K p) +
    (u.primal.size*b+(u.adj.size*b+bits (L+1))) = _
  rw [← MomentEmit.footprint_eq h]
  ring

theorem reload_image (h : Ready (L+1) x v u) :
    reload n K L p b (image L u) = (u,count L) := by
  obtain ⟨hp,ha,hm⟩ := dimensions h
  have ht := fetch_digits _ (count L) []
  rw [List.append_nil] at ht
  have bank (s : Cells) : readBank n K L p b
      (dump (frame (Registers n K p) b) u.mem ++ s) = (u.mem,s) := by
    rw [readBank,← hm,load_dump]
  have first (s : Cells) : load (word b) (slots n K p)
      (dump (word b) u.primal ++ s) = (u.primal,s) := by rw [← hp,load_dump]
  have second (s : Cells) : load (word b) (slots n K p)
      (dump (word b) u.adj ++ s) = (u.adj,s) := by rw [← ha,load_dump]
  simp only [reload,image,bank,first,second,ht]

end DyadicRank.MomentWire
