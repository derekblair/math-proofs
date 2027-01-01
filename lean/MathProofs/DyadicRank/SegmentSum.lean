import MathProofs.DyadicRank.SegmentRun

/-! Run all summands without clearing either file between calls.
No multiplication per coordinate occurs inside the segment loop. -/
noncomputable section
namespace DyadicRank.Tape.Ram
open Arena Cache.Slots Formula
variable {I J : Type} [Fintype I] {b q d k : ℕ}

/-- Both instruction sources use the same order, accumulator and tests. -/
def runParts (step : J → Work I k b → Work I k b × ℕ) :
    List J → Work I k b → Work I k b × ℕ
  | [], s => (s,1)
  | j::js, s =>
    let u := step j s
    let z := runParts step js u.1
    (z.1,u.2+1+z.2)

def series (q a L : ℕ) (f : J → Formula I) : List J → Work I k b → Work I k b × ℕ :=
  runParts (fun j => one q a L (f j))

def scale (q : ℕ) (s : Work I k b) (i : I) :=
  let j : File I k := .inl i
  let y := Bits.times b q (read s.primal j) b (read s.adj j)
  (y.1,y.2)

theorem Ready.scale_eq [NeZero q] {s : Work I k b} {x v : I → ZMod q}
    (hs : Ready d x v s) (hq : q ≤ 2^b) (i : I) :
    scale q s i = ((v i).val,Bits.productCost b) := by
  obtain ⟨_,y,u,hp,rfl,ha,hv⟩ := hs
  dsimp only [scale]
  rw [hp.read_val,ha.read_val,Bits.times_spec b hq,← hv i,initial,Bits.productCost]
  rfl

theorem Ready.sizes {s : Work I k b} {x v : I → ZMod q} (hs : Ready d x v s) :
    s.primal.size = Fintype.card I + (k+1) ∧ s.adj.size = s.primal.size ∧ s.mem.size = d := by
  obtain ⟨hm,_,_,hp,_,ha,_⟩ := hs
  exact ⟨hp.1.trans (by simp only [File,Fintype.card_sum,Fintype.card_fin]),ha.1.trans hp.1.symm,hm⟩

variable [DecidableEq I]

def AddsPart (d : ℕ) (x : I → ZMod q) (f : Formula I)
    (step : Work I k b → Work I k b × ℕ) (fee : ℕ) : Prop :=
  ∀ (v : I → ZMod q) (s : Work I k b), Ready d x v s →
    Ready d x (fun i => v i + (value (jet x (mark x i)) f).snd) (step s).1 ∧
      (step s).2 ≤ fee

theorem runParts_spec (f : J → Formula I) (step : J → Work I k b → Work I k b × ℕ)
    (fee : J → ℕ) (js : List J) {x : I → ZMod q}
    (hf : ∀ j ∈ js, AddsPart d x (f j) (step j) (fee j))
    {v : I → ZMod q} {s : Work I k b} (hs : Ready d x v s) :
    let z := runParts step js s
    Ready d x (fun i => v i + (value (jet x (mark x i)) (collect f js)).snd) z.1 ∧
      z.2 ≤ (js.map fun j => fee j + 1).sum + 1 := by
  induction js generalizing v s with
  | nil =>
    simp only [runParts,collect,value,TrivSqZeroExt.snd_intCast,add_zero,List.map_nil,List.sum_nil]
    exact ⟨hs,le_rfl⟩
  | cons j js ih =>
    obtain ⟨hu,hc⟩ := hf j List.mem_cons_self v s hs
    obtain ⟨hz,hb⟩ := ih (fun i hi => hf i (List.mem_cons_of_mem _ hi)) hu
    have he (i : I) :
        v i + (value (jet x (mark x i)) (collect f (j::js))).snd =
          v i + (value (jet x (mark x i)) (f j)).snd +
            (value (jet x (mark x i)) (collect f js)).snd := by
      simp only [collect,value,Bool.false_eq_true,ite_false,TrivSqZeroExt.snd_add]
      rw [← add_assoc,add_right_comm]
    rw [runParts,funext he,List.map_cons,List.sum_cons,add_assoc _ _ 1]
    exact ⟨hz,Nat.add_le_add (Nat.succ_le_succ hc) hb⟩

theorem runParts_gather [NeZero q] (hq : q ≤ 2^b) (f : J → Formula I)
    (step : J → Work I k b → Work I k b × ℕ) (fee : J → ℕ) (s : Finset J)
    (x : I → ZMod q) (hf : ∀ j ∈ s, AddsPart d x (f j) (step j) (fee j))
    {m : Store (File I k) b} (hm : m.size = d) :
    let z := runParts step s.toList (beginRun (Words.regs x) m)
    Ready d x ((gather s f).all x).1 z.1 ∧ z.2 ≤ (∑ j ∈ s, (fee j + 1)) + 1 := by
  obtain ⟨hu,hc⟩ := runParts_spec f step fee s.toList
    (fun j hj => hf j (Finset.mem_toList.mp hj)) (beginRun_spec hq x hm)
  have hv : ((gather s f).all x).1 =
      fun i => 0 + (value (jet x (mark x i)) (collect f s.toList)).snd := by
    funext i
    rw [all_eq,zero_add,gather]
  rw [Finset.sum_map_toList] at hc
  rw [hv]
  exact ⟨hu,hc⟩

variable [Fact q.Prime]

theorem series_spec (hq : q ≤ 2^b) (a L : ℕ) (hd : d < 2^L)
    (f : J → Formula I) (js : List J)
    (hf : ∀ j ∈ js, (f j).peak ≤ k ∧ (f j).size ≤ d)
    {x v : I → ZMod q} {s : Work I k b} (hs : Ready d x v s) :
    let z := series q a L f js s
    Ready d x (fun i => v i + (value (jet x (mark x i)) (collect f js)).snd) z.1 ∧
      z.2 ≤ (js.map fun j => partFee b a L (f j).size + 1).sum + 1 := by
  exact runParts_spec f (fun j => one q a L (f j)) (fun j => partFee b a L (f j).size) js
    (fun j hj _ _ hv => one_spec hq a L hd (f j) (hf j hj).1 (hf j hj).2 hv) hs

def sumFee (b a L : ℕ) (f : J → Formula I) (s : Finset J) :=
  (∑ j ∈ s, (partFee b a L (f j).size + 1)) + 1

theorem gather_spec (hq : q ≤ 2^b) (a L : ℕ) (hd : d < 2^L) (f : J → Formula I)
    (s : Finset J) (hf : ∀ j ∈ s, (f j).peak ≤ k ∧ (f j).size ≤ d)
    (x : I → ZMod q) {m : Store (File I k) b} (hm : m.size = d) :
    let z := series q a L f s.toList (beginRun (Words.regs x) m)
    Ready d x ((gather s f).all x).1 z.1 ∧ z.2 ≤ sumFee b a L f s := by
  exact runParts_gather hq f (fun j => one q a L (f j)) (fun j => partFee b a L (f j).size)
    s x (fun j hj _ _ hv => one_spec hq a L hd (f j) (hf j hj).1 (hf j hj).2 hv) hm

end DyadicRank.Tape.Ram
