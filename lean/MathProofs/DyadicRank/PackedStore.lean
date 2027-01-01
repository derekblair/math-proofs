import MathProofs.DyadicRank.PackedWriter

/-! Initialize the reusable program and frame array directly from the
peak word returned by the packer. Only the two packed arrays pass to
the reader. Neither the lists nor a sizing stream are needed again. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Packed
open Arena (narrow narrow_ok)
open Template (program slope)
open Tape.Ram (newStore newStore_spec initRate)
open Route (Input)
variable {n p : ℕ} {N : Input n} {js : List (Job n)}

def emptyBuilder (n L : ℕ) : Builder n L :=
  ⟨⟨#[],#[]⟩,narrow _ 0,narrow _ 0,narrow _ 0,0⟩

def packJobs (code : List (Template.Block p)) (js : List (Job n)) :=
  write code.length (slope code) js (emptyBuilder n (stackWidth n p))

theorem write_empty (h : Covers N p js) (fixed stride L : ℕ)
    (ht : high fixed stride js < 2^L) :
    let z := write fixed stride js (emptyBuilder n L)
    Holds z.table js ∧ z.count.val = z.table.headers.size ∧ z.used.val = z.table.images.size ∧
    z.peak.val = high fixed stride js ∧
    z.fee = packCost n L (eligible N p).card (imageCount N p) := by
  let a := emptyBuilder n L
  have hi : a.count.val = 0 := narrow_ok _ _ (by positivity)
  have hd : a.used.val = 0 := narrow_ok _ _ (by positivity)
  have hm : a.peak.val = 0 := narrow_ok _ _ (by positivity)
  obtain ⟨he,hu⟩ := lengths_fit N p
  obtain ⟨hh,hx,hr,hs,hp,hc⟩ := write_at fixed stride js a
    (by rw [hi,zero_add,h.count]; exact he) (by rw [hd,zero_add,contents_eq h]; exact hu) ht
  rw [hd] at hh
  have ha : Holds (write fixed stride js (emptyBuilder n L)).table js :=
    holds_of_lists h hh hx
  rw [hi,zero_add] at hr
  rw [hd,zero_add] at hs
  rw [hm,max_eq_right (Nat.zero_le _)] at hp
  rw [h.count,contents_eq h] at hc
  exact ⟨ha,hr.trans ha.jobs.symm,hs.trans ha.used.symm,hp,hc.trans (Nat.zero_add _)⟩

theorem packJobs_spec (h : Covers N p js) :
    let z := packJobs (program p) js
    Holds z.table js ∧ z.count.val = z.table.headers.size ∧ z.used.val = z.table.images.size ∧
    z.peak.val = programDepth N p ∧
    z.fee = packCost n (stackWidth n p) (eligible N p).card (imageCount N p) := by
  have he := (high_program p js).trans h.depth
  have ht := he.trans_lt ((programDepth_le N p).trans_lt (addresses n p).2)
  simpa only [packJobs,he] using
    write_empty h (program p).length (slope (program p)) (stackWidth n p) ht

def initialCost (n p b d : ℕ) :=
  d*initRate b (regWidth n p) (stackWidth n p) + (stackWidth n p+1)

structure Stock (n p b : ℕ) where
  table : Table n
  mem : PairStore n p b
  fee : ℕ

def provisionTable (p b : ℕ) (z : Builder n (stackWidth n p)) : Stock n p b :=
  let r := newStore (PairFile n p) b z.peak
  ⟨z.table,r.1,z.fee+r.2⟩

def stock (b : ℕ) (code : List (Template.Block p)) (js : List (Job n)) : Stock n p b :=
  provisionTable p b (packJobs code js)

def stockCost (n p b e u d : ℕ) := packCost n (stackWidth n p) e u + initialCost n p b d

theorem stock_spec (h : Covers N p js) (b : ℕ) :
    let r := stock b (program p) js
    Holds r.table js ∧ r.mem.size = programDepth N p ∧
      r.fee = stockCost n p b (eligible N p).card (imageCount N p) (programDepth N p) := by
  obtain ⟨ha,_,_,hp,hc⟩ := packJobs_spec h
  obtain ⟨hs,hr⟩ := newStore_spec (PairFile n p) b (packJobs (program p) js).peak
  rw [hp,addrBits_eq] at hr
  exact ⟨ha,hs.trans hp,congrArg₂ Nat.add hc hr⟩

theorem stock_space (h : Covers N p js) (b : ℕ) :
    let r := stock b (program p) js
    payloadBits n r.table.headers.size r.table.images.size +
      r.mem.size*Tape.Ram.frameBits b (regWidth n p) =
    payloadBits n (eligible N p).card (imageCount N p) +
      programDepth N p*Tape.Ram.frameBits b (regWidth n p) := by
  obtain ⟨ha,hs,_⟩ := stock_spec h b
  dsimp only
  rw [ha.jobs,ha.used,hs,h.count,contents_eq h]

theorem stockCost_mono (n p b : ℕ) {e f u v d t : ℕ} (he : e ≤ f) (hu : u ≤ v)
    (hd : d ≤ t) : stockCost n p b e u d ≤ stockCost n p b f v t := by
  unfold stockCost packCost initialCost
  gcongr

end DyadicRank.Sieve.Pinned.Discovery.Packed
