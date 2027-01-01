import MathProofs.DyadicRank.StoredPassStart
import MathProofs.DyadicRank.StoredFastLoopFactor

/-! From two input arrays to a stored basis and transcript. No
square, sample, pivot, grouping or clean-bank premise is needed. -/
noncomputable section
namespace DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank Window)

def layout (N : Rows) (t : Shore) (xs : List ℕ) (base w : ℕ) : Frame :=
  ⟨xs.length,(keys N t xs).length,base,w⟩

def run (q : ℕ) (l : Frame) (b : Bank) :=
  execute l (launch q l.a l.m) b

structure Input (N : Rows) (t : Shore) (xs : List ℕ) (base w : ℕ) (b : Bank) : Prop where
  room : limit (layout N t xs base w) ≤ b.size
  sorted : File (peek (layout N t xs base w) b) 0 (orderedKeys (keys N t xs))
  pool : ∀ i < xs.length, peek (layout N t xs base w) b (.pool i) = xs[i]?.getD 0

variable {q w n base : ℕ} [hq : Fact q.Prime] {xs : List ℕ} {N : Rows} {t : Shore} {b : Bank}

theorem price (hd : xs.Nodup) (hn : simple N xs) (t : Shore) (q : ℕ) [Fact q.Prime] :
    (startup xs.length ++ traffic q N t xs).length ≤ meter xs.length (keys N t xs).length := by
  obtain ⟨he,hb⟩ := transfers (q := q) t hd hn
  rw [← he] at hb
  rw [List.length_append,startup,List.length_map,List.length_range]
  omega

set_option maxHeartbeats 900000 in
theorem run_spec (hd : xs.Nodup) (hn : simple N xs) (hw : q ≤ 2^w)
    (hb : Input N t xs base w b) :
    let l := layout N t xs base w
    let z := batch q N t xs
    let r := run q l b
    r.val = z.result.kept.length ∧
      Output xs.length (peek l r.bank) 0 z.result.kept z.tape ∧
      r.log = startup xs.length ++ traffic q N t xs ∧
      r.probes = w*r.log.length ∧ r.probes ≤ w*meter l.a l.m ∧
      Window base (limit l) b r.bank := by
  let l := layout N t xs base w
  let a := xs.length
  let ks := keys N t xs
  let cs := columns a ks
  have hf : cs.flatten = orderedKeys ks := (runs_spec ..).1
  have hl : cs.flatten.length = ks.length := by rw [hf,orderedKeys,List.length_mergeSort]
  have he : File (peek l b) 0 cs.flatten := hf.symm ▸ hb.sorted
  have hs : Blocks a cs := blocks (List.pairwise_mergeSort' (r := (· ≤ ·)) ks)
  have hk : ∀ k ∈ cs.flatten, k < 2^w := he.fits
  obtain ⟨u,hu,hm,hp⟩ := initialize_spec (lt_of_lt_of_le hq.out.one_lt hw) a (peek l b)
  have hx : Names xs u w := by
    intro i hi
    rw [hp _ (by simp)]
    exact ⟨hb.pool i hi,(Sieve.Pinned.Discovery.Bitmap.Slab.fetch w
      (start l (.pool i)) b).1.isLt⟩
  have hu' := he.copy (g := u) (fun k => hp _ (by simp))
  obtain ⟨g,hg,_,ho⟩ := program_spec hq.out.pos hw hx hs hu' hk hm (columns_le ..) 0
  rw [Nat.zero_add,hl,Nat.zero_add] at hg
  have hi : Image l (peek l b) b := ⟨hb.room,fun _ _ => rfl⟩
  have hrun := hu.thenDo (f := fun _ => program q a ks.length ks.length 0 0) hg
  obtain ⟨hv,ht,hc,hw',hi'⟩ := simulate hrun hi
    (together (startup_safe l.a l.m) (traffic_safe (q := q) t hd hn))
  have hr : 0 + (batch q N t xs).result.kept.length ≤ l.a := by
    rw [Nat.zero_add,batch_eq hd hn]
    exact ((pick_selects q).smaller_pool N t xs ks).1
  exact ⟨hv,ho.readback hi' hr,ht,hc.trans (congrArg (fun t : List Action => w*t.length) ht.symm),
    hc.trans_le (Nat.mul_le_mul_left w (price hd hn t q)),hw'⟩

theorem basis (hd : xs.Nodup) (hn : simple N xs) (ht : t.2 ≤ n) (hw : q ≤ 2^w)
    (hb : Input N t xs base w b) :
    let l := layout N t xs base w
    let r := run q l b
    ∃ ys, Basis (ZMod q) n N t xs ys ∧ r.val = ys.length ∧
      Output xs.length (peek l r.bank) 0 ys (batch q N t xs).tape := by
  obtain ⟨hv,ho,_⟩ := run_spec hd hn hw hb
  refine ⟨(batch q N t xs).result.kept,?_,hv,ho⟩
  rw [batch_eq hd hn]
  exact picked hd hn ht

end DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine
