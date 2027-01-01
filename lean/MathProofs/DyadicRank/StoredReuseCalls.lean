import MathProofs.DyadicRank.StoredReuseReload
import MathProofs.DyadicRank.StoredReuseCost

/-! Reload an arbitrary sequence of port assignments at one modulus.
The loop takes the count and the entry address. The descriptors
themselves are never supplied to the loop. -/
noncomputable section
namespace DyadicRank.StoredReuse.Machine
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
open StoredBit.Stream
open StoredUniform
variable {q w k : ℕ} {b : Bank} {p t : Code (ZMod q)} {sites : List ℕ}

abbrev Reply (q : ℕ) := ZMod q × List (ZMod q)

structure BatchRun (q : ℕ) where
  bank : Bank
  answers : List (Reply q)
  moves : ℕ

def calls (q w count first k : ℕ) (sites : List ℕ) :
    List (Code (ZMod q)) → Bank → BatchRun q
  | [], b => ⟨b,[],0⟩
  | a :: as, b =>
    let z := play q w count first k (fill w b a).bank
    let gs := sites.map fun i => field q w z.2.bank (i+1)
    let tail := calls q w count first k sites as z.2.bank
    ⟨tail.bank,(z.1,gs) :: tail.answers,
      z.2.reads + z.2.writes + 2*a.length + sites.length + tail.moves⟩

def reply (t : Code (ZMod q)) (k : ℕ) (sites : List ℕ) (a : Code (ZMod q)) : Reply q :=
  let v := values (t ++ a)
  (v k,sites.map (sweep v (records (t ++ a)) (seed k (ZMod q))))

def Input (t p : Code (ZMod q)) (k : ℕ) (sites : List ℕ) (a : Code (ZMod q)) :=
  cursor a = cursor p ∧ records a = [] ∧ legal (t ++ a) ∧
    k ∈ live (t ++ a) ∧ ∀ i ∈ sites, i ∈ live a

theorem port_legal (h : legal (t ++ p)) : legal p := by
  induction t with
  | nil => exact h
  | cons u t ih => exact ih (legal_tail h)

theorem calls_spec [NeZero q] (hq : q < 2^w) (hs : spaced p t)
    (hc : cursor (t ++ p) < 2^w) (hb : cursor (t ++ p)*w ≤ b.size)
    (hd : Ready w b p t 0) (as : List (Code (ZMod q)))
    (hi : ∀ a ∈ as, Input t p k sites a) :
    let z := calls q w t.length (entry p t 0) k sites as b
    z.bank.size = b.size ∧ Ready w z.bank p t 0 ∧
      z.answers = as.map (reply t k sites) ∧
      z.moves + as.length * (6*(records t).length) ≤
        as.length * (5*cursor (t ++ p) + sites.length) := by
  induction as generalizing b with
  | nil => exact ⟨rfl,hd,rfl,by simp [calls]⟩
  | cons a as ih =>
    obtain ⟨he,hp,h,hk,hm⟩ := hi a List.mem_cons_self
    have hj := same_cursor he t
    have hl := (cursor_le a t).trans_eq hj
    obtain ⟨ha,hf,hs',hv,hd'⟩ := reload hq hp (port_legal h)
      (hl.trans_lt hc) ((Nat.mul_le_mul_right w hl).trans hb) he hs hd
    have hz := play_spec hq h hs' (hj.trans_lt hc)
      ((Nat.mul_le_mul_right w hj.le).trans (hb.trans_eq ha.symm)) hp hv hd' hk
    rw [hf] at hz
    obtain ⟨hx,_,_,hr,hw,hb',ht,hd'',_⟩ := hz
    have hback := (same_layout he.symm hs' hd'').2.2
    obtain ⟨hsize,hready,hans,hprice⟩ := ih
      (hb.trans_eq (hb'.trans ha).symm) hback (fun x h' => hi x (List.mem_cons_of_mem _ h'))
    rw [calls]
    refine ⟨hsize.trans (hb'.trans ha),hready,?_,?_⟩
    · simp only [List.map_cons, hx, hans, reply]
      congr 2
      apply List.map_congr_left
      intro i hi'
      rw [field,(ht.read (hm i hi')).2,ZMod.natCast_zmod_val]
    · have bound := fee_le hs' sites.length
      rw [hj] at bound
      unfold fee transfers at bound
      dsimp only
      rw [List.length_cons, Nat.succ_mul as.length, Nat.succ_mul as.length, hr, hw]
      omega

end DyadicRank.StoredReuse.Machine
