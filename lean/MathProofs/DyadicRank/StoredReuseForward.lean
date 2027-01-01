import MathProofs.DyadicRank.StoredReuseRise

/-! The frame includes gaps as well as the whole unvisited suffix.
The first pointer follows the headers even when a literal is last. -/
noncomputable section
namespace DyadicRank.StoredReuse.Machine
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
open StoredBit.Stream
variable {q w r i k : ℕ} {b : Bank} {p t : Code (ZMod q)}

def Off (p : Code (ZMod q)) (i : ℕ) : Code (ZMod q) → Prop
  | [] => ∀ k ∈ live p, i ≠ k+1
  | u :: t => Off p i t ∧ i ≠ slot p t u-4 ∧ i ≠ slot p t u ∧ i ≠ slot p t u+1

theorem Off.adjoint (h : Off p i t) (hk : k ∈ live (t ++ p)) : i ≠ k+1 := by
  induction t with
  | nil => exact h k hk
  | cons u t ih =>
    rw [List.cons_append, live, Finset.mem_insert] at hk
    rcases hk with rfl | hk
    · exact h.2.2.2
    · exact ih h.1 hk

theorem above (hs : spaced p t) (hi : cursor (t ++ p) ≤ i) : Off p i t := by
  induction t with
  | nil =>
    change cursor p ≤ i at hi
    exact fun k hk => ((bounds hk).2.trans_le hi).ne'
  | cons u t ih =>
    have := hs.2
    rw [slot_end] at hi
    exact ⟨ih hs.1 (by omega), by omega, by omega, by omega⟩

theorem gates {u : Cmd (ZMod q)} :
    (records (u :: t)).length = (records t).length + binary u := by cases u <;> rfl

theorem forward_spec [NeZero q] (hq : q < 2^w) (h : legal (t ++ p))
    (hs : spaced p t) (hc : cursor (t ++ p) < 2^w) (hb : cursor (t ++ p)*w ≤ b.size)
    (hv : View w b (values p) (fun _ => 0) p) (hd : Ready w b p t r) :
    let s := forward q w t.length ⟨b,entry p t r,0,0,0⟩
    s.next = r ∧ s.prev = last p t ∧ s.reads = 4*t.length + 2*(records t).length ∧
      s.writes = 3*t.length ∧ s.bank.size = b.size ∧
      Trace w s.bank p (values (t ++ p)) (fun _ => 0) t ∧
      ∀ i, Off p i t → get w s.bank i = get w b i := by
  induction t generalizing r with
  | nil => exact ⟨rfl,rfl,rfl,rfl,rfl,hv,fun _ _ => rfl⟩
  | cons u t ih =>
    have hl := hs.2
    have hc' : cursor (t ++ p) ≤ cursor ((u :: t) ++ p) := by rw [slot_end]; omega
    let z := forward q w t.length ⟨b,entry p t (slot p t u),0,0,0⟩
    obtain ⟨hn,hp,hx,hy,ha,ht,ho⟩ := ih (legal_tail h) hs.1 (hc'.trans_lt hc)
      ((Nat.mul_le_mul_right w hc').trans hb) hd.1
    have hd' : Head w z.bank (slot p t u) r u :=
      hd.2.keep hs.min (fun j hj _ => ho j (above hs.1 (by omega)))
    have hz : z = ⟨z.bank,slot p t u,last p t,z.reads,z.writes⟩ :=
      by rw [← show z.next = _ from hn, ← show z.prev = _ from hp]
    have hz' : forward q w (u :: t).length ⟨b,entry p (u :: t) r,0,0,0⟩ =
        rise q w ⟨z.bank,slot p t u,last p t,z.reads,z.writes⟩ :=
      congrArg (rise q w) hz
    obtain ⟨hn',hp',hx',hy',ha',ht',ho'⟩ :=
      rise_spec hq h hs hc (hb.trans_eq ha.symm) ht hd' z.reads z.writes
    rw [hz']
    refine ⟨hn',hp',hx'.trans ?_,hy'.trans ?_,ha'.trans ha,ht',fun i hi =>
      (ho' i hi.2.1 hi.2.2.1 hi.2.2.2).trans (ho i hi.1)⟩
    · rw [show z.reads = _ from hx, gates, List.length_cons]; omega
    · rw [show z.writes = _ from hy, List.length_cons]; omega

end DyadicRank.StoredReuse.Machine
