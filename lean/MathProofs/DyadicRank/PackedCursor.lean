import MathProofs.DyadicRank.PackedCode

/-! A forward scan of the header array. The running lower bound is
the end of the preceding bucket, even when a job has no image loop.
The old pair tests pay for the branch after each cursor comparison. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Packed
open Template
open Tape.Ram (Work runParts)
open Arena (Word narrow narrow_ok)
open Cache.Slots (transfer)
open Cache.Slots.Deferred (Segment segments before before_spec advance advance_spec)
variable {n p b k : ℕ}

def headRate (n : ℕ) := 2*headWidth n + transfer (headWidth n) (headBits n)

def passCost (n : ℕ) (code : List (Block p)) (e u : ℕ) :=
  headWidth n + e*headRate n + (code.length*e+slope code*u) +
    loops code*e + loops code*(u*reverseRate n (dataWidth n) + e*(dataWidth n+1))

theorem passCost_zero (n : ℕ) (code : List (Block p)) :
    passCost n code 0 0 = headWidth n := by simp [passCost]

theorem passCost_cons (n : ℕ) (code : List (Block p)) (e u d : ℕ) :
    passCost n code (e+1) (d+u) = headRate n + sourceFee n code d + passCost n code e u := by
  unfold passCost sourceFee rangeFee
  ring

theorem passCost_mono (n : ℕ) (code : List (Block p)) {e f u v : ℕ}
    (he : e ≤ f) (hu : u ≤ v) : passCost n code e u ≤ passCost n code f v := by
  unfold passCost
  gcongr

def walk (q L : ℕ) (neg : Word b) (code : List (Block p)) (a : Table n)
    (stop : Word (headWidth n)) : ℕ → Word (headWidth n) → Word (dataWidth n) →
      Work (InputId n p) k b → ℕ → Work (InputId n p) k b × ℕ
  | 0, _, _, s, c => (s,c)
  | fuel+1, i, lo, s, c =>
    let t := before i stop
    if t.1 then
      match a.headers[i.val]? with
      | none => (s,c+t.2+1)
      | some cell =>
        let h := unpackHead cell
        let r := advance (headWidth n) i.val 1
        let z := issue q L neg code a.images lo h s
        walk q L neg code a stop fuel r.1 h.2 z.1
          (c+(t.2+r.2+transfer (headWidth n) (headBits n)+1+z.2))
    else (s,c+(t.2+1))

private theorem first_header {α : Type} {H i : ℕ} {a : Array α} {x : α} {xs : List α}
    (h : Segment H a i (x::xs)) : a[i]? = some x ∧ Segment H a (i+1) xs := by
  have t : Segment H a i ([x]++xs) := h
  obtain ⟨hx,ht⟩ := segments t
  exact ⟨hx.2 0 (by simp),ht⟩

set_option maxHeartbeats 800000 in
theorem walk_spec (q L : ℕ) (neg : Word b) (code : List (Block p)) (a : Table n)
    (stop : Word (headWidth n)) (js : List (Job n)) (fuel : ℕ)
    (i : Word (headWidth n)) (lo : Word (dataWidth n)) (s : Work (InputId n p) k b) (c : ℕ)
    (hh : Segment (headWidth n) a.headers i.val (directory lo.val js))
    (hd : Segment (dataWidth n) a.images lo.val (contents js))
    (he : stop.val = i.val+js.length) (hf : js.length < fuel) :
    let u := runParts (runJob q L neg code) (js.map turn) s
    walk q L neg code a stop fuel i lo s c =
      (u.1,c+u.2+passCost n code js.length (contents js).length) := by
  induction js generalizing fuel i lo s c with
  | nil =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      simp only [List.length_nil,add_zero] at he
      simp [walk,before_spec,he,contents,runParts,passCost_zero] <;> omega
  | cons j js ih =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      rw [directory] at hh
      rw [contents] at hd
      obtain ⟨hr,hs⟩ := first_header hh
      obtain ⟨hx,hy⟩ := segments hd
      let hi := narrow (dataWidth n) (lo.val+j.2.length)
      have fetch : a.headers[i.val]? = some (packHead (n := n) (j.1,hi)) := hr
      have hv : hi.val = lo.val+j.2.length := narrow_ok _ _ hx.1
      rw [List.length_cons] at he
      have ht : i.val < stop.val := by omega
      have ha := advance_spec (L := headWidth n) (x := i.val) (y := 1)
        (by have := stop.isLt; omega)
      let v := runJob q L neg code (turn j) s
      let cost := c+(headWidth n+headWidth n+transfer (headWidth n) (headBits n)+1+
        (v.2+sourceFee n code j.2.length))
      have hn := ih fuel (advance (headWidth n) i.val 1).1 hi v.1 cost
        (by rw [ha.2,hv]; exact hs) (by rw [hv]; exact hy)
        (by rw [ha.2]; omega) (Nat.lt_of_succ_lt_succ hf)
      have hz : (advance (headWidth n) i.val 1).2 = headWidth n := congrArg Prod.snd ha.1
      simp only [walk,before_spec,decide_eq_true_eq,ite_eq_left ht,fetch,unpack_packHead,hz,
        issue_spec q L neg code (j := j) hx hv]
      refine hn.trans ?_
      simp only [List.map_cons,runParts,List.length_cons,contents,List.length_append,
        passCost_cons,cost,v,headRate]
      exact Prod.ext rfl (by omega)

end DyadicRank.Sieve.Pinned.Discovery.Packed
