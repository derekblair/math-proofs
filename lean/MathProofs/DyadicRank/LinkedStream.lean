import MathProofs.DyadicRank.LinkedRates
import MathProofs.DyadicRank.PackedStore

/-! Thread the head array, writer and charge through the source loop.
The arity-zero path never indexes the host or allocates a head table. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Linked
open Packed
open Route (Input Panel height)
open Template (Block slope)
variable {n p L : ℕ}

def emptyPair (fixed stride : ℕ) (x : Fin n) (w : Builder n L) (y : Fin n) :=
  if x ≠ y then appendJob fixed stride w ((x,y),[]) else w

theorem empty_fold (fixed stride : ℕ) (x : Fin n) (ys : List (Fin n)) (w : Builder n L) :
    ys.foldl (emptyPair fixed stride x) w =
      (offer 0 x (fun _ => []) ys).foldl (appendJob fixed stride) w := by
  induction ys generalizing w with
  | nil => rfl
  | cons y ys ih =>
    rw [List.foldl_cons,ih,offer]
    by_cases h : x ≠ y
    · simp only [emptyPair,enough,eq_self,and_true,ite_eq_left h,List.foldl_cons]
    · simp only [emptyPair,enough,eq_self,and_true,ite_eq_right h]

def process (b : Panel n) (p fixed stride : ℕ) (x : Fin n) (s : Sink n L) :
    Sink n L × ℕ :=
  if p = 0 then
    (⟨s.heads,(List.finRange n).foldl (emptyPair fixed stride x) s.out⟩,2+n*(height n+5))
  else
    let xs := keys b x
    let r := gatherKeys b x xs s.heads
    let z := drain p fixed stride x r s.out
    (z.1,rowCost n p xs.length r.visits r.nodes.size r.live.size z.2)

def batch (b : Panel n) (p : ℕ) (x : Fin n) :=
  let u := (stage b p x).1
  offer p x (payload p u) u.touched

theorem process_spec (b : Panel n) (p fixed stride : ℕ) (x : Fin n) (s : Sink n L)
    (hd : p ≠ 0 → ∀ x, (events b x).Nodup) (hs : p ≠ 0 → Blank n s.heads) :
    let z := process b p fixed stride x s
    (p ≠ 0 → Blank n z.1.heads) ∧
      z.1.out = (batch b p x).foldl (appendJob fixed stride) s.out ∧ z.2 = rowFee b p x := by
  by_cases hp : p = 0
  · subst p
    exact ⟨hs,empty_fold fixed stride x (List.finRange n) s.out,rfl⟩
  obtain ⟨hr,hv,hm⟩ := gather_spec b x (hd hp x) (hs hp)
  obtain ⟨hc,ho,hf⟩ := drain_spec p fixed stride x hr (group_indexed x _).1 s.out
  simp only [process,batch,stage_eq,candidates,rowFee,ite_eq_right hp]
  have he : payload p (group x (events b x)) = images (group x (events b x)) := by
    funext y; simp [payload,hp]
  rw [he]
  refine ⟨fun _ => hc,ho,?_⟩
  change rowCost n p (keys b x).length (gather b x s.heads).visits (gather b x s.heads).nodes.size
    (gather b x s.heads).live.size (drain p fixed stride x (gather b x s.heads) s.out).2 = _
  rw [hv,hm,hr.live_size,hf]

theorem write_append (fixed stride : ℕ) (us vs : List (Job n)) (w : Builder n L) :
    write fixed stride (us ++ vs) w =
      write fixed stride vs (us.foldl (appendJob fixed stride) w) := by
  induction us generalizing w with
  | nil => rfl
  | cons j us ih => rw [List.cons_append,write,List.foldl_cons,ih]

def stream (b : Panel n) (p fixed stride : ℕ) :
    List (Fin n) → Sink n L → ℕ → Builder n L × ℕ
  | [], s, c => ({s.out with fee := s.out.fee+1},c+1)
  | x::xs, s, c =>
    let z := process b p fixed stride x s
    stream b p fixed stride xs z.1 (c+z.2)

theorem stream_spec (b : Panel n) (p fixed stride : ℕ) (xs : List (Fin n))
    (s : Sink n L) (c : ℕ) (hd : p ≠ 0 → ∀ x, (events b x).Nodup)
    (hs : p ≠ 0 → Blank n s.heads) :
    stream b p fixed stride xs s c =
      (write fixed stride (scan b p xs).1 s.out,c+1+(xs.map (rowFee b p)).sum) := by
  induction xs generalizing s c with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨hc,ho,hf⟩ := process_spec b p fixed stride x s hd hs
    have he : (scan b p (x::xs)).1 = batch b p x ++ (scan b p xs).1 := rfl
    rw [stream,ih _ _ hc,ho,hf,he,write_append,List.map_cons,List.sum_cons]
    exact Prod.ext rfl (by omega)

def load (N : Input n) (code : List (Block p)) :=
  let b := host N p
  let h : Heads n := if p = 0 then #[] else Array.replicate n (cell n 0 0)
  let w := emptyBuilder n (stackWidth n p)
  let z := stream b.1 p code.length (slope code) (List.finRange n)
    ⟨h,w⟩ (b.2+headInit n p)
  (z.1,z.2+z.1.table.images.size*pullRate n+terminal n p z.1.table.headers.size)

theorem load_spec (N : Input n) (p : ℕ) :
    load N (Template.program p) =
      (packJobs (Template.program p) (discover N p).1,price N p) := by
  let h : Heads n := if p = 0 then #[] else Array.replicate n (cell n 0 0)
  have hh : p ≠ 0 → Blank n h := by
    intro hp
    simp only [h,ite_eq_right hp]
    exact blank_start n
  have ha := (packJobs_spec (discover_spec N p)).1
  have hs := ha.used.trans (contents_eq (discover_spec N p))
  have he := ha.jobs.trans (discover_spec N p).count
  let b := host N p
  let t := Template.program p
  let s := Sink.mk h (emptyBuilder n (stackWidth n p))
  have hd : p ≠ 0 → ∀ x, (events b.1 x).Nodup := by
    intro hp x
    simp only [b,host,ite_eq_right hp]
    exact (events_spec N x).1
  have hz := stream_spec b.1 p t.length (slope t) (List.finRange n) s (b.2+headInit n p) hd hh
  rw [← List.sum_toFinset _ (List.nodup_finRange n),ids] at hz
  change (let z := stream b.1 p t.length (slope t) (List.finRange n) s (b.2+headInit n p);
          (z.1,z.2+z.1.table.images.size*pullRate n+terminal n p z.1.table.headers.size)) = _
  rw [hz]
  exact Prod.ext rfl (congrArg₂ Nat.add (congrArg (fun i => b.2+headInit n p+1+
    (∑ x, rowFee b.1 p x)+i*pullRate n) hs) (congrArg (terminal n p) he))

end DyadicRank.Sieve.Pinned.Discovery.Linked
