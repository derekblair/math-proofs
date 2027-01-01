import MathProofs.DyadicRank.StoredPassSample

/-! Run lengths are discovered by testing the keys on the bank.
A failed comparison leaves the current key for the next run. -/
namespace DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine
open Site Action Code

def File (h : Store) : ℕ → List ℕ → Prop
  | _, [] => True
  | p, k :: ks => h (key p) = k ∧ File h (p+1) ks

variable {a w q j p : ℕ} {h g : Store} {m : Array ℕ} {c d : List ℕ}

theorem File.copy (hf : File h p c) (he : ∀ i, g (key i) = h (key i)) : File g p c := by
  induction c generalizing p with
  | nil => trivial
  | cons k c ih => exact ⟨(he _).trans hf.1,ih hf.2⟩

theorem File.rest (hf : File h p (c ++ d)) : File h (p+c.length) d := by
  induction c generalizing p with
  | nil => exact hf
  | cons k c ih =>
    rw [List.length_cons,show p+(c.length+1) = (p+1)+c.length by omega]
    exact ih (p := p+1) hf.2

def consume (q a j : ℕ) : ℕ → ℕ → Code ℕ
  | 0, p => done p
  | fuel+1, p =>
    read (key p) fun z =>
      if z/a = j then read (key p) fun k =>
        seq (fun _ => consume q a j fuel (p+1)) (addHit q a k)
      else done p

def boundary (p : ℕ) (d : List ℕ) : List Action :=
  if d.isEmpty then [] else [rd (key p)]

theorem next_hit (a p k : ℕ) (c : List ℕ) :
    hits a p (k :: c) =
      rd (key p) :: rd (key p) :: (addLog a k ++ hits a (p+1) c) := by
  rw [hits,List.zipIdx_cons,List.zipIdx_succ,List.flatMap_cons,List.flatMap_map]
  simp only [hits,Nat.add_zero,List.cons_append,List.nil_append,addLog]
  apply congrArg (List.cons _)
  apply congrArg (List.cons _)
  apply congrArg (_ ++ ·)
  rw [List.flatMap_def,List.flatMap_def]
  apply congrArg List.flatten
  apply List.map_congr_left
  rintro ⟨z,i⟩ _
  dsimp only
  rw [show p+(i+1) = p+1+i by omega]

set_option maxHeartbeats 600000 in
theorem consume_spec (hq : 0 < q) (hw : q ≤ 2^w) (hm : Square a h m)
    {f : ℕ → ℕ} (hv : Vector a h f) (hf : File h p (c ++ d))
    (hc : ∀ k ∈ c, k/a = j) (hd : ∀ k ∈ d, j < k/a) :
    ∃ g, Steps w (consume q a j (c.length+d.length) p) h (p+c.length) g
      (hits a p c ++ boundary (p+c.length) d) ∧
      Vector a g (accum q a m c f) ∧ Local a h g := by
  induction c generalizing p h f with
  | nil =>
    refine ⟨h,?_,hv,fun _ _ => rfl⟩
    cases d with
    | nil => exact .stop
    | cons k d =>
      have he : h (key p) / a ≠ j := by rw [hf.1]; exact (hd k List.mem_cons_self).ne'
      rw [List.length_nil,Nat.zero_add,List.length_cons,consume]
      refine .get ?_
      rw [ite_eq_right he]
      exact .stop
  | cons k c ih =>
    have hk := hf.1
    obtain ⟨u,hu,he,hp⟩ := hit_spec hq hw hm hv k
    have ht : File u (p+1) (c ++ d) :=
      File.copy (h := h) hf.2 (fun i => hp (key i) (by simp))
    obtain ⟨g,hg,hv',hp'⟩ := ih (p := p+1) (f := inc q a k m f) (hp.square hm)
      he ht (fun _ h => hc _ (List.mem_cons_of_mem _ h))
    refine ⟨g,?_,hv',hp.chain hp'⟩
    rw [List.length_cons,Nat.succ_add,consume,next_hit,List.cons_append,List.cons_append,
      List.append_assoc,show p+(c.length+1) = p+1+c.length by omega]
    refine .get ?_
    rw [hk,ite_eq_left (hc k List.mem_cons_self)]
    refine .get ?_
    rw [hk]
    exact hu.thenDo (f := fun _ => consume q a j (c.length+d.length) (p+1)) hg

end DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine
