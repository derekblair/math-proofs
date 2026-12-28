import MathProofs.HasseJump.CountingScan

/-! # A nonadaptive list of individual position queries

Every tagged order contributes a full row of padded positions. The
caller retains the tag and instance. Each actual question also has its
own copy of the instance, so this representation needs no sharing.
-/

namespace HasseJump.CountingPosition
open HasseTreedepth Param
open HasseJump.AnchorOrder (Batch Four fours countFour)

abbrev Row := Batch.Tagged × List (Four × ℕ)

def width (q : Batch.Tagged) := fours.size q.2 * fours.size q.2 + 1

def expand (q : Batch.Tagged) : Row :=
  (q,(List.range (width q)).map fun i => (q.2,i))

noncomputable def reply (z : Row) : Batch.Tagged × List ℕ :=
  (z.1,z.2.map fun p => digit 2 (countFour p.1) p.2)

theorem expand_time {M : CostModel} : PTS M (List.map expand) := by
  have raw : PTS M fun q : Batch.Tagged => q.2.val.val := PTS.snd.recode fun _ => rfl
  have n : PTS M fun q : Batch.Tagged => fours.size q.2 :=
    (raw.fst'.comp pts_posetCode).comp pts_N
  have w : PTS M width := (n.mul n).add (PTS.const 1)
  have positions : PTS M fun q : Batch.Tagged => (expand q).2 :=
    (PTS.snd.pair w.range').comp (PTS.map (PTS.ident (α := Four × ℕ)))
  exact PTS.map' (PTS.ident.pair positions)

theorem reply_eq (q : Batch.Tagged) :
    reply (expand q) = (q,digits (width q) 2 (countFour q.2)) := by
  simp only [reply,expand,List.map_map,Function.comp_def,row_eq]

theorem replies_eq (qs : List Batch.Tagged) :
    (((qs.map expand).map reply).map Batch.unbox) = qs.map Batch.answered := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    rw [List.map_cons,List.map_cons,List.map_cons,List.map_cons,ih,reply_eq]
    exact congrArg (fun a => (q,a) :: qs.map Batch.answered)
      (Batch.unpack_digits _ _ (Nat.size_le.mp (Batch.answer_bits q.2)))

theorem width_le (q : Batch.Tagged) : width q + 1 ≤ csize q := by
  let p := q.2.val.val.1.code
  let line := fun i => (List.finRange p.N).map (p.lt i)
  have rows (l : List (Fin p.N)) : l.length*p.N+1 ≤ csize (l.map line) := by
    induction l with
    | nil => simp
    | cons i l ih =>
      have h : p.N ≤ csize (line i) := by
        simpa only [line,List.length_map,List.length_finRange] using length_le_csize (line i)
      rw [List.length_cons,Nat.succ_mul l.length p.N,List.map_cons,csize_cons]
      omega
  have h := rows (List.finRange p.N)
  rw [List.length_finRange] at h
  have le : p.N*p.N+1+1 ≤ csize p := by
    change p.N*p.N+1+1 ≤ csize p.N + csize ((List.finRange p.N).map line) + 1
    omega
  exact le.trans ((csize_fst_le q.2.val.val).trans (csize_snd_le q))

theorem calls_le (qs : List Batch.Tagged) :
    ((qs.map expand).map fun z => z.2.length).sum ≤ csize qs := by
  induction qs with
  | nil => simp
  | cons q qs ih =>
    have len : (expand q).2.length = width q := by
      rw [expand,List.length_map,List.length_range]
    rw [List.map_cons,List.map_cons,List.sum_cons,len,csize_cons]
    have := width_le q
    omega

theorem replies_le (qs : List Batch.Tagged) :
    csize ((qs.map expand).map reply) ≤ 4 * csize qs := by
  induction qs with
  | nil => simp
  | cons q qs ih =>
    rw [List.map_cons,List.map_cons,reply_eq,csize_cons,csize_cons,csize_prod]
    have small := width_le q
    have ds := Batch.digit_size (width q) (countFour q.2)
    omega

private theorem row_le (q : Batch.Tagged) {s : ℕ} (h : csize q ≤ s) :
    csize (expand q) ≤ csize q * (2*s + 5) := by
  have w := width_le q
  have size (p : Four × ℕ) (hp : p ∈ (expand q).2) : csize p ≤ 2*s+1 := by
    change p ∈ (List.range (width q)).map (fun i => (q.2,i)) at hp
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hp
    have lt := List.mem_range.mp hi
    have sub := csize_snd_le q
    rw [csize_prod,csize_nat]
    omega
  have len : (expand q).2.length = width q := by
    rw [expand,List.length_map,List.length_range]
  have total := sum_map_le_of_mem (v := csize) size
  rw [len] at total
  have bound := total.trans (Nat.mul_le_mul_right _ (show width q ≤ csize q by omega))
  change csize q + csize (expand q).2 + 1 ≤ _
  rw [csize_list,len,Nat.mul_add (csize q) (2*s) 5]
  rw [Nat.mul_add,Nat.mul_one] at bound
  omega

theorem questions_le (qs : List Batch.Tagged) :
    csize (qs.map expand) ≤ csize qs * (2*csize qs + 5) := by
  suffices aux : ∀ s, csize qs ≤ s → csize (qs.map expand) ≤ csize qs * (2*s+5) from
    aux _ le_rfl
  induction qs with
  | nil =>
    intro s _
    rw [List.map_nil,csize_nil,one_mul]
    omega
  | cons q qs ih =>
    intro s h
    rw [csize_cons] at h
    have a := row_le q (s := s) (by omega)
    have b := ih s (by omega)
    rw [List.map_cons,csize_cons,csize_cons,Nat.add_mul,Nat.add_mul,one_mul]
    omega

end HasseJump.CountingPosition
