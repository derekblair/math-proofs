import MathProofs.DyadicRank.DestinationSweep

/-! Count retained chains from their heads. This consumer never
examines a node. Both counters have the widths of the eventual
write cursors, including the exclusive ends. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Reservation
open Arena (Word narrow narrow_ok)
open Packed (headWidth dataWidth contents imageCount)
open Cache.Slots.Deferred (advance advance_spec)
open Route (Input)
variable {n : ℕ}

structure Lengths (n : ℕ) where
  heads : Word (headWidth n)
  data : Word (dataWidth n)

def zero (n : ℕ) : Lengths n := ⟨narrow _ 0,narrow _ 0⟩

def add (s : Lengths n) (k : ℕ) : Lengths n :=
  ⟨(advance (headWidth n) s.heads.val 1).1,(advance (dataWidth n) s.data.val k).1⟩

def counter (n : ℕ) : Destination.Port n (Lengths n) where
  send s _ _ d _ := add s d.val
  emit s j := add s j.2.length
  agrees := by
    intro s k a d i xs _ hd
    exact congrArg (add s) hd

theorem count_spec (js : List (Job n)) (s : Lengths n)
    (he : s.heads.val+js.length < 2^headWidth n)
    (hu : s.data.val+(contents js).length < 2^dataWidth n) :
    let t := js.foldl (counter n).emit s
    t.heads.val = s.heads.val+js.length ∧ t.data.val = s.data.val+(contents js).length := by
  induction js generalizing s with
  | nil => exact ⟨rfl,rfl⟩
  | cons j js ih =>
    rw [List.length_cons] at he
    rw [contents,List.length_append] at hu
    have hh : (add s j.2.length).heads.val = s.heads.val+1 :=
      (advance_spec (L := headWidth n) (x := s.heads.val) (y := 1) (by omega)).2
    have hd : (add s j.2.length).data.val = s.data.val+j.2.length :=
      (advance_spec (L := dataWidth n) (x := s.data.val) (y := j.2.length) (by omega)).2
    obtain ⟨ha,hb⟩ := ih (add s j.2.length) (by rw [hh]; omega) (by rw [hd]; omega)
    rw [List.foldl_cons]
    refine ⟨ha.trans ?_,hb.trans ?_⟩
    · rw [hh,List.length_cons]
      omega
    · rw [hd,contents,List.length_append,add_assoc]

def measure (a : Neighbor.Index n) (p : ℕ) :=
  Destination.dispatch (counter n) a p (zero n)

theorem measure_spec (N : Input n) (p : ℕ) :
    let z := measure (Scratch.padded N p) p
    Destination.Ready (Scratch.padded N p) p z.1 ∧
      z.1.sink.out.heads.val = (eligible N p).card ∧ z.1.sink.out.data.val = imageCount N p ∧
      z.2.1 = Scratch.slots N p ∧ z.2.2 = Growth.length N p := by
  obtain ⟨hr,hw,_,_,_,hb,hd⟩ := Destination.dispatch_spec (counter n) N p (zero n)
  have hc := Forward.covers N p
  obtain ⟨he,hu⟩ := Packed.lengths_fit N p
  have hh : (zero n).heads.val = 0 := narrow_ok _ _ (by positivity)
  have hi : (zero n).data.val = 0 := narrow_ok _ _ (by positivity)
  obtain ⟨ha,hx⟩ := count_spec (Forward.order N p) (zero n)
    (by rw [hh,zero_add,hc.count]; exact he)
    (by rw [hi,zero_add,Packed.contents_eq hc]; exact hu)
  rw [hh,zero_add,hc.count] at ha
  rw [hi,zero_add,Packed.contents_eq hc] at hx
  refine ⟨hr,?_,?_,hb,hd⟩
  · rw [measure,hw,ha]
  · rw [measure,hw,hx]

end DyadicRank.Sieve.Pinned.Discovery.Reservation
