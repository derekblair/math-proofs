import URMPostorderShuttleFile
import URMPostorderWalk

namespace URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Shuttle

open URMTreewidth Pins Finset
variable {p t : ℕ}

def access (m : Mode) (t : ℕ) (f : List Bool) (x : BitVec p) :
    Option (Fin (t+1) × List Bool) := do
  let s ← run m (code p (t+1)) (start f x)
  let i := s.pins.idxOf true
  if h : i < t+1 then some (⟨i,h⟩,s.file) else none

theorem access_eq (m : Mode) (a u : Pins.Slots p t) (x : BitVec p) (k : Fin (t+1))
    (ok : ∀ i, matchPin m (a i) x (decide (k < i)) = decide (k = i))
    (out : ∀ i, update m (decide (k = i)) (a i) x = u i) :
    access m t (file a) x = some (k,file u) := by
  obtain ⟨s,v,h⟩ := sweep m a u x k ok out
  simp only [access,h,Option.bind_eq_bind,Option.bind_some,location k.isLt,dite_eq_left k.isLt,port]

variable {a : Pins.Slots p t} {s : Finset (BitVec p)} {f : BitVec p → Fin (t+1)} {x : BitVec p}

theorem occupied (inv : Holds a s f) (hx : x ∈ s) (i : Fin (t+1)) :
    test a x i = decide (f x = i) := by
  apply Bool.eq_iff_iff.mpr
  simp only [test_eq,inv i x,hx,true_and,decide_eq_true_eq]

theorem lookup (inv : Holds a s f) (hx : x ∈ s) :
    access .look t (file a) x = some (f x,file a) := by
  apply access_eq
  · intro i
    rw [← occupied inv hx]
    apply Bool.eq_iff_iff.mpr
    simp [matchPin,pick,test,same_bits]
  · intro i
    simp [update]

theorem delete (inv : Holds a s f) (hx : x ∈ s) :
    access .erase t (file a) x = some (f x,file (Pins.clear a x)) := by
  apply access_eq
  · intro i
    rw [← occupied inv hx]
    apply Bool.eq_iff_iff.mpr
    simp [matchPin,pick,test,same_bits]
  · intro i
    rw [← occupied inv hx]
    rfl

theorem insert_key (inv : Holds a (s.erase x) f) (hx : x ∈ s) (size : s.card ≤ t+1) :
    access .fill t (file a) x = some (gap a,file (place a x)) := by
  have miss := vacant_free (s.erase x) f (by rw [card_erase_of_mem hx]; omega)
  have vac : (a (gap a)).1 = false := by
    cases he : (a (gap a)).1 with
    | false => rfl
    | true =>
      have hit := (inv (gap a) (a (gap a)).2).mp (Prod.ext he rfl)
      rw [inv.gap_eq] at hit
      exact (miss (mem_image.mpr ⟨_,hit⟩)).elim
  have below := ((gap_pin a (gap a) ⟨_,vac⟩).mp rfl).2
  apply access_eq
  · intro i
    rcases lt_trichotomy i (gap a) with l|e|r
    · simp [matchPin,pick,below i l,ne_of_gt l]
    · subst i; simp [matchPin,pick,vac]
    · simp [matchPin,pick,r,ne_of_lt r]
  · intro i
    simp [update,place]

end URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Shuttle

#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Shuttle.access_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Shuttle.occupied
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Shuttle.lookup
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Shuttle.delete
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Shuttle.insert_key
