import WordTableLoop

namespace TripodTerminal

abbrev TripleWords := MProd (Array UInt16) (MProd ByteArray ByteArray)

def wordHi (w : UInt16) : UInt8 := (w >>> 8).toUInt8

def tripleStep (dest : Nat→Nat) (r : TripleWords) (i : Nat) : TripleWords :=
  let a := r.1
  let hi := r.2.1
  let lo := r.2.2
  let l := clearLowest i
  let q := (i-l).log2
  let z := a[l]! ||| ((1 : UInt16) <<< (dest q).toUInt16)
  ⟨a.push z,hi.push (wordHi z),lo.push z.toUInt8⟩

def ByteExact (f : Nat→UInt8) (a : ByteArray) (n : Nat) : Prop :=
  a.data.size=n ∧ ∀ i<n, a.data[i]! = f i

def TripleExact (d : Nat→Nat) (r : TripleWords) (n : Nat) : Prop :=
  WidthExact d r.1 n ∧ ByteExact (fun j => wordHi (imageOf d j)) r.2.1 n ∧
    ByteExact (fun j => (imageOf d j).toUInt8) r.2.2 n

theorem byte_get_data (a : ByteArray) (i : Nat) (h : i<a.data.size) :
    a[i]! = a.data[i]! := by
  cases a
  rename_i data
  have hh : i<(ByteArray.mk data).size := h
  rw [getElem!_pos (ByteArray.mk data) i hh, getElem!_pos data i h]
  rfl

theorem byte_push_exact (f : Nat→UInt8) (a : ByteArray) (n : Nat)
    (ha : ByteExact f a n) :
    ByteExact f (a.push (f n)) (n+1) := by
  constructor
  · simp [ha.1]
  · intro i hi
    have hb : i < (a.push (f n)).data.size := by simpa [ha.1] using hi
    rw [getElem!_pos (a.push (f n)).data i hb]
    simp only [ByteArray.data_push,Array.getElem_push]
    by_cases h : i<n
    · have h' : i<a.data.size := ha.1.symm ▸ h
      rw [dif_pos h']
      simpa [getElem!_pos a.data i h'] using ha.2 i h
    · have h' : ¬i<a.data.size := by rwa [ha.1]
      have e : i=n := by omega
      rw [dif_neg h',e]

theorem triple_initial (d : Nat→Nat) :
    TripleExact d (⟨#[0],(ByteArray.emptyWithCapacity 65536).push 0,
     (ByteArray.emptyWithCapacity 65536).push 0⟩ : TripleWords) 1 := by
  have h := width_initial d
  have e : imageOf d 0 = 0 := (h.2 0 (by decide)).symm
  refine ⟨h,⟨rfl,?_⟩,⟨rfl,?_⟩⟩
  all_goals
    intro i hi
    have hi0 : i=0 := by omega
    subst i
    first | change (0 : UInt8) = wordHi (imageOf d 0) | change (0 : UInt8) = (imageOf d 0).toUInt8
    rw [e]
    rfl

theorem triple_step_exact (d : Nat→Nat) (r : TripleWords) (n : Nat)
    (hn : 0<n) (hn16 : n<65536) (hd : ∀ j<16,d j<16)
    (hr : TripleExact d r n) : TripleExact d (tripleStep d r n) (n+1) := by
  have hl : clearLowest n < n := (clearLowest_actual n hn).1
  have hz := imageOf_step d n hn hn16 hd
  have hword : r.1[clearLowest n]! |||
       ((1 : UInt16) <<< (d ((n-clearLowest n).log2)).toUInt16) = imageOf d n := by
    rw [hr.1.2 _ hl, ←hz]
  exact ⟨width_step_exact d r.1 n hn hn16 hd hr.1,
    by simpa only [tripleStep,hword] using
      byte_push_exact (fun j => wordHi (imageOf d j)) r.2.1 n hr.2.1,
    by simpa only [tripleStep,hword] using
      byte_push_exact (fun j => (imageOf d j).toUInt8) r.2.2 n hr.2.2⟩

theorem triple_range_exact (d : Nat→Nat) (r : TripleWords) (start count : Nat)
    (hs : 0<start) (hb : start+count≤65536)
    (hd : ∀ j<16,d j<16) (hr : TripleExact d r start) :
    TripleExact d ((List.range' start count).foldl (tripleStep d) r) (start+count) := by
  induction count generalizing r start with
  | zero => simpa
  | succ n ih =>
    rw [List.range'_succ,List.foldl_cons]
    have ht := triple_step_exact d r start hs (by omega) hd hr
    rw [show start + (n+1) = start+1+n by omega]
    exact ih (tripleStep d r start) (start+1) (by omega) (by omega) ht

#print axioms triple_range_exact
end TripodTerminal
