import Mathlib.Data.List.Perm.Subperm

namespace CubicGraceful

def unpack (base : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | k+1, value => value % base :: unpack base k (value / base)

def edgeDists (edges labels : List Nat) : List Nat :=
  edges.map fun e =>
    let a := labels[e / 32]?.getD 0
    let b := labels[e % 32]?.getD 0
    max a b - min a b

/-- One concrete numeric graceful certificate on a graph's encoded edges. -/
def Certified (n m ep lp : Nat) : Prop :=
  let E := unpack 1024 m ep
  let L := unpack 32 n lp
  L.Nodup ∧ (L.all fun x => x ≤ m) = true ∧
  (E.all fun e => e / 32 < n && e % 32 < n) = true ∧
  (edgeDists E L).Nodup ∧ ((edgeDists E L).all fun d => 1 ≤ d && d ≤ m) = true

instance (n m ep lp : Nat) : Decidable (Certified n m ep lp) := by
  unfold Certified
  infer_instance

def AllCertified (n m : Nat) : List (Nat × Nat) → Prop
  | [] => True
  | (ep,lp)::rest => Certified n m ep lp ∧ AllCertified n m rest

instance (n m : Nat) (data : List (Nat × Nat)) : Decidable (AllCertified n m data) :=
  match data with
  | [] => isTrue trivial
  | (ep,lp)::rest =>
    letI : Decidable (AllCertified n m rest) := instDecidableAllCertified n m rest
    inferInstanceAs (Decidable (Certified n m ep lp ∧ AllCertified n m rest))

theorem cert_of_entry {n m : Nat} {rows : List (Nat × Nat)} :
    AllCertified n m rows → ∀ entry ∈ rows, Certified n m entry.1 entry.2 := by
  induction rows with
  | nil => simp
  | cons pair rest ih =>
      rcases pair with ⟨ep,lp⟩
      intro head entry hin
      rcases List.mem_cons.mp hin with h | h
      · subst entry
        exact head.1
      · exact ih head.2 entry h


theorem unpack_length (base k ep : Nat) : (unpack base k ep).length = k := by
  induction k generalizing ep with
  | zero => rfl
  | succ k ih => simp [unpack,ih]

theorem covers_all_differences {n m e l : Nat} (h : Certified n m e l) :
    (edgeDists (unpack 1024 m e) (unpack 32 n l)).Perm (List.range' 1 m) := by
  change _ ∧ _ ∧ _ ∧ _ ∧ _ at h
  let D := edgeDists (unpack 1024 m e) (unpack 32 n l)
  have hnodup : D.Nodup := h.2.2.2.1
  have hall : (D.all fun d => 1 ≤ d && d ≤ m) = true := h.2.2.2.2
  have hsub : D ⊆ List.range' 1 m := by
    intro d hd
    have hp := (List.all_eq_true.mp hall) d hd
    have hpp : 1 ≤ d ∧ d ≤ m := by simpa using hp
    rw [List.mem_range'_1]
    omega
  obtain ⟨l',hl',hsublist⟩ := List.subperm_iff.mp (hnodup.subperm hsub)
  have hlen : D.length = m := by simp [D,edgeDists,unpack_length]
  have hlen' : l'.length = m := by simpa using hl'.length_eq
  have heq : D = l' := hsublist.eq_of_length (hlen.trans hlen'.symm)
  change D.Perm _
  rw [heq]
  exact hl'

end CubicGraceful
#print axioms CubicGraceful.cert_of_entry

#print axioms CubicGraceful.covers_all_differences
