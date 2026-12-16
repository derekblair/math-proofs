import MathProofs.PolyspacePoset.MeetCode

/-! A pass keeps a single word at the bottom of the scratch area.
Accepted cuts update it in place. Rejections use only the decision
area above it. -/
namespace PolyspacePoset.Store
open Machine Serial Finset

variable {n a : ℕ} {p : Machine.Matrix n} {m : Memory}
  {l : List (Point p)} {I : Finset (Point p)}

def addCut (l : List (Point p)) (g : ℕ → ℕ) (a : ℕ) :=
  let b := a + digits n
  call (combine false n (loadWord n a) (meetCode l g) b) b a (digits n)

def cutCode (l : List (Point p)) (g : ℕ → ℕ) (a : ℕ) :=
  dispatch (a+digits n) (candidate false (numbered p) l (n/2)) (addCut l g a) .done

def passCode (p : Machine.Matrix n) (g : ℕ → ℕ) : Segment := fun a =>
  enumerateCode (numbered p) (constant n 0 a) (fun l => cutCode l g a)

def cutFee (n : ℕ) := digits n + meetFee n + overhead n + digits n
def passFee (n : ℕ) := digits n+1+(candidateSize n+1)+cutFee n

theorem pass_poly : Poly passFee :=
  ((digits_poly.add (.const 1)).add (candidate_size_poly.add (.const 1))).add
    (((digits_poly.add meet_poly).add overhead_poly).add digits_poly)

variable [PartialOrder (Point p)] [DecidableLT (Point p)]

theorem add_cut (pm : Reads false m p) (db : n*n ≤ a) (hl : Enumerates l I)
    (sub : I ⊆ (numbered p).toFinset) (g : ℕ → ℕ) (z : Line n) (h : Holds m a (bits z.out)) :
    Returns m a (bits (accumulate n (labels p) (numbered p) (numbered p) g l z).out)
      (cutFee n*splitWork I) (passFee n) (run (addCut l g a) m) := by
  have pos := split_pos I
  have sum := combine_scaled pos false ((load_ok h le_rfl).scale pos)
    (meet_ok pm (db.trans (Nat.le_add_right ..)) hl sub g)
  have r := sum.start.pull (b := a) (k := digits n) (by rw [bits_length])
  rw [bits_length] at r
  have := Nat.le_mul_of_pos_right (digits n) pos
  simp only [accumulate,follow,addBits_out]
  exact r.weaken (by rw [cutFee,Nat.add_mul _ (digits n)]; omega) (by unfold passFee cutFee; omega)

def WordState (n : ℕ) := Recorded (α := Word n) (fun _ => True) bits

theorem cut_ok (pm : Reads false m p) (db : n*n ≤ a) (hl : Enumerates l I)
    (sub : I ⊆ (numbered p).toFinset) (g : ℕ → ℕ) (z : Line n) (h : Holds m a (bits z.out)) :
    WordState n a (passFee n) m
      (if accepts (labels p) (numbered p) (n/2) l then
        accumulate n (labels p) (numbered p) (numbered p) g l z else z)
      (cutCode l g a)
      (price (numbered p).toFinset (n/2) (candidateSize n+1) (fun J => cutFee n*splitWork J) I) := by
  have hn := enumerate_self (numbered_nodup p)
  have size := numbered_card p
  have bus := candidate_bus (v := false) (d := n/2) (db.trans (Nat.le_add_right a (digits n)))
    (hn.length.le.trans size.le) (hl.length.le.trans ((card_le_card sub).trans size.le))
  have eq := candidate_ok (d := n/2) pm hn hl
  refine ⟨trivial,?_⟩
  unfold price cutCode
  apply dispatch_ok bus (Nat.le_add_right ..) (by unfold passFee; omega)
  intro r e
  have hold := h.agree e (by rw [bits_length])
  simp only [accepts_eq (labels p) hl hn,eq]
  split
  · have u := input_agree pm e (db.trans (Nat.le_add_right ..))
    exact add_cut u db hl sub g z hold
  · exact ⟨Agree.refl a r,hold,by rw [bits_length]; unfold passFee; omega,le_rfl,Nat.zero_le _⟩

variable (p) in
theorem total_eq :
    totalWork (numbered p) =
      2^n + ∑ I ∈ ideals (numbered p).toFinset (n/2), splitWork I := by
  rw [totalWork,List.dedup_eq_self.mpr (numbered_nodup p),numbered_card]
  exact sweep_sum (numbered_nodup p) (Subset.refl _) _ id splitWork (fun _ _ _ => rfl) _

variable (p) in
theorem pass_charge :
    digits n+1 + (2^((numbered p).toFinset.card)*(candidateSize n+1) +
      ∑ I ∈ ideals (numbered p).toFinset (n/2), cutFee n * splitWork I) ≤
    passFee n * totalWork (numbered p) := by
  rw [total_eq,numbered_card,Nat.mul_add (passFee n),← Finset.mul_sum,← Nat.add_assoc]
  apply Nat.add_le_add
  · rw [Nat.mul_comm (passFee n)]
    apply le_trans _ (Nat.mul_le_mul_left _ (Nat.le_add_right ..))
    rw [Nat.mul_add _ (digits n+1)]
    exact Nat.add_le_add_right (Nat.le_mul_of_pos_left _ (by positivity)) _
  · exact Nat.mul_le_mul_right _ (Nat.le_add_left ..)

theorem pass_ok (pm : Reads false m p) (db : n*n ≤ a) (g : ℕ → ℕ) :
    Costs m a (totalWork (numbered p)) (passCode p g) (passFile n (labels p) (numbered p) g).out
      (passFee n) := by
  intro r b e l
  have init : WordState n b (passFee n) r (Serial.put n 0) (constant n 0 b) (digits n+1) :=
    ⟨trivial,(Builds.start (put_word n 0)).weaken le_rfl (by unfold passFee; omega)⟩
  have h := enumerate_ok (d := n/2) (u := candidateSize n+1)
    (input_agree pm e db) (db.trans l) (enumerate_self (numbered_nodup p))
    (fun z => cutCode z g b) (accumulate n (labels p) (numbered p) (numbered p) g)
    (fun I => cutFee n*splitWork I) init
    (fun _ _ hl sub _ mat z _ hold => cut_ok mat (db.trans l) hl sub g z hold)
  exact h.2.weaken (pass_charge p) le_rfl

end PolyspacePoset.Store
