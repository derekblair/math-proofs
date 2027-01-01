import MathProofs.DyadicRank.StoredChoiceMachine

/-! On entry to the merge loop the free child has just returned.
The suffix beginning at d finishes with digit d in the register.
Its last recursive call is at d, not at j-1. -/
noncomputable section
namespace DyadicRank.StoredChoice
open StoredJet (Program)
open StoredPulse (Event gates)
variable {n p j : ℕ} {xs : List ℕ} {G : List ℕ → Program n p}

def Serves (G : List ℕ → Program n p) (r : Rates) (j : ℕ) (xs : List ℕ)
    (P : Program n p) : Prop :=
  ∃ es, Runs G r (.enter j xs) (.back j xs) es (bill r j) ∧ Emits es P

def From (d : ℕ) (is : List (Fin j)) : Prop :=
  d + is.length = j ∧ ∀ (t : ℕ) (ht : t < is.length), (is[t]).val = d+t

theorem From.all (j : ℕ) : From 0 (List.finRange j) := by
  refine ⟨by rw [List.length_finRange,Nat.zero_add],?_⟩
  intro t ht
  rw [List.getElem_finRange,Nat.zero_add]
  rfl

theorem From.next {d : ℕ} {i : Fin j} {is : List (Fin j)} (h : From d (i::is)) :
    i.val = d ∧ From (d+1) is := by
  obtain ⟨hl,he⟩ := h
  rw [List.length_cons] at hl
  refine ⟨he 0 (by simp),by omega,?_⟩
  intro t ht
  have hv := he (t+1) (Nat.succ_lt_succ ht)
  rw [List.getElem_cons_succ] at hv
  omega

set_option maxHeartbeats 800000 in
theorem loop (r : Rates) (hx : Fits p (j+1) xs) (f : Fin j → Program n p)
    (hf : ∀ i, Serves G r j (i.val::xs) (f i))
    (is : List (Fin j)) (d : ℕ) (hd : From d is) :
    ∃ es, Runs G r (.back j (j::xs)) (.resume j d xs) ([.up] ++ es)
      (leg r + is.length*(leg r+bill r j+leg r)) ∧ Emits es (StoredPad.acc f is) := by
  induction is generalizing d with
  | nil =>
    have he : d = j := hd.1
    subst d
    rw [List.length_nil,Nat.zero_mul,Nat.add_zero,StoredPad.acc]
    refine ⟨_,?_,.leaf _⟩
    exact .one (hx.push le_rfl) (by rw [tick,ite_eq_left rfl])
  | cons i is ih =>
    obtain ⟨hi,ht⟩ := hd.next
    subst d
    obtain ⟨es,ha,he⟩ := ih _ ht
    obtain ⟨fs,hb,hf'⟩ := hf i
    have hc : Runs G r (.resume j (i.val+1) xs) (.enter j (i.val::xs)) [.up] (leg r) :=
      .one (hx.push i.isLt) rfl
    have hu : Runs G r (.back j (i.val::xs)) (.resume j i.val xs)
        ([.down] ++ addTail n p 0) (leg r) :=
      .one (hx.push i.isLt.le) (by simp only [tick,ite_eq_right i.isLt.ne])
    rw [StoredPad.acc]
    refine ⟨_,?_,he.plus hf'⟩
    rw [List.length_cons,Nat.succ_mul]
    simpa only [List.append_assoc,Nat.add_assoc] using ha.join ((hc.join hb).join hu)

theorem node (r : Rates) (hx : Fits p (j+1) xs) (P : Program n p)
    (f : Fin j → Program n p) (hP : Serves G r j (j::xs) P)
    (hf : ∀ i, Serves G r j (i.val::xs) (f i)) :
    Serves G r (j+1) xs (StoredPad.plus P
      (StoredPad.minus (StoredPad.acc f (List.finRange j)))) := by
  obtain ⟨es,ha,he⟩ := hP
  obtain ⟨fs,hb,hu⟩ := loop r hx f hf _ _ (From.all j)
  have hc : Runs G r (.enter (j+1) xs) (.enter j (j::xs)) [] (leg r) := .one hx rfl
  have hd : Runs G r (.resume j 0 xs) (.back (j+1) xs)
      (negTail n p 0 ++ [.down] ++ addTail n p 0) r.tick :=
    .one (hx.push (Nat.zero_le _)) rfl
  rw [List.length_finRange] at hb
  refine ⟨_,?_,he.plus hu.minus⟩
  rw [bill,Nat.succ_mul]
  have hz : r.tick+(j*(leg r+bill r j+leg r)+(leg r+bill r j+leg r)) =
      leg r+bill r j+(leg r+j*(leg r+bill r j+leg r))+r.tick := by omega
  rw [hz]
  simpa only [List.nil_append,List.append_assoc] using ((hc.join ha).join hb).join hd

end DyadicRank.StoredChoice
