import MathProofs.HasseJump.ClauseDigits

/-! # Reading the truth assignment from the ordered slots -/

namespace HasseJump.WeightedCNF
open HasseTreedepth Param Finset

variable {k n w : ℕ} {rs : Rows}

def singleGate (rs : Rows) := [[Leaf.gate ⟨true,rs⟩]]

def Valid (rs : Rows) (a : Record k n w) : Prop :=
  WCertValidD k n w (singleGate rs) a.i a.j a.r a.P a.U a.LO a.HI = true

def support (u : Fin k → Fin n) := univ.image u

theorem support_bit (u : Fin k → Fin n) (i : ℕ) :
    bit (support u) i = true ↔ ∃ s, (u s).val = i := by
  unfold bit
  split
  · simp [support,Fin.ext_iff]
  · exact ⟨by simp,fun ⟨s,h⟩ => by have := (u s).isLt; omega⟩

theorem ordered_unique {u v : Fin k → Fin n} (hu : StrictMono u) (hv : StrictMono v)
    (e : support u = support v) : u = v := by
  funext i
  induction hm : i.val using Nat.strong_induction_on generalizing i with
  | h m ih =>
    have left : u i ∈ support v := by
      rw [← e]
      exact mem_image.mpr ⟨i,mem_univ i,rfl⟩
    have right : v i ∈ support u := by
      rw [e]
      exact mem_image.mpr ⟨i,mem_univ i,rfl⟩
    obtain ⟨j,_,hj⟩ := mem_image.mp left
    obtain ⟨l,_,hl⟩ := mem_image.mp right
    apply le_antisymm
    · rw [← hl]
      apply hu.monotone
      by_contra! h
      have eq := ih l.val (by rw [← hm]; exact h) l rfl
      exact (hv h).ne (eq.symm.trans hl)
    · rw [← hj]
      apply hv.monotone
      by_contra! h
      have eq := ih j.val (by rw [← hm]; exact h) j rfl
      exact (hu h).ne (eq.trans hj)

theorem can_select {u : Fin k → Fin n} (h : Satisfies rs (support u)) :
    (leafOf (singleGate rs) 0 0).selRowOK 0 = true := by
  refine (Leaf.selRowOK_eq_true _ _).mpr ⟨fun _ => rfl,?_,fun _ => ⟨rfl,?_⟩⟩
  · intro hs
    exact False.elim (Bool.false_ne_true hs)
  · intro r hr he
    have a := List.all_eq_true.mp h r hr
    rw [he,List.any_nil] at a
    contradiction

theorem pack_valid (hw : 1 ≤ w) (wf : WellFormed w n rs) {u : Fin k → Fin n}
    (hu : StrictMono u) (h : Satisfies rs (support u)) (p : Pattern k w) :
    Valid rs (pack u p) := by
  have yes (s : Fin k) := (support_bit u (u s).val).mpr ⟨s,rfl⟩
  have no (i : ℕ) (hi : ∀ s, (u s).val ≠ i) : bit (support u) i = false :=
    Bool.eq_false_iff.mpr fun t => by
      obtain ⟨s,e⟩ := (support_bit u i).mp t
      exact hi s e
  apply (WCertValidD_eq_true k n w (singleGate rs) 0 0 0 p
    (certU k n u w p) (certLO k n u w p) (certHI k n u w p)).mpr
  exact WCertValidD_certOf (singleGate rs) (i := 0) (j := 0) (r := 0) (P := p)
    (X := bit (support u)) (u := u) (w := w)
    (show 0 < 1 from Nat.zero_lt_one) (can_select h) yes no (fun _ _ hlt => hu hlt) hw
    (fun r hr => (wf r hr).1) h (fun he => by change true = false at he; contradiction)

/-- A negative literal fails at a selected variable. A positive literal
fails inside a gap, possibly the first or last gap. -/
def Witness (u : Fin k → Fin n) (l : Lit) (p : ℕ) : Prop :=
  (∃ s : Fin k, s.val = p ∧ l.pos = false ∧ l.v = (u s).val) ∨
  (∃ g : Fin (k+1), k ≤ p ∧ g.val = p-k ∧ l.pos = true ∧
    InGap (loOf u g) (hiOf u g) l.v)

theorem false_place {u : Fin k → Fin n} (hu : StrictMono u) {l : Lit}
    (hl : l.v < n) (hf : Lit.eval (bit (support u)) l = false) :
    ∃ p : Fin (2*k+1), Witness u l p := by
  rcases Lit.eval_eq_false_iff.mp hf with ⟨pos,no⟩ | ⟨neg,yes⟩
  · let a : Fin n := ⟨l.v,hl⟩
    have miss (s : Fin k) (e : u s = a) : False :=
      (Bool.eq_false_iff.mp no) ((support_bit u _).mpr ⟨s,congrArg Fin.val e⟩)
    obtain ⟨g,left,right⟩ := exists_gap u (fun _ _ h => hu h) miss
    exact ⟨⟨k+g.val,by omega⟩,Or.inr ⟨g,Nat.le_add_right _ _,(Nat.add_sub_cancel_left _ _).symm,
      pos,inGap_of_exists_gap left right⟩⟩
  · obtain ⟨s,e⟩ := (support_bit u _).mp yes
    exact ⟨⟨s.val,by omega⟩,Or.inl ⟨s,rfl,neg,e.symm⟩⟩

theorem models_of_packs (wf : WellFormed w n rs) {u : Fin k → Fin n} (hu : StrictMono u)
    (ok : ∀ p : Pattern k w, Valid rs (pack u p)) : Satisfies rs (support u) := by
  apply List.all_eq_true.mpr
  intro r hr
  by_contra bad
  have no := list_any_eq_false.mp (Bool.eq_false_iff.mpr bad)
  have places (t : ℕ) (ht : t < r.length) := false_place hu
    ((wf r hr).2 _ (List.getD_mem' ht Lit.dflt)) (no _ (List.getD_mem' ht Lit.dflt))
  choose f hf using places
  let a (t : ℕ) := if ht : t < r.length then (f t ht).val else 0
  have ha (t : ℕ) : a t < 2*k+1 := by
    unfold a
    split
    · exact Fin.isLt _
    · omega
  let p : Pattern k w := ⟨numOf (2*k+1) w a,numOf_lt (by omega) w a ha⟩
  have valid := (WCertValidD_eq_true k n w (singleGate rs) 0 0 0 p
    (certU k n u w p) (certLO k n u w p) (certHI k n u w p)).mp (ok p)
  have block : rs.any (rowFalseD k (digit (2*k+1) p) (digit (n+1) (certU k n u w p))
      (digit (n+1) (certLO k n u w p)) (digit (n+1) (certHI k n u w p))) = false :=
    valid.2.2.2
  apply (Bool.eq_false_iff.mp (list_any_eq_false.mp block r hr))
  apply rowFalseD_eq_true.mpr
  intro t ht
  have tw := lt_of_lt_of_le ht (wf r hr).1
  have eq : digit (2*k+1) p t = (f t ht).val :=
    (digit_numOf (by omega) w a ha tw).trans (dif_pos ht)
  rw [eq]
  exact litFalseAt_of_place (u := u) (l := r.getD t Lit.dflt) tw eq (f t ht).isLt
    (slotCertP_certOf u p) valid.2.2.1 (hf t ht)

end HasseJump.WeightedCNF
