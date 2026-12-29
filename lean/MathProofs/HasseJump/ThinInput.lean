import MathProofs.HasseJump.ThinInputData

/-! # Numbering the source digraph of the thin-set reduction

Rows come first, followed by marks. Each subsequent pair belongs to
one cell in set-major order. The test for arcs uses only natural
indices and table lookups, including on the missing cells.
-/

namespace HasseJump.Thin.Grid

def block (q i : ℕ) := (i - (2*q+1)) / 2

def setOfIndex (q i : ℕ) := block q i / q

def rowOfIndex (q i : ℕ) := block q i % q

def side (q i : ℕ) := (i - (2*q+1)) % 2

def entryAt (g : RawGrid) (i : ℕ) :=
  (g.2.2.getD (setOfIndex g.1 i) []).getD (rowOfIndex g.1 i) 0

def columnAt (g : RawGrid) (i : ℕ) :=
  bif decide (entryAt g i = 0) then rowOfIndex g.1 i else entryAt g i - 1

def incoming (g : RawGrid) (i : ℕ) :=
  bif decide (side g.1 i = 0) then g.1 + columnAt g i else rowOfIndex g.1 i

def outgoing (g : RawGrid) (i : ℕ) :=
  bif decide (side g.1 i = 0) then rowOfIndex g.1 i else g.1 + (columnAt g i + 1)

/-- Four cases according to whether the endpoints lie in the core. -/
def arcBit (g : RawGrid) (i j : ℕ) :=
  bif decide (i < 2*g.1+1) then
    (bif decide (j < 2*g.1+1) then decide (g.1 ≤ i) && decide (i < j)
     else decide (i = incoming g j))
  else
    (bif decide (j < 2*g.1+1) then decide (outgoing g i = j)
     else decide (setOfIndex g.1 i = setOfIndex g.1 j) &&
       (!decide (rowOfIndex g.1 i = rowOfIndex g.1 j) ||
         (!decide (side g.1 i = side g.1 j) && decide (entryAt g i = 0))))

private theorem no_loop (g : RawGrid) (i : ℕ) : arcBit g i i = false := by
  by_cases h : i < 2*g.1+1 <;> simp [arcBit,h]

def count (g : RawGrid) := 2*g.1 + 1 + 2*(g.2.1*g.1)

/-- The arc order fixes the positions of the private pairs in the target. -/
def build (x : Grid) : SixCycle.Instance where
  n := count x.raw
  edges := (List.finRange (count x.raw) ×ˢ List.finRange (count x.raw)).filter
    fun e => arcBit x.raw e.1.val e.2.val
  distinct := ((List.nodup_finRange _).product (List.nodup_finRange _)).filter _
  loopless := by
    rintro ⟨i,j⟩ h eq
    change i = j at eq
    subst j
    have bad : arcBit x.raw i.val i.val = true := (List.mem_filter.mp h).2
    rw [no_loop] at bad
    contradiction

theorem split_index {q : ℕ} (c : ℕ) (r : Fin q) :
    (c*q+r.val)/q = c ∧ (c*q+r.val)%q = r.val := by
  rw [Nat.add_comm (c*q),Nat.add_mul_div_right _ _ (Nat.zero_lt_of_lt r.isLt),
    Nat.div_eq_of_lt r.isLt,Nat.zero_add,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt r.isLt]
  exact ⟨rfl,rfl⟩

def core {q : ℕ} : Core q → ℕ
  | .inl r => r.val
  | .inr i => q+i.val

theorem core_lt {q : ℕ} (a : Core q) : core a < 2*q+1 := by
  cases a <;> simp only [core] <;> omega

theorem core_injective {q : ℕ} : Function.Injective (core (q := q)) := by
  rintro (r|i) (s|j) h <;> simp only [core] at h
  · exact congrArg Sum.inl (Fin.ext h)
  · omega
  · omega
  · exact congrArg Sum.inr (Fin.ext (Nat.add_left_cancel h))

private def serial {q m : ℕ} : Point q m → ℕ
  | .inl a => core a
  | .inr (c,r,b) => 2*q + 1 + 2*(c.val*q + r.val) + b.toNat

private theorem serial_injective {q m : ℕ} : Function.Injective (serial (q := q) (m := m)) := by
  rintro (a|⟨c,r,b⟩) (z|⟨d,s,t⟩) h <;> simp only [serial] at h
  · exact congrArg Sum.inl (core_injective h)
  · have := core_lt a
    omega
  · have := core_lt z
    omega
  · have := Bool.toNat_le b
    have := Bool.toNat_le t
    have e : c.val*q + r.val = d.val*q + s.val := by omega
    have f := split_index c.val r
    rw [e] at f
    have g := split_index d.val s
    have cd : c = d := Fin.ext (f.1.symm.trans g.1)
    have rs : r = s := Fin.ext (f.2.symm.trans g.2)
    have bits : b.toNat = t.toNat ↔ b = t := by cases b <;> cases t <;> decide
    have bt : b = t := bits.mp (by omega)
    rw [cd,rs,bt]

variable (x : Grid)

private def number (v : Point x.q x.m) : Fin x.build.n :=
  ⟨serial v,by
    change serial v < 2*x.q+1 + 2*(x.m*x.q)
    rcases v with a | ⟨c,r,b⟩
    · exact (core_lt a).trans_le (Nat.le_add_right _ _)
    · have h := Nat.mul_le_mul_right x.q (show c.val+1 ≤ x.m from c.isLt)
      rw [Nat.succ_mul] at h
      have := Bool.toNat_le b
      rw [serial]
      omega⟩

noncomputable def labels : Point x.q x.m ≃ Fin x.build.n :=
  Equiv.ofBijective (number x) (by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    refine ⟨fun _ _ h => serial_injective (congrArg Fin.val h),?_⟩
    rw [card_point,Fintype.card_fin]
    change 2*x.q+1 + x.m*(x.q*2) = 2*x.q+1 + 2*(x.m*x.q)
    ring)

theorem labels_row (r : Fin x.q) : (x.labels (.inl (.inl r))).val = r.val := rfl

theorem labels_mark (j : Fin (x.q+1)) : (x.labels (.inl (.inr j))).val = x.q + j.val := rfl

theorem labels_local (c : Fin x.m) (r : Fin x.q) (b : Bool) :
    (x.labels (.inr (c,r,b))).val = 2*x.q + 1 + 2*(c.val*x.q + r.val) + b.toNat := rfl

theorem block_local (c : Fin x.m) (r : Fin x.q) (b : Bool) :
    block x.q (x.labels (.inr (c,r,b))).val = c.val*x.q + r.val := by
  have := Bool.toNat_le b
  rw [block,labels_local]
  omega

theorem core_test (a : Core x.q) :
    decide ((x.labels (.inl a)).val < 2*x.raw.1+1) = true :=
  decide_eq_true (core_lt a)

theorem local_test (c : Fin x.m) (r : Fin x.q) (b : Bool) :
    decide ((x.labels (.inr (c,r,b))).val < 2*x.raw.1+1) = false := by
  rw [labels_local,show x.raw.1 = x.q from rfl]
  exact decide_eq_false (by omega)

theorem side_local (c : Fin x.m) (r : Fin x.q) (b : Bool) :
    side x.raw.1 (x.labels (.inr (c,r,b))).val = b.toNat := by
  have := Bool.toNat_le b
  rw [side,labels_local,show x.raw.1 = x.q from rfl]
  omega

theorem row_local (c : Fin x.m) (r : Fin x.q) (b : Bool) :
    rowOfIndex x.raw.1 (x.labels (.inr (c,r,b))).val = r.val := by
  rw [rowOfIndex,show x.raw.1 = x.q from rfl,block_local]
  exact (split_index c.val r).2

theorem set_local (c : Fin x.m) (r : Fin x.q) (b : Bool) :
    setOfIndex x.raw.1 (x.labels (.inr (c,r,b))).val = c.val := by
  rw [setOfIndex,show x.raw.1 = x.q from rfl,block_local]
  exact (split_index c.val r).1

private theorem entry_local (c : Fin x.m) (r : Fin x.q) (b : Bool) :
    entryAt x.raw (x.labels (.inr (c,r,b))).val = (x.cells c r).elim 0 (fun j => j.val+1) := by
  rw [entryAt,set_local,row_local,read_cell]

private theorem column_local (c : Fin x.m) (r : Fin x.q) (b : Bool) :
    columnAt x.raw (x.labels (.inr (c,r,b))).val = (column x.cells c r).val := by
  rw [columnAt,entryAt,set_local,row_local]
  exact x.read_column c r

private theorem start_local (c : Fin x.m) (r : Fin x.q) (b : Bool) :
    incoming x.raw (x.labels (.inr (c,r,b))).val = core (startAt x.cells c r b) := by
  rw [incoming,side_local,column_local,row_local]
  cases b <;> rfl

private theorem end_local (c : Fin x.m) (r : Fin x.q) (b : Bool) :
    outgoing x.raw (x.labels (.inr (c,r,b))).val = core (endAt x.cells c r b) := by
  rw [outgoing,side_local,column_local,row_local]
  cases b <;> rfl

private theorem digit_zero {q : ℕ} (o : Option (Fin q)) :
    o.elim 0 (fun j => j.val + 1) = 0 ↔ o = none := by
  cases o with
  | none => exact iff_of_true rfl rfl
  | some j => exact iff_of_false (Nat.succ_ne_zero j.val) (Option.some_ne_none j)

private theorem arc_test (a b : Point x.q x.m) :
    arcBit x.raw (x.labels a).val (x.labels b).val = true ↔ step x.cells a b := by
  rcases a with a | ⟨c,r,t⟩ <;> rcases b with b | ⟨d,s,u⟩
  · rw [arcBit,core_test,core_test,Bool.cond_true,Bool.cond_true,Bool.and_eq_true,
      decide_eq_true_eq,decide_eq_true_eq]
    change x.q ≤ core a ∧ core a < core b ↔ marked a b
    rcases a with r | i <;> rcases b with s | j
    · exact iff_of_false (fun h => (Nat.not_le_of_gt r.isLt) h.1) id
    · exact iff_of_false (fun h => (Nat.not_le_of_gt r.isLt) h.1) id
    · exact iff_of_false (fun h => (Nat.not_le_of_gt s.isLt) (h.1.trans h.2.le)) id
    · change (x.q ≤ x.q+i.val ∧ x.q+i.val < x.q+j.val) ↔ i.val < j.val
      rw [Nat.add_lt_add_iff_left,and_iff_right (Nat.le_add_right _ _)]
  · rw [arcBit,core_test,local_test,Bool.cond_true,Bool.cond_false,decide_eq_true_eq,start_local]
    change core a = core (startAt x.cells d s u) ↔ a = startAt x.cells d s u
    exact core_injective.eq_iff
  · rw [arcBit,local_test,core_test,Bool.cond_false,Bool.cond_true,decide_eq_true_eq,end_local]
    change core (endAt x.cells c r t) = core b ↔ endAt x.cells c r t = b
    exact core_injective.eq_iff
  · have bits : t.toNat = u.toNat ↔ t = u := by cases t <;> cases u <;> decide
    rw [arcBit,local_test,local_test,Bool.cond_false,Bool.cond_false]
    simp only [set_local,row_local,side_local,entry_local,Bool.and_eq_true,Bool.or_eq_true,
      Bool.not_eq_true',decide_eq_true_eq,decide_eq_false_iff_not,Fin.val_inj,bits,digit_zero,step]

/-- The filtered scan computes exactly the source digraph, in both directions. -/
theorem arc_iff (a b : Point x.q x.m) :
    (x.labels a,x.labels b) ∈ x.build.graph.arcs ↔ step x.cells a b := by
  change (x.labels a,x.labels b) ∈ x.build.edges.toFinset ↔ _
  rw [List.mem_toFinset]
  change (x.labels a,x.labels b) ∈ (List.finRange x.build.n ×ˢ List.finRange x.build.n).filter
    (fun e => arcBit x.raw e.1.val e.2.val) ↔ _
  rw [List.mem_filter,List.mem_product]
  exact ⟨fun h => (arc_test x a b).mp h.2,fun h =>
    ⟨⟨List.mem_finRange _,List.mem_finRange _⟩,(arc_test x a b).mpr h⟩⟩

end HasseJump.Thin.Grid
