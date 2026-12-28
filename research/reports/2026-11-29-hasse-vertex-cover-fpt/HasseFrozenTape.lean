import HasseAffineProgress

/-! A concrete file has positive constant runs. On each working tape,
successive runs also have different bits. The source tape alone starts
with one run per bit. Inside an affine family we use only positivity
at the current row, with no condition on merging. -/
namespace HasseCounting.Stack.Replay.Batch.Frozen

def apart : List Bool → Prop
  | [] => True
  | b :: bs => bs.head? ≠ some b ∧ apart bs

def valid (fixed : Prop) (i : ℕ) (a : Span) : Prop :=
  0 < a.val i ∧ (fixed → a.slope = 0)

def Runs (fixed : Prop) (i : ℕ) (work : Prop) (t : Tape) : Prop :=
  (∀ x ∈ t, valid fixed i x.2) ∧ (fixed → work → apart (t.map Prod.fst))

variable {fixed work : Prop} {i m : ℕ} {a n : Span} {b : Bool} {t u : Tape}

theorem nil : Runs fixed i work [] := ⟨by simp,fun _ _ => trivial⟩

theorem cons_iff : Runs fixed i work ((b,a) :: t) ↔ valid fixed i a ∧
    (fixed → work → (t.map Prod.fst).head? ≠ some b) ∧ Runs fixed i work t := by
  constructor
  · intro h
    refine ⟨h.1 _ List.mem_cons_self,fun f w => (h.2 f w).1,
      fun x hx => h.1 x (List.mem_cons_of_mem _ hx),fun f w => (h.2 f w).2⟩
  · rintro ⟨head,sep,tail⟩
    refine ⟨?_,fun f w => ⟨sep f w,tail.2 f w⟩⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | mem
    · exact head
    · exact tail.1 _ mem

private theorem valid_add (hn : valid fixed i n) (ha : valid fixed i a) :
    valid fixed i (n.add a) := by
  have sum : (n.add a).val i = n.val i + a.val i := by unfold Span.val Span.add; ring
  refine ⟨by rw [sum]; exact add_pos hn.1 ha.1,?_⟩
  intro f
  simp only [Span.add,hn.2 f,ha.2 f,add_zero]

theorem pushed (hn : valid fixed i n) (ht : Runs fixed i work t) (m : ℕ) (b : Bool) :
    Runs fixed i work (push m n b t) := by
  cases t with
  | nil => exact cons_iff.mpr ⟨hn,by simp,ht⟩
  | cons x t =>
    obtain ⟨c,a⟩ := x
    obtain ⟨ha,sep,tail⟩ := cons_iff.mp ht
    rw [push]
    split
    · rename_i yes
      obtain ⟨rfl,_⟩ := yes
      exact cons_iff.mpr ⟨valid_add hn ha,sep,tail⟩
    · rename_i no
      refine cons_iff.mpr ⟨hn,?_,ht⟩
      intro f _ same
      have eq : c = b := Option.some.inj same
      apply no
      refine ⟨eq.symm,?_⟩
      have pos := ha.1
      simp only [Span.val,ha.2 f,mul_zero,add_zero] at pos
      simp [Span.positive,Span.val,ha.2 f,pos]

theorem pulled {o : Option Bool} (hn : valid fixed i n) (le : i ≤ m)
    (ht : Runs fixed i work t) (ok : pull m n t = some (o,u)) :
    Runs fixed i work u := by
  cases t with
  | nil => cases ok; exact nil
  | cons x t =>
    obtain ⟨c,a⟩ := x
    obtain ⟨ha,sep,tail⟩ := cons_iff.mp ht
    simp only [pull] at ok
    split at ok
    · cases ok; exact tail
    · split at ok
      · rename_i pos
        cases ok
        refine cons_iff.mpr ⟨⟨Span.pos pos le,?_⟩,sep,tail⟩
        intro f
        simp only [Span.sub,ha.2 f,hn.2 f,sub_zero]
      · contradiction

theorem popped (ht : Runs True 0 work t) : Runs True 0 work (popOne t).2 := by
  induction t with
  | nil => exact nil
  | cons x t ih =>
    obtain ⟨c,a⟩ := x
    obtain ⟨_,sep,tail⟩ := cons_iff.mp ht
    rw [popOne]
    cases a.size 0 with
    | zero => exact ih tail
    | succ n =>
      cases n with
      | zero => exact tail
      | succ n =>
        refine cons_iff.mpr ⟨⟨?_,fun _ => rfl⟩,sep,tail⟩
        change 0 < (Span.mk ((n : ℤ)+1) 0).val 0
        simp only [Span.val,mul_zero,add_zero]
        omega

private theorem block_bit {n : ℕ} (h : Runs True 0 work ((b,a) :: t))
    (eq : bitsAt 0 ((b,a) :: t) = unary n) : b = true := by
  have pos := (cons_iff.mp h).1.1
  have size : a.size 0 ≠ 0 := by unfold Span.size; omega
  have hit : b ∈ bitsAt 0 ((b,a) :: t) := by
    rw [bitsAt]
    exact List.mem_append.mpr (.inl (List.mem_replicate.mpr ⟨size,rfl⟩))
  rw [eq] at hit
  exact (List.mem_replicate.mp hit).2

/-- A working tape with unary contents is determined even before expansion. -/
theorem unary_runs {n : ℕ} (ht : Runs True 0 work t) (hw : work)
    (eq : bitsAt 0 t = unary n) :
    t = if n = 0 then [] else [(true,⟨(n : ℤ),0⟩)] := by
  cases t with
  | nil =>
    have len := congrArg List.length eq
    simp only [bitsAt,List.length_nil,unary,List.length_replicate] at len
    exact (ite_eq_left len.symm).symm
  | cons x t =>
    obtain ⟨b,a⟩ := x
    have head := block_bit ht eq
    subst b
    obtain ⟨ha,sep,tail⟩ := cons_iff.mp ht
    cases t with
    | nil =>
      have len := congrArg List.length eq
      simp only [bitsAt,List.append_nil,unary,List.length_replicate] at len
      have pos := ha.1
      have slope := ha.2 trivial
      have atZero : a.val 0 = a.base := by rw [Span.val,slope,mul_zero,add_zero]
      unfold Span.size at len
      rw [atZero] at len pos
      have base : a.base = (n : ℤ) := by omega
      rw [ite_eq_right (show n ≠ 0 by omega)]
      have shape : a = ⟨(n : ℤ),0⟩ := by
        obtain ⟨x,y⟩ := a
        change x = (n : ℤ) at base
        change y = 0 at slope
        rw [base,slope]
      rw [shape]
    | cons y t =>
      obtain ⟨c,d⟩ := y
      have pos := (cons_iff.mp tail).1.1
      have size : d.size 0 ≠ 0 := by unfold Span.size; omega
      have hit : c ∈ bitsAt 0 ((true,a) :: (c,d) :: t) := by
        rw [bitsAt,bitsAt]
        exact List.mem_append.mpr (.inr (List.mem_append.mpr
          (.inl (List.mem_replicate.mpr ⟨size,rfl⟩))))
      rw [eq] at hit
      have same : c = true := (List.mem_replicate.mp hit).2
      exact (sep trivial hw (congrArg some same)).elim

end HasseCounting.Stack.Replay.Batch.Frozen
