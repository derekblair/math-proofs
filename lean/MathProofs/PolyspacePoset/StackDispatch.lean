import MathProofs.PolyspacePoset.StackSelect

/-! The same fixed program covers either kind of scan,
both terminal orientations on nonempty domains, empty left
terminals and all singleton splits at positive recursion depth. -/
namespace PolyspacePoset.Store.Physical.Builder
open Machine Serial

variable {n t : ℕ} {s : Machine.Matrix n} {p : Prog}

theorem terminal_select (h : Half s) (l : DomainList s) (a : ℕ)
    (rest : covered (.terminal h l a) = false → Completes p (.terminal h l a) t) :
    Completes (onTerminal p) (.terminal h l a) (allowance (.terminal h l a) t) := by
  have c := (two_bits false true).cat (copies_half .left h)
  have e : putTask (.terminal h l a) = ([false,true]++putHalf h)++(putDomain l++putNat a) := by
    simp [putTask]
  unfold Completes allowance onTerminal
  cases l with
  | cons x xs =>
    rw [putDomain,List.length_cons,put_succ,List.cons_append,List.cons_append] at e
    refine Runs.more (inspect_run c true e (terminal_more h x xs a)) ?_
    omega
  | nil =>
    rw [show putDomain ([] : DomainList s) = [false] from rfl,List.singleton_append] at e
    cases h with
    | left j l =>
      refine Runs.more (inspect_run c false e (inspect_run (two_bits false true) false
        (v := (putNat j++putDomain l)++false::putNat a)
        (by rw [e,List.append_assoc]; rfl) (left_end j l a))) ?_
      omega
    | right j x i =>
      refine Runs.more (inspect_run c false e (inspect_run (two_bits false true) true
        (v := (putNat j++pointField x++putNat i)++false::putNat a)
        (by rw [e,List.append_assoc]; rfl) (rest rfl))) ?_
      omega

theorem scan_select (c : ScanKind s) (xs l : DomainList s) (a : ℕ)
    (rest : covered (.scan c xs l a) = false → Completes p (.scan c xs l a) t) :
    Completes (onScan p) (.scan c xs l a) (allowance (.scan c xs l a) t) := by
  have e : putTask (.scan c xs l a) = (true::false::putKind c)++
      (putDomain xs++(putDomain l++putNat a)) := by simp [putTask]
  unfold Completes allowance onScan
  cases xs with
  | cons x xs =>
    rw [putDomain,List.length_cons,put_succ,List.cons_append,List.cons_append] at e
    refine Runs.more (inspect_run (scan_copy .left c) true e (scan_more c x xs l a)) ?_
    omega
  | nil =>
    rw [show putDomain ([] : DomainList s) = [false] from rfl,List.singleton_append] at e
    refine Runs.more (inspect_run (scan_copy .left c) false e (rest rfl)) ?_
    omega

theorem dispatch_run (r : Request s)
    (rest : covered r = false → Completes p r t) :
    Completes (dispatch p) r (1+(fee (putTask r)+allowance r t)) := by
  unfold Completes dispatch
  cases r with
  | core v k q o a =>
    exact split_run _ _ _ _ false false ([v]++putNat k++putDomain q++putDomain o++putNat a)
      rfl (core_select v k q o a rest)
  | terminal h l a =>
    exact split_run _ _ _ _ false true (putHalf h++putDomain l++putNat a)
      rfl (terminal_select h l a rest)
  | scan c xs l a =>
    exact split_run _ _ _ _ true false (putKind c++putDomain xs++putDomain l++putNat a)
      rfl (scan_select c xs l a rest)
  | pick f xs l a =>
    exact split_run _ _ _ _ true true (putFilter f++putDomain xs++putDomain l++putNat a)
      rfl ((show Runs p _ _ t from rest rfl).more (by unfold allowance; omega))

end PolyspacePoset.Store.Physical.Builder
