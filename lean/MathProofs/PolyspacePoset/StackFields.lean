import MathProofs.PolyspacePoset.StackRoute

/-! Streaming copies of single unary fields, counted label
lists and whole domains. The copying loop reads the delimiter
of the last field without inspecting the following word. -/
namespace PolyspacePoset.Store.Physical.Builder
open Machine Serial

variable {n : ℕ} {p : Machine.Matrix n}

def unary (d : Route) (c : Bool) : Prog :=
  .seq (.loop (high 0) (bit d c)) (bit d false)

theorem put_succ (j : ℕ) : putNat (j+1) = true :: putNat j := by
  simp [putNat,List.replicate_succ]

theorem ones_run (d : Route) (c : Bool) (n i : ℕ) (u : Strip) (t : Tray) (k : ℕ) :
    Runs (.loop (high 0) (bit d c)) (stage n (putNat i ++ u) t k)
      (stage n (false::u) (d.add t (dimension i)) (if c then k+i else k)) (2*i+1) := by
  induction i generalizing t k with
  | zero =>
    rw [show dimension 0 = [] from rfl,d.nil,Nat.add_zero,ite_self]
    exact Runs.exitLoop rfl
  | succ i ih =>
    rw [put_succ,List.cons_append,show 2*(i+1)+1 = 1+1+(2*i+1) by omega]
    have h := ih (d.add t [true]) (bump c k)
    rw [d.append,List.singleton_append,show true::dimension i = dimension (i+1) from
      (List.replicate_succ ..).symm] at h
    have e : (if c then bump c k+i else bump c k) = (if c then k+(i+1) else k) := by
      cases c <;> simp [bump]; omega
    rw [e] at h
    exact Runs.again rfl (bit_run d c true) h

theorem unary_run (d : Route) (c : Bool) (n i : ℕ) (u : Strip) (t : Tray) (k : ℕ) :
    Runs (unary d c) (stage n (putNat i ++ u) t k)
      (stage n u (d.add t (putNat i)) (if c then k+i else k)) (2*(putNat i).length) := by
  have h := Runs.seq (ones_run d c n i u t k) (bit_run d false false)
  rw [d.append,show dimension i ++ [false] = putNat i from rfl] at h
  exact h.more (by rw [nat_len]; omega)

def labelsLoop (d : Route) := Prog.loop (live 4) (.seq tick (unary d false))
def domain (d : Route) := Prog.seq (unary d true) (labelsLoop d)

theorem labels_run (d : Route) (m : ℕ) (l : DomainList p) (u : Strip) (t : Tray) :
    Runs (labelsLoop d) (stage m (labelFields l ++ u) t l.length)
      (stage m u (d.add t (labelFields l)) 0)
      (2*l.length+2*(labelFields l).length+1) := by
  induction l generalizing t with
  | nil =>
    rw [labelFields,d.nil]
    exact Runs.exitLoop rfl
  | cons x l ih =>
    rw [List.length_cons,labelFields,List.append_assoc,pointField]
    have w := unary_run d false m (x.index.val+1) (labelFields l ++ u) t l.length
    have r := ih (d.add t (putNat (x.index.val+1)))
    rw [d.append] at r
    have on : (live 4).eval (stage m (putNat (x.index.val+1) ++ (labelFields l ++ u))
        t (l.length+1)) = true := by
      change (dimension (l.length+1)).head?.isSome = true
      rw [dimension,List.replicate_succ]
      rfl
    apply (Runs.again on (Runs.seq tick_run w) r).more
    rw [List.length_append]
    omega

theorem domain_run (d : Route) (m : ℕ) (l : DomainList p) (u : Strip) (t : Tray) :
    Runs (domain d) (stage m (putDomain l ++ u) t 0)
      (stage m u (d.add t (putDomain l)) 0) (4*(putDomain l).length) := by
  have h := unary_run d true m l.length (labelFields l ++ u) t 0
  rw [ite_eq_left rfl,zero_add] at h
  have r := Runs.seq h (labels_run d m l u _)
  rw [d.append,← List.append_assoc] at r
  exact r.more (by rw [putDomain,List.length_append,nat_len]; omega)

def rest (d : Route) := Prog.loop (live 0) (bit d false)

theorem rest_run (d : Route) (n : ℕ) (u : Strip) (t : Tray) :
    Runs (rest d) (stage n u t 0) (stage n [] (d.add t u) 0) (2*u.length+1) := by
  induction u generalizing t with
  | nil => rw [d.nil]; exact Runs.exitLoop rfl
  | cons b u ih =>
    have h := ih (d.add t [b])
    rw [d.append,List.singleton_append] at h
    rw [List.length_cons,show 2*(u.length+1)+1 = 1+1+(2*u.length+1) by omega]
    exact Runs.again rfl (bit_run d false b) h

end PolyspacePoset.Store.Physical.Builder
