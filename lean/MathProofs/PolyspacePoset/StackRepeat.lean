import MathProofs.PolyspacePoset.StackScan

/-! Shared code for the singleton and terminal rewrites. Copy
the domain twice and insert an empty selection before the base. -/
namespace PolyspacePoset.Store.Physical.Builder
open Machine Serial

def header : Strip → Prog
  | [] => skip
  | b::u => .seq (insertBit .left b) (header u)

theorem header_run (n : ℕ) (u v a : Strip) :
    Runs (header v) (stage n u ⟨a,[],[]⟩ 0) (stage n u ⟨a++v,[],[]⟩ 0) (v.length+1) := by
  induction v generalizing a with
  | nil => rw [List.append_nil]; exact skip_run _
  | cons b v ih =>
    have h := ih (a++[b])
    rw [List.append_assoc,List.singleton_append] at h
    rw [List.length_cons,show v.length+1+1 = 1+(v.length+1) by omega]
    exact Runs.seq (insert_run .left b) h

def discard : ℕ → Prog
  | 0 => skip
  | k+1 => .seq (bit .drop false) (discard k)

theorem discard_run (n : ℕ) (u v : Strip) :
    Runs (discard v.length) (start n (v++u)) (start n u) (v.length+1) := by
  induction v with
  | nil => exact skip_run _
  | cons b v ih =>
    rw [List.length_cons,show v.length+1+1 = 1+(v.length+1) by omega,List.cons_append]
    exact Runs.seq (bit_run .drop false b) ih

def twice := Prog.seq (domain .save) (.seq (delay false)
  (.seq (insertBit .left false) (.seq (rest .left) (send false))))

variable {n : ℕ} {p : Machine.Matrix n}

theorem twice_run (l : DomainList p) (a : ℕ) (h : Strip) :
    Runs twice (stage n (putDomain l ++ putNat a) ⟨h,[],[]⟩ 0)
      (blank n [] (sendSource (h++putDomain l++putDomain l++[false]++putNat a)))
      (2*h.length+12*(putDomain l).length+4*(putNat a).length+9) := by
  let w := putDomain l
  let v := h++w++w
  have f := domain_run .save n l (putNat a) ⟨h,[],[]⟩
  have g := delay_run (n := n) (a := h++w) (b := []) (u := putNat a) false w
  have i := insert_run (n := n) (t := ⟨v,[],[]⟩) (k := 0) (u := putNat a) .left false
  have j := rest_run .left n (putNat a) ⟨v++[false],[],[]⟩
  have r := Runs.seq f (Runs.seq g (Runs.seq i (Runs.seq j (send_one n (v++[false]++putNat a)))))
  apply r.more
  simp only [v,w,List.length_append,List.length_singleton]
  omega

def terminalMore := Prog.seq (discard 2) (.seq (header [true,true,true,false])
  (.seq (half .left) twice))

theorem terminal_more (c : Half p) (x : Point p) (xs : DomainList p) (a : ℕ) :
    let r := Request.terminal c (x::xs) a
    Runs terminalMore (start n (putTask r)) (blank n [] (raw (expand r))) (localCost (putTask r)) := by
  let u := putDomain (x::xs) ++ putNat a
  let h := [true,true,true,false]
  have i := discard_run n (putHalf c ++ u) [false,true]
  have j := header_run n (putHalf c ++ u) h []
  have k := copies_half .left c n u ⟨h,[],[]⟩
  have r := Runs.seq i (Runs.seq j (Runs.seq k (twice_run (x::xs) a (h++putHalf c))))
  simp only [u,h,List.cons_append,List.nil_append,List.append_assoc] at r
  simp only [localCost,expand,List.length_cons,Nat.succ_ne_zero,ite_false,raw,putTask,putFilter,
    List.cons_append,List.append_assoc,show putDomain ([] : DomainList p) = [false] from rfl]
  apply r.more
  simp only [List.length_append,List.length_cons,List.length_nil]
  omega

def coreOne := Prog.seq (discard 2) (.seq (header [true,true,false,false])
  (.seq (bit .left false) (.seq (unary .drop false) (.seq (domain .left) twice))))

theorem core_one (v : Bool) (k : ℕ) (x : Point p) (o : DomainList p) (a : ℕ) :
    let r := Request.core v (k+1) [x] o a
    Runs coreOne (start n (putTask r)) (blank n [] (raw (expand r))) (localCost (putTask r)) := by
  let u := putDomain o ++ putNat a
  let w := putDomain [x] ++ u
  let e := putNat (k+1) ++ w
  let h := [true,true,false,false]
  have f := discard_run n (v::e) [false,false]
  have g := header_run n (v::e) h []
  have i := bit_run (n := n) (k := 0) (t := ⟨h,[],[]⟩) (u := e) .left false v
  have j := copies_nat .drop (k+1) n w ⟨h++[v],[],[]⟩
  have l := domain_run .left n [x] u ⟨h++[v],[],[]⟩
  have r := Runs.seq f (Runs.seq g (Runs.seq i (Runs.seq j (Runs.seq l
    (twice_run o a (h++[v]++putDomain [x]))))))
  simp only [u,w,e,h,List.cons_append,List.nil_append,List.append_assoc] at r
  simp only [localCost,expand,List.length_cons,List.length_nil,ite_true,ite_false,Nat.succ_ne_zero,
    raw,putTask,putFilter,List.cons_append,List.nil_append,List.append_assoc,
    show putDomain ([] : DomainList p) = [false] from rfl]
  apply r.more
  simp only [List.length_append,List.length_cons,List.length_nil]
  omega

end PolyspacePoset.Store.Physical.Builder
