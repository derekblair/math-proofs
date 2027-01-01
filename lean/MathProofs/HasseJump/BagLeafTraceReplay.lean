import MathProofs.HasseJump.BagLeafJournalTime
import MathProofs.HasseJump.BagLeafTraceSize

/-! # Backtracking the numbered journal

A stack of identifiers suffices. Visit the right child first and
prepend each instruction, so the final tape is left-first postorder.
A terminal writes a record even though its list of children is empty.
-/

namespace HasseJump.Frontier.Detour.Leaf.Port.Discovery.Numbered.Trace
open Finset

abbrev Tape := List (ℕ × ℕ)
abbrev State := List ℕ × Tape

def nextIds (J : List Entry) (i : ℕ) :=
  ((J.filter fun e => decide (e.1 = i)).getD 0 (0,[])).2

def tick (J : List Entry) (s : State) : State :=
  if s.1.length = 0 then s else
    let i := s.1.getD 0 0
    let ks := nextIds J i
    (ks.reverse ++ s.1.tail,(i,ks.length) :: s.2)

def drive (J : List Entry) (i d : ℕ) : State := (tick J)^[d] ([i],[])

def backtrack (T : Table) (i : ℕ) := drive (journal T).flatten i T.length

variable {α : Type} {tag : α → ℕ}

def write (tag : α → ℕ) : Tree α → Tape
  | .tip v => [(tag v,0)]
  | .one v l => write tag l ++ [(tag v,1)]
  | .two v l r => write tag l ++ write tag r ++ [(tag v,2)]

theorem tick_cons (J : List Entry) (i : ℕ) (rest : List ℕ) (out : Tape) :
    tick J (i :: rest,out) =
      ((nextIds J i).reverse ++ rest,(i,(nextIds J i).length) :: out) := by
  simp [tick]

theorem idle (J : List Entry) (d : ℕ) (out : Tape) :
    (tick J)^[d] ([],out) = ([],out) := by
  induction d with
  | zero => rfl
  | succ d ih => rw [Function.iterate_succ_apply',ih]; rfl

variable [DecidableEq α] {R : System α} {vs : List α} {v : α}
  {d : ℕ} {ks : List ℕ}

theorem nextIds_eq (inj : ∀ x ∈ vs, ∀ y, tag x = tag y → x = y)
    (pool : vs.toFinset = R.pool)
    (hit : (tag v,ks) ∈ (journal (encode R tag vs)).flatten) :
    nextIds (journal (encode R tag vs)).flatten (tag v) = ks := by
  let J := (journal (encode R tag vs)).flatten
  let p := fun e : Entry => decide (e.1 = tag v)
  have mem : (tag v,ks) ∈ J.filter p := List.mem_filter.mpr ⟨hit,decide_eq_true rfl⟩
  change ((J.filter p).getD 0 (0,[])).2 = ks
  cases h : J.filter p with
  | nil => rw [h] at mem; cases mem
  | cons e es =>
    have a : e ∈ J.filter p := by rw [h]; exact List.mem_cons_self
    obtain ⟨m,eq⟩ := List.mem_filter.mp a
    have tagEq : e.1 = tag v := of_decide_eq_true eq
    have same : (tag v,e.2) ∈ J := by rw [← tagEq]; exact m
    exact journal_unique inj pool same hit

theorem walk (inj : ∀ x ∈ vs, ∀ y, tag x = tag y → x = y)
    (pool : vs.toFinset = R.pool) (le : d ≤ vs.length)
    (key : v ∈ (run R d).keys) (rest : List ℕ) (out : Tape) :
    let w := write tag ((run R d).read v)
    (tick (journal (encode R tag vs)).flatten)^[w.length] (tag v :: rest,out) =
      (rest,w ++ out) := by
  induction d generalizing v rest out with
  | zero => exact (notMem_empty _ key).elim
  | succ d ih =>
    let I := run R d
    let J := (journal (encode R tag vs)).flatten
    have prev := Nat.le_of_succ_le le
    change v ∈ I.keys ∪ add R I.keys at key
    have eq : (run R (d+1)).read v = if v ∈ I.keys then I.read v
        else ((pick R I.keys v).getD .stop).assemble I.read v := rfl
    rw [eq]
    split
    · exact ih prev ‹v ∈ I.keys› rest out
    rename_i miss
    obtain ⟨m,h⟩ := mem_filter.mp ((mem_union.mp key).resolve_left miss)
    cases e : pick R I.keys v with
    | none => simp [e] at h
    | some k =>
      have en : k.enabled I.keys = true := List.find?_some e
      have mem : v ∈ vs := List.mem_toFinset.mp (pool.symm ▸ m)
      have lookup : nextIds J (tag v) = children tag k :=
        nextIds_eq inj pool ((journal_iff inj pool).mpr ⟨d,le,mem,miss,k,e,rfl⟩)
      cases k with
      | stop =>
        change tick J (tag v :: rest,out) = (rest,(tag v,0) :: out)
        rw [tick_cons,lookup]
        rfl
      | one x =>
        have hit : x ∈ I.keys := of_decide_eq_true en
        let l := write tag (I.read x)
        have step : tick J (tag v :: rest,out) = (tag x :: rest,(tag v,1) :: out) := by
          rw [tick_cons,lookup]
          rfl
        change (tick J)^[(l ++ [(tag v,1)]).length] (tag v :: rest,out) =
          (rest,(l ++ [(tag v,1)]) ++ out)
        rw [List.length_append,List.length_singleton,Function.iterate_succ_apply,step,
          List.append_assoc,List.singleton_append]
        exact ih prev hit _ _
      | two x y =>
        obtain ⟨a,b⟩ : x ∈ I.keys ∧ y ∈ I.keys := of_decide_eq_true en
        let l := write tag (I.read x)
        let r := write tag (I.read y)
        have step : tick J (tag v :: rest,out) = (tag y :: tag x :: rest,(tag v,2) :: out) := by
          rw [tick_cons,lookup]
          rfl
        have right : (tick J)^[r.length] (tag y :: tag x :: rest,(tag v,2) :: out) =
            (tag x :: rest,r ++ ((tag v,2) :: out)) := ih prev b _ _
        change (tick J)^[(l ++ r ++ [(tag v,2)]).length] (tag v :: rest,out) =
          (rest,(l ++ r ++ [(tag v,2)]) ++ out)
        rw [List.length_append,List.length_append,List.length_singleton,
          Function.iterate_succ_apply,step,Function.iterate_add_apply,right]
        simp only [List.append_assoc,List.singleton_append]
        exact ih prev a _ _

open Interior
variable {n : ℕ} {c : Config n} {L : List (Cell n)} {u : Cell n}

theorem write_length (tag : Cell n → ℕ) (t : Tree (Cell n)) :
    (write tag t).length = positions t := by
  induction t <;> simp [write,positions,Nat.add_assoc, *]

theorem backtrack_eq (key : u ∈ (scan c L).keys) :
    backtrack (compile c L) (L.idxOf u) =
      ([],write (fun x => L.idxOf x) ((scan c L).read u)) := by
  let tag := fun x => L.idxOf x
  let J := (journal (compile c L)).flatten
  let w := write tag ((scan c L).read u)
  have h : (tick J)^[w.length] ([tag u],[]) = ([],w ++ []) :=
    walk (R := system c L) (vs := L) (tag := tag) (d := L.toFinset.card)
      (fun _ m _ => (List.idxOf_inj m).mp) rfl (List.toFinset_card_le L) key [] []
  have limit : w.length ≤ (compile c L).length := by
    rw [compile,encode,List.length_map]
    exact (write_length tag _).le.trans ((positions_pool key).trans (List.toFinset_card_le L))
  change (tick J)^[(compile c L).length] ([tag u],[]) = ([],w)
  rw [← Nat.sub_add_cancel limit,Function.iterate_add_apply,h,List.append_nil,idle]

end HasseJump.Frontier.Detour.Leaf.Port.Discovery.Numbered.Trace
