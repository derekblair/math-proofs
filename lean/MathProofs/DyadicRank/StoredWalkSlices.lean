import MathProofs.DyadicRank.StoredWalkStampPack

/-! The directory permits random access even for consecutive empty
rows. Each stored segment runs in reverse order of last occurrence. -/
namespace DyadicRank.StoredWalk.Stamp
variable {n : Nat}

theorem offset_zero (N : Graph n) (xs : List (Fin n)) (d : Nat) :
    (offsets N xs d)[0]? = some d := by cases xs <;> rfl

theorem segment (N : Graph n) (xs pre : List (Fin n)) (i : Nat) (x : Fin n)
    (hx : xs[i]? = some x) :
    ∃ a b : List (Fin n),
      pre ++ xs.flatMap (fun z => (row N z).reverse) = a ++ ((row N x).reverse ++ b) ∧
      (offsets N xs pre.length)[i]? = some a.length ∧
      (offsets N xs pre.length)[i+1]? = some (a.length + (row N x).length) := by
  induction xs generalizing pre i with
  | nil => simp at hx
  | cons y ys ih =>
    cases i with
    | zero =>
      obtain rfl : y = x := Option.some.inj hx
      exact ⟨pre, ys.flatMap (fun z => (row N z).reverse), rfl, rfl, offset_zero ..⟩
    | succ i =>
      have h := ih (pre ++ (row N y).reverse) i hx
      simpa only [List.length_append, List.length_reverse, List.flatMap_cons,
        List.append_assoc, offsets, List.getElem?_cons_succ] using h

def boundary (s : State n) (i : Nat) := s.starts[i]?.getD 0
def degree (s : State n) (x : Fin n) := boundary s (x.val+1) - boundary s x.val

def recover (s : State n) (x : Fin n) :=
  (s.data.extract (boundary s x.val) (boundary s (x.val+1))).toList.reverse

theorem bounds (N : Graph n) (x : Fin n) :
    ∃ a b : List (Fin n),
      (compact N).data.toList = a ++ ((row N x).reverse ++ b) ∧
      (compact N).starts[x.val]? = some a.length ∧
      (compact N).starts[x.val+1]? = some (a.length + (row N x).length) := by
  have hx : (List.finRange n)[x.val]? = some x := by
    rw [List.getElem?_eq_getElem (by simp), List.getElem_finRange]
    rfl
  obtain ⟨a,b,hd,hl,hr⟩ := segment N _ [] _ _ hx
  obtain ⟨he,hs,_⟩ := compact_spec N
  refine ⟨a,b,he.trans hd,?_,?_⟩ <;> rw [← Array.getElem?_toList, hs] <;> assumption

theorem recover_eq (N : Graph n) : recover (compact N) = row N := by
  funext x
  obtain ⟨a,b,hd,hl,hr⟩ := bounds N x
  simp only [recover, boundary, hl, hr, Option.getD_some, Array.toList_extract, hd,
    List.extract_eq_take_drop, List.drop_left, Nat.add_sub_cancel_left]
  rw [List.take_left' (List.length_reverse), List.reverse_reverse]

theorem degree_eq (N : Graph n) (x : Fin n) :
    degree (compact N) x = (row N x).length := by
  obtain ⟨_,_,_,hl,hr⟩ := bounds N x
  simp [degree, boundary, hl, hr]

end DyadicRank.StoredWalk.Stamp
