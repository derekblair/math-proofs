import MathProofs.PolyspacePoset.Resume

/-! The include/exclude iterator only builds two delayed calls.
Reassociation preserves the exact report, including the highest read. -/
namespace PolyspacePoset.Store
open Machine Serial

variable {n a d : ℕ} {p : Machine.Matrix n}

theorem productive_switch (i : ℕ) (e : Formula) (u v : Code) :
    Productive (dispatch i e u v) := productive_right _ (productive_branch _ _ _)

theorem productive_file (q o : DomainList p) (g : Index p → Segment) (b : ℕ) :
    Productive (boardWrite q o g b) := by
  unfold boardWrite fileCode cat
  cases points q o with
  | nil =>
    apply productive_right
    have u : 0 < (width n+1)*stride n (keySize n) -
        ([] : List (Index p)).length * stride n (keySize n) := by
      simp only [List.length_nil,zero_mul,Nat.sub_zero,stride]
      positivity
    obtain ⟨k,e⟩ := Nat.exists_eq_succ_of_ne_zero u.ne'
    unfold writeBits putBits
    rw [e,List.replicate_succ,List.map_cons,emitList]
    exact productive_left (productive_set _ _) _
  | cons z l =>
    rw [writeRows]
    exact productive_left (productive_left (productive_left
      (productive_left (productive_set _ _) _) _) _) _

theorem choices_stream (c : Filter p) (out : DomainList p → Code)
    (finish : ∀ l : DomainList p, l.length ≤ n →
      Simulates expand d (c.finish l a) (out l) ∧ Productive (out l))
    (xs l : DomainList p) (size : l.length+xs.length ≤ n) :
    Simulates expand (d+xs.length+1) (.ask (.pick c xs l a))
      (chooseList (a+c.offset) c.wire xs (fun ys => out (l++ys))) := by
  induction xs generalizing l with
  | nil =>
    simp only [chooseList,List.append_nil,List.length_nil,Nat.add_zero] at size ⊢
    exact charge (finish l size).1 (finish l size).2
  | cons x xs ih =>
    rw [List.length_cons] at size ⊢
    rw [← Nat.add_assoc d,chooseList]
    apply charge _ (productive_switch _ _ _ _)
    rw [expand]
    refine Simulates.switched _ _ ?_ (ih l (by omega))
    simpa only [List.append_assoc,List.singleton_append] using ih (l++[x]) (by simp; omega)

def balanced (g : DomainList p → Code) : DomainList p → DomainList p → Code
  | [],l => g l
  | x::xs,l => .seq (balanced g xs l) (balanced g xs (x::l))

theorem equivalent_scan (g : DomainList p → Code) (xs l : DomainList p) (z : Code) (m : Memory) :
    run (.seq z (balanced g xs l)) m =
      run (Serial.visit (fun t b => Code.seq b (g t)) xs l z) m := by
  induction xs generalizing l z with
  | nil => rfl
  | cons x xs ih =>
    rw [balanced,Serial.visit,← ih]
    simp only [run,← ih,Nat.add_assoc,max_assoc]

theorem scan_stream (c : ScanKind p) (out : DomainList p → Code)
    (probe : ∀ l : DomainList p, l.length ≤ n →
      Simulates expand d (c.probe l a) (out l) ∧ Productive (out l))
    (xs l : DomainList p) (size : l.length+xs.length ≤ n) :
    Simulates expand (d+xs.length+1) (.ask (.scan c xs l a)) (balanced out xs l) ∧
      Productive (balanced out xs l) := by
  induction xs generalizing l with
  | nil =>
    simp only [balanced,List.length_nil,Nat.add_zero] at size ⊢
    exact ⟨charge (probe l size).1 (probe l size).2,(probe l size).2⟩
  | cons x xs ih =>
    rw [List.length_cons] at size ⊢
    rw [← Nat.add_assoc d,balanced]
    obtain ⟨u,v⟩ := ih l (by omega)
    have pos := productive_left v (balanced out xs (x::l))
    exact ⟨charge (u.seq (ih (x::l) (by rw [List.length_cons]; omega)).1) pos,pos⟩

theorem open_stream (c : ScanKind p) (out : DomainList p → Code)
    (probe : ∀ l : DomainList p, l.length ≤ n →
      Simulates expand d (c.probe l a) (out l) ∧ Productive (out l))
    (q : DomainList p) (z : Code) :
    Simulates expand (d+n+1) (openScan c q a z) (enumerateCode q z out) ∧
    Productive (enumerateCode q z out) := by
  let ys := (numbered p).filter (contains (labels p) q)
  have s : ys.length ≤ n := (List.length_filter_le ..).trans (by simp [numbered])
  obtain ⟨h,pos⟩ := scan_stream c out probe ys [] (by simpa using s)
  refine ⟨((block_ok z).seq (h.more (by omega))).change (equivalent_scan _ _ _ _),?_⟩
  intro m
  rw [enumerateCode,← equivalent_scan]
  exact productive_right _ pos m

end PolyspacePoset.Store
