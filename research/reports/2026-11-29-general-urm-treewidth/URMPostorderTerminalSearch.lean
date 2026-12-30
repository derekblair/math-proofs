import URMPostorderTerminalSplit
import URMPostorderVertexCut

/-!
Search for a balanced separator without enumerating vertex subsets.
A mark chooses the terminal part of the deletion and colors the other
terminals. Run the vertex cut on the induced graph of the survivors.
-/
namespace URMSeparator.TerminalSearch

private def deleted (U : List Nat) (m : Mark) := U.filter fun x => (m x).isNone

private def side (W : List Nat) (m : Mark) (b : Bool) :=
  W.filter fun x => decide (m x = some b)

private def without (U D : List Nat) := U.filter fun x => decide (x ∉ D)

private def trial (adj : Nat → Nat → Bool) (U W : List Nat) (k : Nat) (m : Mark) :
    Option (List Nat × (Nat → Bool)) :=
  let Z := deleted U m
  let A := side W m true
  let C := side W m false
  if Z.length ≤ k ∧ A.length ≤ 2*k ∧ C.length ≤ 2*k then
    match VertexCut.search adj (without U Z) A C (k-Z.length) with
    | none => none
    | some (extra,p) => some (Z ++ extra,p)
  else none

/-- Number of assignments tested and the first successful separator.
Nonterminals start with a non-deletion mark and are never reassigned. -/
def run (adj : Nat → Nat → Bool) (U W : List Nat) (k : Nat) :=
  walk (trial adj U W k) W (fun _ => some true)

def search (adj : Nat → Nat → Bool) (U W : List Nat) (k : Nat) :=
  (run adj U W k).2

theorem trials (adj : Nat → Nat → Bool) (U W : List Nat) (k : Nat) :
    (run adj U W k).1 ≤ 3^W.length := walk_bound _ _ _

variable {adj : Nat → Nat → Bool} {U W D Z E : List Nat} {k x : Nat}
  {m : Mark} {p : Nat → Bool} {b : Bool}

private theorem del_mem : x ∈ deleted U m ↔ x ∈ U ∧ m x = none := by
  simp [deleted]

private theorem side_mem : x ∈ side W m b ↔ x ∈ W ∧ m x = some b := by
  simp [side]

private theorem rest_mem : x ∈ without U Z ↔ x ∈ U ∧ x ∉ Z := by
  simp [without]

private theorem side_sub (hw : W ⊆ U) : side W m b ⊆ without U (deleted U m) := by
  intro v h
  obtain ⟨hv,e⟩ := side_mem.mp h
  exact rest_mem.mpr ⟨hw hv, by simp [del_mem,e]⟩

private theorem join_nodup (hz : Z.Nodup) (he : E.Nodup) (sub : E ⊆ without U Z) :
    (Z ++ E).Nodup := by
  refine List.nodup_append.mpr ⟨hz,he,?_⟩
  intro x hx y hy eq
  exact (rest_mem.mp (sub hy)).2 (eq ▸ hx)

private theorem recover (hw : W ⊆ U)
    (v : VertexCut.Valid adj (without U (deleted U m)) (side W m true)
      (side W m false) (k-(deleted U m).length) E p) (b : Bool) :
    (W.filter fun x => decide (x ∉ deleted U m ++ E) && (p x == b)) = side W m b := by
  apply List.filter_congr
  intro x hx
  have hu := hw hx
  cases h : m x with
  | none => simp [del_mem,hu,h]
  | some c =>
    have good : x ∉ E ∧ p x = c := by
      cases c
      · exact v.right x (side_mem.mpr ⟨hx,h⟩)
      · exact v.left x (side_mem.mpr ⟨hx,h⟩)
    simp [del_mem,h,good.1,good.2]
    cases c <;> cases b <;> rfl

theorem found (hu : U.Nodup) (hw : W ⊆ U) (h : search adj U W k = some (D,p)) :
    Valid adj U W k D p := by
  obtain ⟨m,hm⟩ := walk_found h
  unfold trial at hm
  dsimp only at hm
  split at hm
  · rename_i limits
    split at hm
    · contradiction
    · rename_i extra color eq
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj hm)
      have v := VertexCut.found (hu.sublist List.filter_sublist) (side_sub hw) (side_sub hw) eq
      refine ⟨join_nodup (hu.sublist List.filter_sublist) v.nodup v.sub, ?_, ?_, ?_, ?_⟩
      · intro x hx
        obtain a|a := List.mem_append.mp hx
        · exact (del_mem.mp a).1
        · exact (rest_mem.mp (v.sub a)).1
      · have he := v.size
        rw [List.length_append]
        omega
      · intro b
        rw [recover hw v]
        cases b
        · exact limits.2.2
        · exact limits.2.1
      · intro x hx y hy e nx ny
        simp only [List.mem_append, not_or] at nx ny
        exact v.agree x (rest_mem.mpr ⟨hx,nx.1⟩) y (rest_mem.mpr ⟨hy,ny.1⟩) e nx.2 ny.2
  · contradiction

/-- Extend the two-color witness to a mark. The call for this mark
can use the nonterminal part of D as a feasible vertex cut. -/
theorem failed (hu : U.Nodup) (_hw : W ⊆ U) (h : search adj U W k = none)
    (v : Valid adj U W k D p) : False := by
  let m : Mark := fun x => if x ∈ W then (if x ∈ D then none else some (p x)) else some true
  let Z := deleted U m
  let extra := without D Z
  have hm := walk_failed h m (by intro x hx; simp [m,hx])
  have sub : Z ⊆ D := by
    intro x hx
    apply Classical.byContradiction
    intro hd
    have := (del_mem.mp hx).2
    simp [m,hd] at this
    split at this <;> contradiction
  have extSub : extra ⊆ without U Z := by
    intro x hx
    obtain ⟨a,b⟩ := rest_mem.mp hx
    exact rest_mem.mpr ⟨v.sub a,b⟩
  have nd : extra.Nodup := v.nodup.sublist List.filter_sublist
  have size : Z.length + extra.length ≤ k := by
    rw [← List.length_append]
    refine Nat.le_trans ((join_nodup (hu.sublist List.filter_sublist) nd extSub).length_le_of_subset ?_) v.size
    intro x hx
    obtain a|a := List.mem_append.mp hx
    · exact sub a
    · exact (rest_mem.mp a).1
  have counts (b : Bool) : (side W m b).length ≤ 2*k := by
    have eq : side W m b = W.filter fun x => decide (x ∉ D) && (p x == b) := by
      apply List.filter_congr
      intro x hx
      by_cases hd : x ∈ D
      · simp [m,hx,hd]
      · simp [m,hx,hd]
        cases p x <;> cases b <;> rfl
    rw [eq]
    exact v.balance b
  have good (b : Bool) (x : Nat) (hx : x ∈ side W m b) : x ∉ extra ∧ p x = b := by
    obtain ⟨w,e⟩ := side_mem.mp hx
    have hd : x ∉ D := by intro a; simp [m,w,a] at e
    exact ⟨fun a => hd (rest_mem.mp a).1, by simpa [m,w,hd] using e⟩
  have valid : VertexCut.Valid adj (without U Z) (side W m true) (side W m false)
      (k-Z.length) extra p := by
    refine ⟨nd, extSub, by omega, good true, good false, ?_⟩
    intro x hx y hy e nx ny
    obtain ⟨a,b⟩ := rest_mem.mp hx
    obtain ⟨c,d⟩ := rest_mem.mp hy
    exact v.agree x a y c e (fun h => nx (rest_mem.mpr ⟨h,b⟩)) (fun h => ny (rest_mem.mpr ⟨h,d⟩))
  have small : Z.length ≤ k := by omega
  simp only [trial, show (deleted U m).length ≤ k from small, counts, and_self, ↓reduceIte] at hm
  apply VertexCut.failed (hu.sublist List.filter_sublist) _ valid
  split at hm
  · assumption
  · contradiction

end URMSeparator.TerminalSearch

#print axioms URMSeparator.TerminalSearch.trials
#print axioms URMSeparator.TerminalSearch.found
#print axioms URMSeparator.TerminalSearch.failed
