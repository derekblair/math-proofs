import URMRecompression

namespace URMForestLift
variable {E V W : Type} [LinearOrder W] (p : E → V × V)

def Acyclic (s : E → Prop) :=
  ∀ i, s i → ¬ Path p (fun e => s e ∧ e ≠ i) (p i).1 (p i).2

/-- A path using one additional edge either stays in its starting
component or ends in the other component touched by that edge. -/
theorem oneMore {s r : E → Prop} (i : E) (hr : ∀ e, r e → s e ∨ e = i)
    {x y} (h : Path p r x y) :
    Path p s x y ∨
    (Path p s x (p i).1 ∧ Path p s (p i).2 y) ∨
    (Path p s x (p i).2 ∧ Path p s (p i).1 y) := by
  induction h with
  | refl => exact .inl .refl
  | @tail z y _ step ih =>
    obtain ⟨e,he,ends⟩ := step
    rcases hr e he with a|rfl
    · have b : Path p s z y := .single ⟨e,a,ends⟩
      exact ih.imp (fun h => h.trans b)
        (Or.imp (And.imp_right fun h => h.trans b) (And.imp_right fun h => h.trans b))
    · rcases ends with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · rcases ih with h|⟨h,_⟩|⟨h,_⟩
        · exact .inr (.inl ⟨h,.refl⟩)
        · exact .inr (.inl ⟨h,.refl⟩)
        · exact .inl h
      · rcases ih with h|⟨h,_⟩|⟨h,_⟩
        · exact .inr (.inr ⟨h,.refl⟩)
        · exact .inl h
        · exact .inr (.inr ⟨h,.refl⟩)

theorem addBridge {s : E → Prop} (a : Acyclic p s) (i : E)
    (h : ¬ Path p s (p i).1 (p i).2) : Acyclic p (fun e => s e ∨ e = i) := by
  rintro j (hj|rfl) path
  · have mono : ∀ {x y}, Path p (fun e => s e ∧ e ≠ j) x y → Path p s x y :=
      fun {_ _} => transport id (fun e he => direct e he.1)
    have d := direct (p := p) j hj
    rcases oneMore p (s := fun e => s e ∧ e ≠ j) i
        (fun e he => he.1.imp_left fun b => ⟨b,he.2⟩) path with b|⟨b,c⟩|⟨b,c⟩
    · exact a j hj b
    · exact h (((reversePath (mono b)).trans d).trans (reversePath (mono c)))
    · exact h (((mono c).trans (reversePath d)).trans (mono b))
  · exact h (transport id (fun e he => direct e (he.1.resolve_right he.2)) path)

open Classical in
noncomputable def scan (s : E → Prop) : List E → E → Prop
  | [] => s
  | i :: l => scan (if Path p s (p i).1 (p i).2 then s else fun e => s e ∨ e = i) l

variable (w : E → W)
theorem scan_spec (l : List E) (s : E → Prop) (a : Acyclic p s)
    (sorted : l.Pairwise fun i j => w j ≤ w i)
    (before : ∀ i ∈ l, ∀ j, s j → w i ≤ w j) :
    Acyclic p (scan p s l) ∧ (∀ j, s j → scan p s l j) ∧
    ∀ i ∈ l, Path p (fun e => scan p s l e ∧ w i ≤ w e) (p i).1 (p i).2 := by
  classical
  induction l generalizing s with
  | nil => exact ⟨a,fun _ h => h,by simp⟩
  | cons i l ih =>
    obtain ⟨first,rest⟩ := List.pairwise_cons.mp sorted
    let r := if Path p s (p i).1 (p i).2 then s else fun e => s e ∨ e = i
    have ar : Acyclic p r := by
      unfold r
      split
      · exact a
      · exact addBridge p a i (by assumption)
    have sub : ∀ j, s j → r j := by
      intro j hj
      unfold r
      split
      · exact hj
      · exact .inl hj
    have br : ∀ k ∈ l, ∀ j, r j → w k ≤ w j := by
      intro k hk j hj
      have b := before k (List.mem_cons_of_mem i hk) j
      unfold r at hj
      split at hj
      · exact b hj
      · rcases hj with h|rfl
        · exact b h
        · exact first k hk
    obtain ⟨ac,keep,span⟩ := ih r ar rest br
    rw [scan]
    refine ⟨ac,fun j hj => keep j (sub j hj),?_⟩
    intro k hk
    rcases List.mem_cons.mp hk with rfl|h
    · by_cases path : Path p s (p k).1 (p k).2
      · exact transport id (fun j hj => direct j
          ⟨keep j (sub j hj),before k (by simp) j hj⟩) path
      · exact direct k ⟨keep k (by simp [r,path]),le_rfl⟩
    · exact span k h

theorem kruskal (l : List E) (allEdges : ∀ i, i ∈ l)
    (sorted : l.Pairwise fun i j => w j ≤ w i) :
    Greedy p w (scan p (fun _ => False) l) := by
  obtain ⟨a,_,h⟩ := scan_spec p w l (fun _ => False) (by simp [Acyclic]) sorted (by simp)
  exact ⟨a,fun i => h i (allEdges i)⟩

end URMForestLift
#print axioms URMForestLift.oneMore
#print axioms URMForestLift.addBridge
#print axioms URMForestLift.scan_spec
#print axioms URMForestLift.kruskal
