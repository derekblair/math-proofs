import MathProofs.HasseJump.BagDetourSearchPathCuts
import MathProofs.HasseJump.BagDetourCenterPaths
import MathProofs.HasseJump.BagDetourLink

/-! # Searching every terminal pair of a prefix

Keep the original names, isolating the vertices outside U. Any
retained cut has two full components in the prefix. Conversely, the
geometric hypotheses on full components suffice for coverage. For the
empty separator no geometry is needed.
-/

namespace HasseJump.Frontier.Detour
open Finset

variable {n : ℕ}

def Minimal (G : Fin n → Fin n → Bool) (U S : Area n) : Prop :=
  S ⊆ U ∧ ∃ a ∈ U \ S, ∃ b ∈ U \ S, a ≠ b ∧ ¬ Link G (U \ S) a b ∧
    ∀ x ∈ S, Link G (U \ S) a x ∧ Link G (U \ S) b x

def induced (G : Fin n → Fin n → Bool) (U : Area n) (a b : Fin n) :=
  decide (a ∈ U ∧ b ∈ U ∧ G a b = true)

def sideOf (G : Fin n → Fin n → Bool) (U S : Area n) (a : Fin n) :=
  (U \ S).filter fun v => v = a ∨ linkBit G (U \ S) a v = true

def FullSides (G : Fin n → Fin n → Bool) (U S : Area n) (h : ℕ) : Prop :=
  S.Nonempty → ∀ a ∈ U \ S, (∀ x ∈ S, Link G (U \ S) a x) →
    Side (induced G U) (sideOf G U S a) S h

def cuts (G : Fin n → Fin n → Bool) (U : Area n) (k h : ℕ) : Finset (Area n) :=
  U.biUnion fun a => (U.erase a).biUnion fun b =>
    separators (induced G U) a b k (2*h-1)

theorem card_cuts (G : Fin n → Fin n → Bool) (U : Area n) (k h : ℕ) :
    (cuts G U k h).card ≤ n^2 * (max 1 (2*h-1))^k := by
  let c := (max 1 (2*h-1))^k
  have bound (W : Area n) : W.card ≤ n := by
    simpa only [Fintype.card_fin] using card_le_univ W
  unfold cuts
  refine (card_biUnion_le_card_mul _ _ (n*c) ?_).trans ?_
  · intro a _
    exact (card_biUnion_le_card_mul _ _ c (fun b _ =>
      card_separators (induced G U) a b k (2*h-1))).trans (Nat.mul_le_mul_right c (bound _))
  · rw [pow_two,mul_assoc]
    exact Nat.mul_le_mul_right _ (bound _)

variable {G : Fin n → Fin n → Bool} {U S : Area n} {a b x y : Fin n}
  {k h : ℕ} {l : List (Fin n)}

theorem induced_iff :
    induced G U a b = true ↔ a ∈ U ∧ b ∈ U ∧ G a b = true := by
  simp [induced]

theorem induced_sym (sym : ∀ u v, G u v = G v u) (a b : Fin n) :
    induced G U a b = induced G U b a := by
  apply Bool.eq_iff_iff.mpr
  rw [induced_iff,induced_iff,sym a b]
  exact ⟨fun p => ⟨p.2.1,p.1,p.2.2⟩,fun p => ⟨p.2.1,p.1,p.2.2⟩⟩

theorem mem_sideOf :
    x ∈ sideOf G U S a ↔ x ∈ U \ S ∧ (x = a ∨ Link G (U \ S) a x) := by
  rw [sideOf,mem_filter,linkBit_iff]

private theorem in_prefix (p : Route (induced G U) b a l) :
    Route G b a l ∧ ∀ z ∈ l, z ∈ U := by
  induction p with
  | edge e => exact ⟨.edge (induced_iff.mp e).2.2,by simp⟩
  | step e _ ih =>
    obtain ⟨_,mx,edge⟩ := induced_iff.mp e
    exact ⟨.step edge ih.1,List.forall_mem_cons.mpr ⟨mx,ih.2⟩⟩

private theorem restrict_route (p : Route G b a l) (ma : a ∈ U) (mb : b ∈ U)
    (inside : ∀ z ∈ l, z ∈ U) : Route (induced G U) b a l := by
  induction p with
  | edge e => exact .edge (induced_iff.mpr ⟨ma,mb,e⟩)
  | step e _ ih =>
    obtain ⟨mx,tail⟩ := List.forall_mem_cons.mp inside
    exact .step (induced_iff.mpr ⟨ma,mx,e⟩) (ih mx tail)

theorem prefix_separates (ma : a ∈ U) (mb : b ∈ U) :
    Separates (paths (induced G U) a b) S ↔ ¬ Link G (U \ S) a b := by
  constructor
  · rintro cut ⟨l,p,inside⟩
    obtain ⟨P,path,_,sub⟩ :=
      (restrict_route p ma mb (fun z mz => (mem_sdiff.mp (inside z mz)).1)).trim
    obtain ⟨x,mx,inS⟩ := cut P path
    exact (mem_sdiff.mp (inside x (List.mem_toFinset.mp (sub mx)))).2 inS
  rintro blocked P ⟨l,p,_,_,_,rfl⟩
  obtain ⟨route,inside⟩ := in_prefix p
  by_contra miss
  exact blocked ⟨l,route,fun z mz => mem_sdiff.mpr
    ⟨inside z mz,fun zs => miss ⟨z,List.mem_toFinset.mpr mz,zs⟩⟩⟩

/-- Moving either terminal within its own component preserves the cut. -/
theorem side_pair (sym : ∀ u v, G u v = G v u)
    (diff : a ≠ b) (no : ¬ Link G (U \ S) a b)
    (mx : x ∈ sideOf G U S a) (my : y ∈ sideOf G U S b) :
    x ≠ y ∧ ¬ Link G (U \ S) x y := by
  obtain ⟨ux,left⟩ := mem_sideOf.mp mx
  obtain ⟨uy,right⟩ := mem_sideOf.mp my
  have first : a ≠ y := by
    intro eq
    rcases right with e | path
    · exact diff (eq.trans e)
    exact no (eq.symm ▸ path.flip sym)
  have blocked : ¬ Link G (U \ S) a y := by
    intro p
    rcases right with e | path
    · exact no (e ▸ p)
    exact no (p.trans (path.flip sym) uy)
  constructor
  · intro eq
    rcases left with e | path
    · exact first (e.symm.trans eq)
    exact blocked (eq ▸ path)
  intro p
  rcases left with e | path
  · exact blocked (e ▸ p)
  exact blocked (path.trans p ux)

/-- The terminal pair chosen for the search may differ from the
pair in the definition of minimality. -/
theorem mem_cuts (sym : ∀ u v, G u v = G v u) (m : Minimal G U S)
    (sz : S.card ≤ k) (geo : FullSides G U S h) : S ∈ cuts G U k h := by
  obtain ⟨_,a,ma,b,mb,diff,no,full⟩ := m
  have keep (x) (mx : x ∈ U \ S) (y) (my : y ∈ U \ S)
      (ne : x ≠ y) (miss : ¬ Link G (U \ S) x y)
      (w : Witnesses (paths (induced G U) x y) (2*h-1) S) : S ∈ cuts G U k h := by
    have ux := (mem_sdiff.mp mx).1
    have uy := (mem_sdiff.mp my).1
    exact mem_biUnion.mpr ⟨x,ux,mem_biUnion.mpr ⟨y,mem_erase.mpr ⟨ne.symm,uy⟩,
      (mem_separators _ _ _ _ _ _).mpr ⟨sz,(prefix_separates ux uy).mpr miss,w⟩⟩⟩
  by_cases ne : S.Nonempty
  · have left := geo ne a ma (fun x mx => (full x mx).1)
    have right := geo ne b mb (fun x mx => (full x mx).2)
    obtain ⟨x,mx,y,my,w⟩ := left.witnesses right (induced_sym sym) ne
    obtain ⟨apart,blocked⟩ := side_pair sym diff no mx my
    exact keep x (mem_sideOf.mp mx).1 y (mem_sideOf.mp my).1 apart blocked w
  exact keep a ma b mb diff no (fun x mx => (ne ⟨x,mx⟩).elim)

/-- Soundness does not assume any geometric bound. Restoring one
vertex gives links from both terminals to it inside the prefix. -/
theorem minimal_of_mem_cuts (sym : ∀ u v, G u v = G v u) (mem : S ∈ cuts G U k h) :
    Minimal G U S ∧ S.card ≤ k := by
  obtain ⟨a,ma,inner⟩ := mem_biUnion.mp mem
  obtain ⟨b,mb,hit⟩ := mem_biUnion.mp inner
  obtain ⟨diff,ub⟩ := mem_erase.mp mb
  obtain ⟨size,cut,w⟩ := (mem_separators _ _ _ _ _ _).mp hit
  obtain ⟨na,nb⟩ := proper_separators _ _ _ hit
  have no := (prefix_separates ma ub).mp cut
  have each (x) (mx : x ∈ S) :
      x ∈ U ∧ Link G (U \ S) a x ∧ Link G (U \ S) b x := by
    obtain ⟨P,ok,_,avoids⟩ := w x mx
    obtain ⟨z,mz,inS⟩ := cut P ok
    have eq : z = x := by
      by_contra ne
      exact avoids z mz (mem_erase.mpr ⟨ne,inS⟩)
    subst z
    obtain ⟨l,p,_,_,_,rfl⟩ := ok
    obtain ⟨route,inside⟩ := in_prefix p
    have restored : Link G (insert x (U \ S)) a b := by
      refine ⟨l,route,fun y my => ?_⟩
      by_cases same : y = x
      · exact mem_insert.mpr (.inl same)
      exact mem_insert_of_mem (mem_sdiff.mpr ⟨inside y my,fun ys =>
        avoids y (List.mem_toFinset.mpr my) (mem_erase.mpr ⟨same,ys⟩)⟩)
    obtain ⟨left,right⟩ := restored.split no
    exact ⟨inside x (List.mem_toFinset.mp mz),left,right.flip sym⟩
  exact ⟨⟨fun x mx => (each x mx).1,a,mem_sdiff.mpr ⟨ma,na⟩,b,mem_sdiff.mpr ⟨ub,nb⟩,
    diff.symm,no,fun x mx => (each x mx).2⟩,size⟩

end HasseJump.Frontier.Detour
