import Mathlib

namespace ActualRunSccBudget

def Changes (N : ℕ) (label : ℕ → Q) [DecidableEq Q] : Finset ℕ :=
  (Finset.range (N+1)).filter fun i => 0 < i ∧ label (i-1) ≠ label i

theorem injective_starts {Q : Type*} [DecidableEq Q] (N : ℕ) (label : ℕ → Q)
    (convex : ∀ a b c : ℕ, a ≤ b → b ≤ c → c ≤ N →
      label a = label c → label b = label c) :
    Set.InjOn label (insert 0 (Changes N label) : Finset ℕ) := by
  have core : ∀ a b : ℕ, a < b → b ∈ insert 0 (Changes N label) →
      label a ≠ label b := by
    intro a b hab hb heq
    have hpos : 0 < b := by omega
    have hm : b ∈ Changes N label := by
      rcases Finset.mem_insert.mp hb with h | h
      · omega
      · exact h
    have hh := Finset.mem_filter.mp hm
    exact hh.2.2 (convex a (b-1) b (by omega) (by omega)
      (by have := Finset.mem_range.mp hh.1; omega) heq)
  intro a ha b hb h
  rcases lt_trichotomy a b with hlt | heq | hgt
  · exact False.elim (core a b hlt hb h)
  · exact heq
  · exact False.elim (core b a hgt ha h.symm)

theorem changes_succ_le {Q : Type*} [Fintype Q] [DecidableEq Q] (N : ℕ) (label : ℕ → Q)
    (convex : ∀ a b c : ℕ, a ≤ b → b ≤ c → c ≤ N →
      label a = label c → label b = label c) :
    (Changes N label).card + 1 ≤ Fintype.card Q := by
  have h := Finset.card_le_card_of_injOn label
    (s := insert 0 (Changes N label)) (t := Finset.univ)
    (by intro x hx; simp) (injective_starts N label convex)
  have hzero : 0 ∉ Changes N label := by simp [Changes]
  simpa [Finset.card_insert_of_notMem hzero] using h

theorem find_change {Q : Type*} [DecidableEq Q] (label : ℕ → Q) (N a b : ℕ)
    (hab : a ≤ b) (hb : b ≤ N) (hne : label a ≠ label b) :
    ∃ i ∈ Changes N label, a < i ∧ i ≤ b := by
  induction b with
  | zero =>
    obtain rfl : a = 0 := by omega
    exact False.elim (hne rfl)
  | succ b ih =>
    by_cases h : label b = label (b+1)
    · have h' : a ≤ b := by
        by_contra hn
        obtain rfl : a = b+1 := by omega
        exact hne rfl
      obtain ⟨i, hi, hia, hib⟩ := ih h' (by omega) (by simpa [← h] using hne)
      exact ⟨i, hi, hia, by omega⟩
    · refine ⟨b+1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩, ?_, le_rfl⟩
      · simpa using h
      · by_contra hn
        obtain rfl : a = b+1 := by omega
        exact hne rfl

theorem disjoint_windows_succ_le {Q W : Type*} [Fintype Q] [DecidableEq Q]
    (N : ℕ) (label : ℕ → Q) (S : Finset W) (a b : W → ℕ)
    (convex : ∀ x y z : ℕ, x ≤ y → y ≤ z → z ≤ N →
      label x = label z → label y = label z)
    (hwindow : ∀ w ∈ S, a w ≤ b w ∧ b w ≤ N ∧ label (a w) ≠ label (b w))
    (hdisj : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → b u ≤ a v ∨ b v ≤ a u) :
    S.card + 1 ≤ Fintype.card Q := by
  classical
  have ex : ∀ w : S, ∃ i ∈ Changes N label, a w < i ∧ i ≤ b w := by
    intro w
    obtain ⟨h1,h2,h3⟩ := hwindow w w.property
    exact find_change label N _ _ h1 h2 h3
  choose f hf using ex
  have hu : Function.Injective (fun w : S => (⟨f w, (hf w).1⟩ : Changes N label)) := by
    intro u v heq
    have eq : f u = f v := congrArg Subtype.val heq
    by_contra hn
    have hd := hdisj u u.property v v.property (by
      intro huv
      exact hn (Subtype.ext huv))
    have ha := (hf u).2
    have hb := (hf v).2
    omega
  have hc := Fintype.card_le_of_injective _ hu
  have hcc : S.card ≤ (Changes N label).card := by simpa using hc
  have hb := changes_succ_le N label convex
  omega

/-- Along a reflexive-transitive reachability chain, labels representing
mutual reachability cannot reappear after being left. -/
theorem label_convex_of_reach {V Q : Type*} (r : V → V → Prop)
    (trans : ∀ ⦃a b c⦄, r a b → r b c → r a c) (run : ℕ → V) (scc : V → Q)
    (reach : ∀ i j, i ≤ j → r (run i) (run j))
    (same : ∀ x y, scc x = scc y ↔ r x y ∧ r y x) :
    ∀ a b c : ℕ, a ≤ b → b ≤ c →
      scc (run a) = scc (run c) → scc (run b) = scc (run c) := by
  intro a b c hab hbc heq
  exact (same _ _).mpr ⟨reach b c hbc, trans ((same _ _).mp heq).2 (reach a b hab)⟩

/-- The abstract run budget can use representative labels in the original
state type itself. The +1 form includes the initial state. -/
theorem actual_run_windows {V Q W : Type*} [Fintype Q] [DecidableEq Q]
    (r : V → V → Prop) (trans : ∀ ⦃a b c⦄, r a b → r b c → r a c) (run : ℕ → V) (scc : V → Q)
    (reach : ∀ i j, i ≤ j → r (run i) (run j))
    (same : ∀ x y, scc x = scc y ↔ r x y ∧ r y x)
    (N : ℕ) (S : Finset W) (a b : W → ℕ)
    (hwindow : ∀ w ∈ S, a w ≤ b w ∧ b w ≤ N ∧ scc (run (a w)) ≠ scc (run (b w)))
    (hdisj : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → b u ≤ a v ∨ b v ≤ a u) :
    S.card + 1 ≤ Fintype.card Q :=
  disjoint_windows_succ_le N (scc ∘ run) S a b
    (fun x y z h1 h2 _ h3 => label_convex_of_reach r trans run scc reach same x y z h1 h2 h3)
    hwindow hdisj

/-- Choose the least numbered member in each mutual-reachability class. -/
noncomputable def representative {V : Type*} [Fintype V] (r : V → V → Prop)
    (refl : ∀ x, r x x) (x : V) : Fin (Fintype.card V) := by
  classical
  let e := Fintype.equivFin V
  let S := Finset.univ.filter fun i => r x (e.symm i) ∧ r (e.symm i) x
  have h : e x ∈ S := by simp [S, refl]
  exact S.min' ⟨e x,h⟩

theorem representative_same {V : Type*} [Fintype V] (r : V → V → Prop)
    (refl : ∀ x, r x x) (trans : ∀ ⦃a b c⦄, r a b → r b c → r a c)
    (x y : V) :
    representative r refl x = representative r refl y ↔ r x y ∧ r y x := by
  classical
  let e := Fintype.equivFin V
  let S := fun x => Finset.univ.filter fun i => r x (e.symm i) ∧ r (e.symm i) x
  have hS : ∀ x, (S x).Nonempty := fun x => ⟨e x, by simp [S,refl]⟩
  change (S x).min' (hS x) = (S y).min' (hS y) ↔ _
  constructor
  · intro h
    have hx := (Finset.mem_filter.mp ((S x).min'_mem (hS x))).2
    have hy := (Finset.mem_filter.mp ((S y).min'_mem (hS y))).2
    rw [← h] at hy
    exact ⟨trans hx.1 hy.2, trans hy.1 hx.2⟩
  · intro h
    have he : S x = S y := by
      ext i
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun p => ⟨trans h.2 p.1, trans p.2 h.1⟩,
             fun p => ⟨trans h.1 p.1, trans p.2 h.2⟩⟩
    congr 1

/-- No supplied SCC indexing or size assumption. -/
theorem state_card_crossed_windows {V W : Type*} [Fintype V]
    (r : V → V → Prop) (refl : ∀ x, r x x)
    (trans : ∀ ⦃a b c⦄, r a b → r b c → r a c) (run : ℕ → V)
    (reach : ∀ i j, i ≤ j → r (run i) (run j))
    (N : ℕ) (S : Finset W) (a b : W → ℕ)
    (hwindow : ∀ w ∈ S, a w ≤ b w ∧ b w ≤ N ∧ ¬r (run (b w)) (run (a w)))
    (hdisj : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → b u ≤ a v ∨ b v ≤ a u) :
    S.card + 1 ≤ Fintype.card V := by
  have h := actual_run_windows r trans run (representative r refl) reach
    (representative_same r refl trans) N S a b (by
      intro w hw
      obtain ⟨h1,h2,h3⟩ := hwindow w hw
      exact ⟨h1,h2,fun he => h3 ((representative_same r refl trans _ _).mp he).2⟩) hdisj
  simpa only [Fintype.card_fin] using h

/-- Finite bounded run indexed by actual positions, with only actual adjacent
edges supplied. This uses the reflexive-transitive edge closure for SCCs. -/
theorem finite_run_crossed_windows {V W : Type*} [Fintype V] (edge : V → V → Prop)
    (N : ℕ) (run : Fin (N+1) → V)
    (step : ∀ i : Fin N, edge (run i.castSucc) (run i.succ))
    (S : Finset W) (a b : W → Fin (N+1))
    (hwindow : ∀ w ∈ S, a w ≤ b w ∧
      ¬ Relation.ReflTransGen edge (run (b w)) (run (a w)))
    (hdisj : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → b u ≤ a v ∨ b v ≤ a u) :
    S.card + 1 ≤ Fintype.card V := by
  let stretch := fun i : ℕ => run ⟨min i N, by omega⟩
  have fit : ∀ i : Fin (N+1), stretch i.val = run i := by
    intro i
    have h : i.val ≤ N := by omega
    simp [stretch, Nat.min_eq_left h]
  have adj : ∀ i : ℕ, Relation.ReflTransGen edge (stretch i) (stretch (i+1)) := by
    intro i
    by_cases hi : i < N
    · have h := step ⟨i,hi⟩
      have h1 : stretch i = run ((⟨i,hi⟩ : Fin N).castSucc) :=
        fit ((⟨i,hi⟩ : Fin N).castSucc)
      have h2 : stretch (i+1) = run ((⟨i,hi⟩ : Fin N).succ) :=
        fit ((⟨i,hi⟩ : Fin N).succ)
      rw [h1,h2]
      exact Relation.ReflTransGen.single h
    · have h1 : N ≤ i := by omega
      have h2 : N ≤ i+1 := by omega
      simp only [stretch,Nat.min_eq_right h1,Nat.min_eq_right h2]
      exact Relation.ReflTransGen.refl
  have reach : ∀ i j, i ≤ j → Relation.ReflTransGen edge (stretch i) (stretch j) := by
    intro i j hij
    induction j, hij using Nat.le_induction with
    | base => exact Relation.ReflTransGen.refl
    | succ j hij ih => exact Relation.ReflTransGen.trans ih (adj j)
  apply state_card_crossed_windows (Relation.ReflTransGen edge)
    (fun _ => Relation.ReflTransGen.refl) (by intro a b c h1 h2; exact h1.trans h2)
    stretch reach N S (fun w => (a w).val) (fun w => (b w).val)
  · intro w hw
    obtain ⟨h1,h2⟩ := hwindow w hw
    exact ⟨h1,by have := (b w).isLt; omega,by simpa only [fit] using h2⟩
  · exact hdisj

/-- Literal adjacent SCC changes in a finite actual run. -/
noncomputable def boundarySteps {V : Type*} (edge : V → V → Prop)
    {N : ℕ} (run : Fin (N+1) → V) : Finset (Fin N) :=
  open Classical in
  Finset.univ.filter fun i => ¬ Relation.ReflTransGen edge (run i.succ) (run i.castSucc)

theorem finite_run_boundary_steps {V : Type*} [Fintype V] (edge : V → V → Prop)
    (N : ℕ) (run : Fin (N+1) → V)
    (step : ∀ i : Fin N, edge (run i.castSucc) (run i.succ)) :
    (boundarySteps edge run).card + 1 ≤ Fintype.card V := by
  classical
  apply finite_run_crossed_windows edge N run step (boundarySteps edge run)
    Fin.castSucc Fin.succ
  · intro i hi
    have hn : ¬ Relation.ReflTransGen edge (run i.succ) (run i.castSucc) :=
      (Finset.mem_filter.mp hi).2
    exact ⟨by change i.val ≤ i.val + 1; omega,hn⟩
  · intro i hi j hj hne
    have hn : i.val ≠ j.val := fun h => hne (Fin.ext h)
    change i.val + 1 ≤ j.val ∨ j.val + 1 ≤ i.val
    omega

#print axioms finite_run_boundary_steps
#print axioms finite_run_crossed_windows
#print axioms state_card_crossed_windows
#print axioms actual_run_windows
#print axioms changes_succ_le

end ActualRunSccBudget
