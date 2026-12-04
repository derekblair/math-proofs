import Mathproofs.Combinatorics.HammingBurningCoverMass

namespace TernaryCover
universe u

def disjointIncrements {m : Nat} (u v : Vec m) : Prop :=
  ∀ i, u i = 0 ∨ v i = 0

theorem plus_assoc {m : Nat} (x y z : Vec m) :
    plus (plus x y) z = plus x (plus y z) := by
  funext i
  exact Nat.add_assoc (x i) (y i) (z i)
theorem plus_comm {m : Nat} (x y : Vec m) : plus x y = plus y x := by
  funext i
  exact Nat.add_comm (x i) (y i)
local instance {m : Nat} : Std.Associative (@plus m) := ⟨plus_assoc⟩
local instance {m : Nat} : Std.Commutative (@plus m) := ⟨plus_comm⟩

/-- A rectangular collection of allowed counter states is supermodular
along two nonnegative increments with disjoint support. -/
theorem box_bit_rect {m : Nat}
    (accept : Vec m → Bool) (cap : Vec m)
    (hcap : ∀ s, accept s = true ↔ ∀ i, s i ≤ cap i)
    (s u v : Vec m) (h : disjointIncrements u v) :
    bit (accept (plus s u)) + bit (accept (plus s v)) ≤
      bit (accept s) + bit (accept (plus (plus s u) v)) := by
  have back (d : Vec m) (hd : accept (plus s d) = true) : accept s = true := by
    apply (hcap s).2
    intro i
    have hh := (hcap (plus s d)).1 hd i
    change s i + d i ≤ cap i at hh
    omega
  have both (hu : accept (plus s u) = true) (hv : accept (plus s v) = true) :
      accept (plus (plus s u) v) = true := by
    apply (hcap _).2
    intro i
    have h1 := (hcap _).1 hu i
    have h2 := (hcap _).1 hv i
    change s i + u i ≤ cap i at h1
    change s i + v i ≤ cap i at h2
    change s i + u i + v i ≤ cap i
    rcases h i with hi | hi <;> omega
  cases hu : accept (plus s u) <;> cases hv : accept (plus s v)
  · simp [bit]
  · have hs := back v hv
    simp [bit, hs]
  · have hs := back u hu
    simp [bit, hs]
  · have hs := back u hu
    have hd := both hu hv
    simp [bit, hs, hd]

/-- Sum over every possible suffix assignment. The same rectangle
inequality holds for the resulting match-counter mass. -/
theorem suffix_mass_rect {α : Type u} {m : Nat}
    (step : α → Digit → Vec m)
    (accept : Vec m → Bool) (cap : Vec m)
    (hcap : ∀ s, accept s = true ↔ ∀ i, s i ≤ cap i)
    (cols : List α) (u v : Vec m) (h : disjointIncrements u v) :
    ∀ s, mass step accept cols (plus s u) + mass step accept cols (plus s v) ≤
      mass step accept cols s + mass step accept cols (plus (plus s u) v) := by
  induction cols with
  | nil =>
      intro s
      exact box_bit_rect accept cap hcap s u v h
  | cons c cs ih =>
      intro s
      have hi (d : Digit) :
          mass step accept cs (plus (plus s u) (step c d)) +
          mass step accept cs (plus (plus s v) (step c d)) ≤
          mass step accept cs (plus s (step c d)) +
            mass step accept cs (plus (plus (plus s u) v) (step c d)) := by
        have h1 : plus (plus s u) (step c d) = plus (plus s (step c d)) u := by ac_rfl
        have h2 : plus (plus s v) (step c d) = plus (plus s (step c d)) v := by ac_rfl
        have h3 : plus (plus (plus s u) v) (step c d) =
            plus (plus (plus s (step c d)) u) v := by ac_rfl
        rw [h1,h2,h3]
        exact ih (plus s (step c d))
      have ha := hi .a
      have hb := hi .b
      have hc := hi .c
      simp only [mass, sum3]
      omega

#print axioms box_bit_rect
#print axioms suffix_mass_rect

end TernaryCover

namespace TernaryCover
universe u

def v3 (a b c : Nat) : Vec 3 :=
  Fin.cases a (Fin.cases b (fun _ => c))

theorem v3_add (a b c d e f : Nat) :
    plus (v3 a b c) (v3 d e f) = v3 (a+d) (b+e) (c+f) := by
  funext i
  refine Fin.cases ?_ (fun i => ?_) i
  · rfl
  · refine Fin.cases ?_ (fun i => ?_) i
    · rfl
    · exact Fin.cases rfl (fun j => Fin.elim0 j) i

theorem v3_zero_right (s : Vec 3) : plus s (v3 0 0 0) = s := by
  funext i
  refine Fin.cases ?_ (fun i => ?_) i
  · exact Nat.add_zero _
  · refine Fin.cases ?_ (fun i => ?_) i
    · exact Nat.add_zero _
    · refine Fin.cases ?_ (fun j => Fin.elim0 j) i
      exact Nat.add_zero _

theorem v3_disj (a b c d e f : Nat)
    (h1 : a=0 ∨ d=0) (h2 : b=0 ∨ e=0) (h3 : c=0 ∨ f=0) :
    disjointIncrements (v3 a b c) (v3 d e f) := by
  intro i
  refine Fin.cases ?_ (fun i => ?_) i
  · exact h1
  · refine Fin.cases ?_ (fun i => ?_) i
    · exact h2
    · exact Fin.cases h3 (fun j => Fin.elim0 j) i

def oneColumnFormula (f : Vec 3 → Nat) (s : Vec 3) : TripleKind → Nat
  | .aaa => f (plus s (v3 1 1 1)) + f (plus s (v3 0 0 0)) + f (plus s (v3 0 0 0))
  | .aab => f (plus s (v3 1 1 0)) + f (plus s (v3 0 0 1)) + f (plus s (v3 0 0 0))
  | .aba => f (plus s (v3 1 0 1)) + f (plus s (v3 0 1 0)) + f (plus s (v3 0 0 0))
  | .abb => f (plus s (v3 1 0 0)) + f (plus s (v3 0 1 1)) + f (plus s (v3 0 0 0))
  | .abc => f (plus s (v3 1 0 0)) + f (plus s (v3 0 1 0)) + f (plus s (v3 0 0 1))

abbrev normalStep (k : TripleKind) : Digit → Vec 3 :=
  bump3 (representative k)

theorem normalMass_cons (b : Vec 3 → Bool) (k : TripleKind)
    (cs : List TripleKind) (s : Vec 3) :
    mass normalStep b (k::cs) s = oneColumnFormula (mass normalStep b cs) s k := by
  cases k <;> rfl

inductive OneCoarsen : TripleKind → TripleKind → Prop
  | to12 : OneCoarsen .abc .aab
  | to13 : OneCoarsen .abc .aba
  | to23 : OneCoarsen .abc .abb
  | from12 : OneCoarsen .aab .aaa
  | from13 : OneCoarsen .aba .aaa
  | from23 : OneCoarsen .abb .aaa

theorem head_coarsen_mass (accept : Vec 3 → Bool) (cap : Vec 3)
    (hcap : ∀ s, accept s = true ↔ ∀ i, s i ≤ cap i)
    (cs : List TripleKind) {k l : TripleKind} (hk : OneCoarsen k l) :
    ∀ s, mass normalStep accept (k::cs) s ≤ mass normalStep accept (l::cs) s := by
  intro s
  rw [normalMass_cons, normalMass_cons]
  have rect (a b c d e f : Nat) (h1 : a=0 ∨ d=0) (h2 : b=0 ∨ e=0) (h3 : c=0 ∨ f=0) :=
    suffix_mass_rect normalStep accept cap hcap cs (v3 a b c) (v3 d e f)
      (v3_disj a b c d e f h1 h2 h3) s
  cases hk
  · have h := rect 1 0 0 0 1 0 (by decide) (by decide) (by decide)
    simp only [plus_assoc, v3_add, Nat.add_zero, Nat.zero_add] at h
    simp only [oneColumnFormula, v3_zero_right]
    omega
  · have h := rect 1 0 0 0 0 1 (by decide) (by decide) (by decide)
    simp only [plus_assoc, v3_add, Nat.add_zero, Nat.zero_add] at h
    simp only [oneColumnFormula, v3_zero_right]
    omega
  · have h := rect 0 1 0 0 0 1 (by decide) (by decide) (by decide)
    simp only [plus_assoc, v3_add, Nat.add_zero, Nat.zero_add] at h
    simp only [oneColumnFormula, v3_zero_right]
    omega
  · have h := rect 1 1 0 0 0 1 (by decide) (by decide) (by decide)
    simp only [plus_assoc, v3_add, Nat.add_zero, Nat.zero_add] at h
    simp only [oneColumnFormula, v3_zero_right]
    omega
  · have h := rect 1 0 1 0 1 0 (by decide) (by decide) (by decide)
    simp only [plus_assoc, v3_add, Nat.add_zero, Nat.zero_add] at h
    simp only [oneColumnFormula, v3_zero_right]
    omega
  · have h := rect 1 0 0 0 1 1 (by decide) (by decide) (by decide)
    simp only [plus_assoc, v3_add, Nat.add_zero, Nat.zero_add] at h
    simp only [oneColumnFormula, v3_zero_right]
    omega

theorem prefix_preserves_mass_le {α : Type u} {m : Nat}
    (step : α → Digit → Vec m) (accept : Vec m → Bool)
    (pre xs ys : List α)
    (h : ∀ s, mass step accept xs s ≤ mass step accept ys s) :
    ∀ s, mass step accept (pre++xs) s ≤ mass step accept (pre++ys) s := by
  induction pre with
  | nil => exact h
  | cons c cs ih =>
      intro s
      have ha := ih (plus s (step c .a))
      have hb := ih (plus s (step c .b))
      have hc := ih (plus s (step c .c))
      simp only [List.cons_append, mass, sum3]
      omega

theorem one_coarsen_anywhere (accept : Vec 3 → Bool) (cap : Vec 3)
    (hcap : ∀ s, accept s = true ↔ ∀ i, s i ≤ cap i)
    (pre cs : List TripleKind) {k l : TripleKind} (hk : OneCoarsen k l) :
    ∀ s, mass normalStep accept (pre++k::cs) s ≤
      mass normalStep accept (pre++l::cs) s :=
  prefix_preserves_mass_le normalStep accept pre _ _
    (head_coarsen_mass accept cap hcap cs hk)

#print axioms head_coarsen_mass
#print axioms one_coarsen_anywhere

end TernaryCover

namespace TernaryCover

theorem abc_to_any_head (accept : Vec 3 → Bool) (cap : Vec 3)
    (hcap : ∀ s, accept s = true ↔ ∀ i, s i ≤ cap i)
    (cs : List TripleKind) (k : TripleKind) (s : Vec 3) :
    mass normalStep accept (.abc::cs) s ≤ mass normalStep accept (k::cs) s := by
  cases k with
  | aaa =>
      exact Nat.le_trans (head_coarsen_mass accept cap hcap cs .to12 s)
        (head_coarsen_mass accept cap hcap cs .from12 s)
  | aab => exact head_coarsen_mass accept cap hcap cs .to12 s
  | aba => exact head_coarsen_mass accept cap hcap cs .to13 s
  | abb => exact head_coarsen_mass accept cap hcap cs .to23 s
  | abc => exact Nat.le_refl _

theorem abc_blocks_coarsen (accept : Vec 3 → Bool) (cap : Vec 3)
    (hcap : ∀ s, accept s = true ↔ ∀ i, s i ≤ cap i)
    (extras tail : List TripleKind) :
    ∀ s, mass normalStep accept (List.replicate extras.length .abc ++ tail) s ≤
      mass normalStep accept (extras ++ tail) s := by
  induction extras with
  | nil => intro s; simp
  | cons k ks ih =>
      intro s
      rw [List.length_cons, List.replicate_succ, List.cons_append, List.cons_append]
      apply Nat.le_trans ?_ (abc_to_any_head accept cap hcap (ks++tail) k s)
      exact prefix_preserves_mass_le normalStep accept [.abc] _ _ ih s

def baseBlocks (P : List (TripleKind × Nat × Nat)) : List TripleKind :=
  P.flatMap (fun (k,a,_) => List.replicate a k)
def extraBlocks (P : List (TripleKind × Nat × Nat)) : List TripleKind :=
  P.flatMap (fun (k,_,b) => List.replicate b k)
def fullBlocks (P : List (TripleKind × Nat × Nat)) : List TripleKind :=
  P.flatMap (fun (k,a,b) => List.replicate (a+b) k)

theorem replicate_split {α : Type} (k : α) (a b : Nat) :
    List.replicate (a+b) k = List.replicate a k ++ List.replicate b k := by
  induction a with
  | zero => simp
  | succ a ih =>
      rw [Nat.succ_add, List.replicate_succ, List.replicate_succ, ih]
      rfl

theorem split_blocks_perm (P : List (TripleKind × Nat × Nat)) :
    List.Perm (fullBlocks P) (baseBlocks P ++ extraBlocks P) := by
  induction P with
  | nil => exact List.Perm.nil
  | cons x xs ih =>
      rcases x with ⟨k,a,b⟩
      simp only [fullBlocks, baseBlocks, extraBlocks, List.flatMap_cons,
        replicate_split] at ih ⊢
      apply List.Perm.trans (ih.append_left _)
      simp only [List.append_assoc]
      simpa [List.append_assoc] using
        (List.Perm.append_left (List.replicate a k)
          (List.Perm.append_right (xs.flatMap fun (k,_,b) => List.replicate b k)
            (List.perm_append_comm (l₁ := List.replicate b k)
              (l₂ := xs.flatMap fun (k,a,_) => List.replicate a k))))

/-- Upward-profile rule after grouping: start with any roster of
(kind, anchor count, extra count). Replacing spare all-distinct slots
by the roster's extra non-distinct columns can only increase the
uncovered mass. The same statement handles the aaa anchor. -/
theorem grouped_anchor_mass_le (accept : Vec 3 → Bool) (cap : Vec 3)
    (hcap : ∀ s, accept s = true ↔ ∀ i, s i ≤ cap i)
    (P : List (TripleKind × Nat × Nat)) (spare : Nat) (s : Vec 3) :
    mass normalStep accept
        (baseBlocks P ++ List.replicate ((extraBlocks P).length+spare) .abc) s ≤
      mass normalStep accept (fullBlocks P ++ List.replicate spare .abc) s := by
  rw [replicate_split]
  have ht := prefix_preserves_mass_le normalStep accept (baseBlocks P) _ _
    (abc_blocks_coarsen accept cap hcap (extraBlocks P) (List.replicate spare .abc)) s
  have hp := mass_perm normalStep accept
    ((split_blocks_perm P).append_right (List.replicate spare .abc)) s
  rw [hp]
  simpa [List.append_assoc] using ht

#print axioms grouped_anchor_mass_le

end TernaryCover


namespace HammingCover
open TernaryCover

theorem tripleFit_iff (v : TernaryCover.Vec 3) :
    fits [4,5,6] (List.ofFn v) = true ↔
      ∀ i, v i ≤ TernaryCover.v3 3 4 5 i := by
  have hlist : List.ofFn v = [v 0, v 1, v 2] := by
    rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_succ]
    rfl
  have hc : fits [4,5,6] (List.ofFn v) = true ↔
      v 0 < 4 ∧ v 1 < 5 ∧ v 2 < 6 := by simp [hlist, fits]
  rw [hc]
  constructor
  · rintro ⟨ha,hb,hc⟩ i
    refine Fin.cases ?_ (fun i => ?_) i
    · exact Nat.le_of_lt_succ ha
    · refine Fin.cases ?_ (fun i => ?_) i
      · exact Nat.le_of_lt_succ hb
      · exact Fin.cases (Nat.le_of_lt_succ hc) (fun j => Fin.elim0 j) i
  · intro h
    exact ⟨Nat.lt_succ_of_le (h 0), Nat.lt_succ_of_le (h 1), Nat.lt_succ_of_le (h 2)⟩

theorem mass_map_local {α : Type} {β : Type} {m : Nat}
    (step : β → TernaryCover.Digit → TernaryCover.Vec m)
    (f : α → β) (accept : TernaryCover.Vec m → Bool) (cs : List α) :
    ∀ v, TernaryCover.mass step accept (cs.map f) v =
      TernaryCover.mass (fun a => step (f a)) accept cs v := by
  induction cs with
  | nil => intro v; rfl
  | cons a as ih => intro v; simp [TernaryCover.mass, TernaryCover.sum3, ih]

theorem dense_normalThree_mass (ks : List TernaryCover.TripleKind) :
    denseOutsideThree (ks.map TernaryCover.representative) =
      TernaryCover.mass TernaryCover.normalStep
        (fun v => fits [4,5,6] (List.ofFn v)) ks (fun _ => 0) := by
  unfold denseOutsideThree denseCount
  rw [denseMassCorrect TernaryCover.bump3
    (fun v => fits [4,5,6] (List.ofFn v)) [4,5,6] rfl
    (fun _ h => h) (fun _ => 1) (by intro v h; unfold TernaryCover.bit; rw [h]; rfl) rfl]
  exact mass_map_local _ _ _ _ _

/-- Numerical-anchor comparison on the exact evaluator. Supply the
anchor count, extra count, and number of remaining distinct columns. -/
theorem dense_grouped_anchor_le
    (P : List (TernaryCover.TripleKind × Nat × Nat)) (spare : Nat) :
    denseOutsideThree
      ((TernaryCover.baseBlocks P ++
        List.replicate ((TernaryCover.extraBlocks P).length+spare) TernaryCover.TripleKind.abc).map
        TernaryCover.representative) ≤
    denseOutsideThree
      ((TernaryCover.fullBlocks P ++ List.replicate spare TernaryCover.TripleKind.abc).map
        TernaryCover.representative) := by
  rw [dense_normalThree_mass, dense_normalThree_mass]
  exact TernaryCover.grouped_anchor_mass_le _ _ tripleFit_iff P spare (fun _ => 0)

#print axioms dense_grouped_anchor_le
end HammingCover


namespace HammingCover
open TernaryCover

def v4 (a b c d : Nat) : Vec 4 :=
  Fin.cases a (Fin.cases b (Fin.cases c (fun _ => d)))

theorem v4_add (a b c d e f g h : Nat) :
    plus (v4 a b c d) (v4 e f g h) = v4 (a+e) (b+f) (c+g) (d+h) := by
  funext i
  exact Fin.cases rfl (fun i => Fin.cases rfl (fun i =>
    Fin.cases rfl (fun j => Fin.cases rfl (fun z => Fin.elim0 z) j) i) i) i

theorem v4_disj (a b c d e f g h : Nat)
    (h1 : a=0 ∨ e=0) (h2 : b=0 ∨ f=0) (h3 : c=0 ∨ g=0) (h4 : d=0 ∨ h=0) :
    disjointIncrements (v4 a b c d) (v4 e f g h) := by
  intro i
  exact Fin.cases h1 (fun i => Fin.cases h2 (fun i =>
    Fin.cases h3 (fun j => Fin.cases h4 (fun z => Fin.elim0 z) j) i) i) i

theorem v4_zero_right (s : Vec 4) : plus s (v4 0 0 0 0) = s := by
  have hz : v4 0 0 0 0 = (fun _ => 0) := by
    funext i
    exact Fin.cases rfl (fun i => Fin.cases rfl (fun i =>
      Fin.cases rfl (fun j => Fin.cases rfl (fun z => Fin.elim0 z) j) i) i) i
  rw [hz]
  funext i
  exact Nat.add_zero (s i)

def refineFourth (c : Triple × Digit) : Triple × Digit :=
  if c.1 = representative .aab ∨ c.1 = representative .aba ∨ c.1 = representative .abb
    then (c.1,.c) else c

theorem refineFourth_aab (accept : Vec 4 → Bool) (cap : Vec 4)
    (hcap : ∀ s, accept s = true ↔ ∀ i, s i ≤ cap i)
    (cs : List (Triple × Digit)) (d : Digit) (s : Vec 4) :
    mass bumpFour accept ((representative .aab,.c)::cs) s ≤
    mass bumpFour accept ((representative .aab,d)::cs) s := by
  let f := mass bumpFour accept cs
  cases d
  · change f (plus s (v4 1 1 0 0)) + f (plus s (v4 0 0 1 0)) + f (plus s (v4 0 0 0 1)) ≤
      f (plus s (v4 1 1 0 1)) + f (plus s (v4 0 0 1 0)) + f (plus s (v4 0 0 0 0))
    have h := suffix_mass_rect bumpFour accept cap hcap cs (v4 1 1 0 0) (v4 0 0 0 1)
      (v4_disj 1 1 0 0 0 0 0 1 (by decide) (by decide) (by decide) (by decide)) s
    simp only [plus_assoc, v4_add, Nat.add_zero, Nat.zero_add] at h
    simp only [v4_zero_right]
    dsimp [f]
    omega
  · change f (plus s (v4 1 1 0 0)) + f (plus s (v4 0 0 1 0)) + f (plus s (v4 0 0 0 1)) ≤
      f (plus s (v4 1 1 0 0)) + f (plus s (v4 0 0 1 1)) + f (plus s (v4 0 0 0 0))
    have h := suffix_mass_rect bumpFour accept cap hcap cs (v4 0 0 1 0) (v4 0 0 0 1)
      (v4_disj 0 0 1 0 0 0 0 1 (by decide) (by decide) (by decide) (by decide)) s
    simp only [plus_assoc, v4_add, Nat.add_zero, Nat.zero_add] at h
    simp only [v4_zero_right]
    dsimp [f]
    omega
  · exact Nat.le_refl _

theorem refineFourth_aba (accept : Vec 4 → Bool) (cap : Vec 4)
    (hcap : ∀ s, accept s = true ↔ ∀ i, s i ≤ cap i)
    (cs : List (Triple × Digit)) (d : Digit) (s : Vec 4) :
    mass bumpFour accept ((representative .aba,.c)::cs) s ≤
    mass bumpFour accept ((representative .aba,d)::cs) s := by
  let f := mass bumpFour accept cs
  cases d
  · change f (plus s (v4 1 0 1 0)) + f (plus s (v4 0 1 0 0)) + f (plus s (v4 0 0 0 1)) ≤
      f (plus s (v4 1 0 1 1)) + f (plus s (v4 0 1 0 0)) + f (plus s (v4 0 0 0 0))
    have h := suffix_mass_rect bumpFour accept cap hcap cs (v4 1 0 1 0) (v4 0 0 0 1)
      (v4_disj 1 0 1 0 0 0 0 1 (by decide) (by decide) (by decide) (by decide)) s
    simp only [plus_assoc, v4_add, Nat.add_zero, Nat.zero_add] at h
    simp only [v4_zero_right]
    dsimp [f]
    omega
  · change f (plus s (v4 1 0 1 0)) + f (plus s (v4 0 1 0 0)) + f (plus s (v4 0 0 0 1)) ≤
      f (plus s (v4 1 0 1 0)) + f (plus s (v4 0 1 0 1)) + f (plus s (v4 0 0 0 0))
    have h := suffix_mass_rect bumpFour accept cap hcap cs (v4 0 1 0 0) (v4 0 0 0 1)
      (v4_disj 0 1 0 0 0 0 0 1 (by decide) (by decide) (by decide) (by decide)) s
    simp only [plus_assoc, v4_add, Nat.add_zero, Nat.zero_add] at h
    simp only [v4_zero_right]
    dsimp [f]
    omega
  · exact Nat.le_refl _

theorem refineFourth_abb (accept : Vec 4 → Bool) (cap : Vec 4)
    (hcap : ∀ s, accept s = true ↔ ∀ i, s i ≤ cap i)
    (cs : List (Triple × Digit)) (d : Digit) (s : Vec 4) :
    mass bumpFour accept ((representative .abb,.c)::cs) s ≤
    mass bumpFour accept ((representative .abb,d)::cs) s := by
  let f := mass bumpFour accept cs
  cases d
  · change f (plus s (v4 1 0 0 0)) + f (plus s (v4 0 1 1 0)) + f (plus s (v4 0 0 0 1)) ≤
      f (plus s (v4 1 0 0 1)) + f (plus s (v4 0 1 1 0)) + f (plus s (v4 0 0 0 0))
    have h := suffix_mass_rect bumpFour accept cap hcap cs (v4 1 0 0 0) (v4 0 0 0 1)
      (v4_disj 1 0 0 0 0 0 0 1 (by decide) (by decide) (by decide) (by decide)) s
    simp only [plus_assoc, v4_add, Nat.add_zero, Nat.zero_add] at h
    simp only [v4_zero_right]
    dsimp [f]
    omega
  · change f (plus s (v4 1 0 0 0)) + f (plus s (v4 0 1 1 0)) + f (plus s (v4 0 0 0 1)) ≤
      f (plus s (v4 1 0 0 0)) + f (plus s (v4 0 1 1 1)) + f (plus s (v4 0 0 0 0))
    have h := suffix_mass_rect bumpFour accept cap hcap cs (v4 0 1 1 0) (v4 0 0 0 1)
      (v4_disj 0 1 1 0 0 0 0 1 (by decide) (by decide) (by decide) (by decide)) s
    simp only [plus_assoc, v4_add, Nat.add_zero, Nat.zero_add] at h
    simp only [v4_zero_right]
    dsimp [f]
    omega
  · exact Nat.le_refl _


theorem refineFourth_head (accept : Vec 4 → Bool) (cap : Vec 4)
    (hcap : ∀ s, accept s = true ↔ ∀ i, s i ≤ cap i)
    (cs : List (Triple × Digit)) (c : Triple × Digit) (s : Vec 4) :
    mass bumpFour accept (refineFourth c::cs) s ≤ mass bumpFour accept (c::cs) s := by
  rcases c with ⟨t,d⟩
  unfold refineFourth
  split
  · rename_i h
    rcases h with h|h|h
    · simp only [Prod.fst] at h; subst t; exact refineFourth_aab accept cap hcap cs d s
    · simp only [Prod.fst] at h; subst t; exact refineFourth_aba accept cap hcap cs d s
    · simp only [Prod.fst] at h; subst t; exact refineFourth_abb accept cap hcap cs d s
  · exact Nat.le_refl _

theorem refineFourth_mass (accept : Vec 4 → Bool) (cap : Vec 4)
    (hcap : ∀ s, accept s = true ↔ ∀ i, s i ≤ cap i) (cs : List (Triple × Digit)) :
    ∀ s, mass bumpFour accept (cs.map refineFourth) s ≤ mass bumpFour accept cs s := by
  induction cs with
  | nil => intro s; exact Nat.le_refl _
  | cons c cs ih =>
    intro s
    apply Nat.le_trans (refineFourth_head accept cap hcap (cs.map refineFourth) c s)
    exact prefix_preserves_mass_le bumpFour accept [c] _ _ ih s

#print axioms refineFourth_mass
end HammingCover


namespace HammingCover
open TernaryCover

theorem fourFit_iff (v : Vec 4) :
    fits [4,5,6,7] (List.ofFn v) = true ↔ ∀ i, v i ≤ v4 3 4 5 6 i := by
  have hlist : List.ofFn v = [v 0, v 1, v 2, v 3] := by
    rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.ofFn_succ]
    rfl
  have hc : fits [4,5,6,7] (List.ofFn v) = true ↔
      v 0 < 4 ∧ v 1 < 5 ∧ v 2 < 6 ∧ v 3 < 7 := by simp [hlist, fits]
  rw [hc]
  constructor
  · rintro ⟨ha,hb,hc,hd⟩ i
    refine Fin.cases ?_ (fun i => ?_) i
    · exact Nat.le_of_lt_succ ha
    · refine Fin.cases ?_ (fun i => ?_) i
      · exact Nat.le_of_lt_succ hb
      · refine Fin.cases ?_ (fun i => ?_) i
        · exact Nat.le_of_lt_succ hc
        · exact Fin.cases (Nat.le_of_lt_succ hd) (fun j => Fin.elim0 j) i
  · intro h
    exact ⟨Nat.lt_succ_of_le (h 0), Nat.lt_succ_of_le (h 1),
      Nat.lt_succ_of_le (h 2), Nat.lt_succ_of_le (h 3)⟩

theorem denseOutsideFour_mass (cs : List (Triple × Digit)) :
    denseOutsideFour cs =
      mass bumpFour (fun v => fits [4,5,6,7] (List.ofFn v)) cs (fun _ => 0) := by
  unfold denseOutsideFour denseCount
  rw [denseMassCorrect bumpFour (fun v => fits [4,5,6,7] (List.ofFn v)) [4,5,6,7] rfl
    (fun _ h => h) (fun _ => 1) (by intro v h; unfold bit; rw [h]; rfl) rfl]

theorem denseOutsideFour_refine (cs : List (Triple × Digit)) :
    denseOutsideFour (cs.map refineFourth) ≤ denseOutsideFour cs := by
  rw [denseOutsideFour_mass, denseOutsideFour_mass]
  exact refineFourth_mass _ _ fourFit_iff cs (fun _ => 0)

#print axioms denseOutsideFour_refine
end HammingCover


section

set_option maxHeartbeats 4000000

namespace TernaryCover

def Triple12Exceptional (a b c : Nat) : Prop :=
  (a = 0 ∧ b = 0 ∧ c ≤ 3) ∨
  (a = 0 ∧ b = 1 ∧ c ≤ 1) ∨
  (a = 0 ∧ b = 2 ∧ c = 0) ∨
  (a = 1 ∧ b = 0 ∧ c ≤ 1)

/-- A twelve-column profile either dominates a minimal rejected profile
or lies in the nine explicitly checked exceptional profiles. -/
theorem triple12_profile_alternative (x a b c : Nat) :
    1 ≤ x ∨ 4 ≤ c ∨ (1 ≤ b ∧ 2 ≤ c) ∨
      (2 ≤ b ∧ 1 ≤ c) ∨ 3 ≤ b ∨ (1 ≤ a ∧ 2 ≤ c) ∨
      (1 ≤ a ∧ 1 ≤ b) ∨ 2 ≤ a ∨ Triple12Exceptional a b c := by
  unfold Triple12Exceptional
  omega

theorem triple12_exceptions_enumerated (x a b c d : Nat)
    (hx : x = 0) (hs : x+a+b+c+d = 12)
    (h : Triple12Exceptional a b c) :
    (x,a,b,c,d) ∈ ([(0,0,0,0,12), (0,0,0,1,11), (0,0,0,2,10), (0,0,0,3,9),
      (0,0,1,0,11), (0,0,1,1,10), (0,0,2,0,10),
      (0,1,0,0,11), (0,1,0,1,10)] : List TripleMultiplicity) := by
  subst x
  have hd : d = 12-(a+b+c) := by omega
  subst d
  rcases h with ⟨rfl,rfl,hc⟩ | ⟨rfl,rfl,hc⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,hc⟩
  · have hc' : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by omega
    rcases hc' with rfl | rfl | rfl | rfl <;> decide
  · have hc' : c = 0 ∨ c = 1 := by omega
    rcases hc' with rfl | rfl <;> decide
  · decide
  · have hc' : c = 0 ∨ c = 1 := by omega
    rcases hc' with rfl | rfl <;> decide

end TernaryCover

#print axioms TernaryCover.triple12_profile_alternative
#print axioms TernaryCover.triple12_exceptions_enumerated

namespace HammingCover
open TernaryCover

def groupedThree (x a b c d : Nat) : List Triple :=
  (groupedKinds (x,a,b,c,d)).map representative

/-- Comparing column multiplicities in a fixed length tube reduces to
iterating the single-column coarsening of an all-distinct triple. -/
theorem groupedThree_anchor_le (x a b c d p q r s e : Nat)
    (hx : p ≤ x) (ha : q ≤ a) (hb : r ≤ b) (hc : s ≤ c)
    (h : x+a+b+c+d = p+q+r+s+e) :
    denseOutsideThree (groupedThree p q r s e) ≤
      denseOutsideThree (groupedThree x a b c d) := by
  have he : (x-p)+((a-q)+((b-r)+(c-s)))+d = e := by omega
  have hl := dense_grouped_anchor_le
    [(.aaa,p,x-p),(.aab,q,a-q),(.aba,r,b-r),(.abb,s,c-s)] d
  simpa [baseBlocks, extraBlocks, fullBlocks, groupedThree, groupedKinds,
    List.append_assoc, he, Nat.add_sub_of_le hx, Nat.add_sub_of_le ha,
    Nat.add_sub_of_le hb, Nat.add_sub_of_le hc] using hl

theorem groupedThree_first_certificate (x a b c d : Nat)
    (hn : x+a+b+c+d = 12)
    (h : denseOutsideThree (groupedThree x a b c d) ≤ 47646)
    (A0 : 47646 < denseOutsideThree (groupedThree 0 0 0 4 8))
    (A1 : 47646 < denseOutsideThree (groupedThree 0 0 1 2 9))
    (A2 : 47646 < denseOutsideThree (groupedThree 0 0 2 1 9))
    (A3 : 47646 < denseOutsideThree (groupedThree 0 0 3 0 9))
    (A4 : 47646 < denseOutsideThree (groupedThree 0 1 0 2 9))
    (A5 : 47646 < denseOutsideThree (groupedThree 0 1 1 0 10))
    (A6 : 47646 < denseOutsideThree (groupedThree 0 2 0 0 10))
    (A7 : 47646 < denseOutsideThree (groupedThree 1 0 0 0 11)) :
    (x,a,b,c,d) ∈ [(0,0,0,0,12), (0,0,0,1,11), (0,0,0,2,10), (0,0,0,3,9),
      (0,0,1,0,11), (0,0,1,1,10), (0,0,2,0,10), (0,1,0,0,11), (0,1,0,1,10)] := by
  have upper : ∀ p q r s e, p ≤ x → q ≤ a → r ≤ b → s ≤ c →
      p+q+r+s+e = 12 → denseOutsideThree (groupedThree p q r s e) ≤ 47646 := by
    intro p q r s e hx ha hb hc hsum
    exact Nat.le_trans (groupedThree_anchor_le x a b c d p q r s e hx ha hb hc (hn.trans hsum.symm)) h
  have hz : x = 0 := by
    by_cases hb : x = 0
    · exact hb
    · exact False.elim ((Nat.not_lt_of_ge (upper 1 0 0 0 11 (Nat.one_le_iff_ne_zero.mpr hb) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) rfl)) A7)
  have he : Triple12Exceptional a b c := by
    rcases triple12_profile_alternative x a b c with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | hh
    · exact False.elim ((Nat.not_lt_of_ge (Nat.le_of_eq hz)) (Nat.lt_of_lt_of_le Nat.zero_lt_one h0))
    · exact False.elim ((Nat.not_lt_of_ge (upper 0 0 0 4 8 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h1 rfl)) A0)
    · exact False.elim ((Nat.not_lt_of_ge (upper 0 0 1 2 9 (Nat.zero_le _) (Nat.zero_le _) h2.1 h2.2 rfl)) A1)
    · exact False.elim ((Nat.not_lt_of_ge (upper 0 0 2 1 9 (Nat.zero_le _) (Nat.zero_le _) h3.1 h3.2 rfl)) A2)
    · exact False.elim ((Nat.not_lt_of_ge (upper 0 0 3 0 9 (Nat.zero_le _) (Nat.zero_le _) h4 (Nat.zero_le _) rfl)) A3)
    · exact False.elim ((Nat.not_lt_of_ge (upper 0 1 0 2 9 (Nat.zero_le _) h5.1 (Nat.zero_le _) h5.2 rfl)) A4)
    · exact False.elim ((Nat.not_lt_of_ge (upper 0 1 1 0 10 (Nat.zero_le _) h6.1 h6.2 (Nat.zero_le _) rfl)) A5)
    · exact False.elim ((Nat.not_lt_of_ge (upper 0 2 0 0 10 (Nat.zero_le _) h7 (Nat.zero_le _) (Nat.zero_le _) rfl)) A6)
    · exact hh
  exact triple12_exceptions_enumerated x a b c d hz hn he

end HammingCover

#print axioms HammingCover.groupedThree_first_certificate
end
