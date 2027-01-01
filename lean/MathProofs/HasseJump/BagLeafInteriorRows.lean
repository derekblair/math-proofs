import MathProofs.HasseJump.BagLeafInteriorRead

/-! # Shortening throughout an interior read preserves every target row

Keep the rounded loads but never shorten the outgoing target. For any
symmetric test graph the resulting table equals the table of the
stored record, even after many unary and branching steps.
-/

namespace HasseJump.Frontier.Detour.Leaf.Port.Interior
open Finset Discovery

variable {n d : ℕ} {c : Config n} {pool : List (Cell n)} {v x y : Cell n}
  {k : Kids (Cell n)} {t : Discovery.Tree (Cell n)}
  {p q a b : Target n} {C : Area n} {i : ℕ}

def SameRows (p q : Target n) :=
  ∀ (G : Fin n → Fin n → Bool), (∀ u w, G u w = G w u) → ∀ U A K,
    targetRows G U A K p = targetRows G U A K q

theorem SameRows.refl (p : Target n) : SameRows p p := fun _ _ _ _ _ => rfl

theorem SameRows.fork (l : SameRows p a) (r : SameRows q b) :
    SameRows (.fork C i p q) (.fork C i a b) := by
  intro G sym U A K
  have hl := l G sym U A K
  have hr := r G sym U A K
  exact Subset.antisymm (fork_le sym le_rfl hl.subset hr.subset)
    (fork_le sym le_rfl hl.symm.subset hr.symm.subset)

def place (c : Config n) (v x y : Cell n) (p q : Target n) :=
  expandAt (v.bag ∩ c.outgoing) (amountOut c v)
    (if active v.bag c.outgoing x then some p else none)
    (if active v.bag c.outgoing y then some q else none)

theorem place_rows (l : SameRows p x.out.target) (r : SameRows q y.out.target) :
    SameRows (place c v x y p q) (rawTarget c v x y) := by
  by_cases h : active v.bag c.outgoing x = true
  · by_cases j : active v.bag c.outgoing y = true
    · simp only [place,rawTarget,keep,ite_eq_left h,ite_eq_left j,Option.map_some,expandAt]
      exact l.fork r
    simp only [place,rawTarget,keep,ite_eq_left h,ite_eq_right j,Option.map_some,Option.map_none,expandAt]
    exact l.fork (.refl _)
  by_cases j : active v.bag c.outgoing y = true
  · simp only [place,rawTarget,keep,ite_eq_left j,ite_eq_right h,Option.map_some,Option.map_none,expandAt]
    exact r.fork (.refl _)
  simp only [place,rawTarget,keep,ite_eq_right h,ite_eq_right j,Option.map_none]
  exact .refl _

theorem rule_rows (m : k ∈ (system c pool).rules v)
    (l : Ready c.price c.cap (left k).out) (r : Ready c.price c.cap (right k).out)
    (a : SameRows p (left k).out.target) (b : SameRows q (right k).out.target) :
    SameRows (place c v (left k) (right k) p q) v.out.target := by
  intro G sym U A K
  obtain ⟨_,up,down⟩ := output_spec m l r
  exact (place_rows (c := c) (v := v) a b G sym U A K).trans
    (Subset.antisymm (up.rows sym) (down.rows sym))

def label : Discovery.Tree (Cell n) → Cell n
  | .tip z | .one z _ | .two z _ _ => z

theorem label_eq (h : Builds (system c pool) d v t) : label t = v := by
  induction h with
  | old _ ih => exact ih
  | tip | one | two => rfl

def unshortened (c : Config n) : Discovery.Tree (Cell n) → Target n
  | .tip z => place c z blank blank blank.out.target blank.out.target
  | .one z g => place c z (label g) blank (unshortened c g) blank.out.target
  | .two z g h => place c z (label g) (label h) (unshortened c g) (unshortened c h)

theorem unshortened_rows (h : Builds (system c pool) d v t) :
    SameRows (unshortened c t) v.out.target := by
  induction h with
  | old _ ih => exact ih
  | tip _ m =>
    rw [unshortened]
    exact rule_rows (k := .stop) (p := blank.out.target) (q := blank.out.target) m
      (blank_ready c) (blank_ready c) (.refl _) (.refl _)
  | @one _ _ u g _ m l ih =>
    rw [unshortened,label_eq l]
    exact rule_rows (k := .one u) (p := unshortened c g) (q := blank.out.target) m
      (output_ready l) (blank_ready c) ih (.refl _)
  | @two _ _ u w g f _ m l r il ir =>
    rw [unshortened,label_eq l,label_eq r]
    exact rule_rows (k := .two u w) (p := unshortened c g) (q := unshortened c f) m
      (output_ready l) (output_ready r) il ir

theorem unshortened_roots (hit : v ∈ (scan c pool).keys)
    {G : Fin n → Fin n → Bool} (sym : ∀ u w, G u w = G w u) (U A : Area n) (K : ℕ) :
    Leaf.roots G U A K (unshortened c ((scan c pool).read v)) =
      Leaf.roots G U A K v.out.target := by
  have h : Builds (system c pool) pool.toFinset.card v ((scan c pool).read v) :=
    read_builds hit
  rw [Leaf.roots,Leaf.roots,unshortened_rows h G sym U A K]

end HasseJump.Frontier.Detour.Leaf.Port.Interior
