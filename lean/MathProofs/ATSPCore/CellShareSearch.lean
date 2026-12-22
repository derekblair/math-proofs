import MathProofs.ATSPCore.CellShare
import MathProofs.ATSPCore.CellTreePrograms

/-! The recognition search with one shared engine. The search of `CellSearch`
evaluates its engine once per depth, on the data and the retained set of that
depth, so its code holds one copy of the engine's gates per depth. Here the
engine is the body of a shared command: its parameters are the retained set
and the answer row, and the call at depth `j` binds them to the rows of depth
`j`. Inlined, the shared search is exactly `searchCmd` (`share_search`), so the
run, the steps and the cells of `cell_search_run` apply unchanged. Stored, its
main command has at most `(d+1)(26n+42)+2n+4` nodes, with no engine gate, and
its body `2g+2n+3` (`shareSearch_size`, `searchBody_size`), against
`(d+1)(2g+24n+43)+2n+4` for the search itself; both are laid out and so
assembled within the sixth power of their dimensions (`sLaidOut_search`), and
the two written images determine the search. -/
noncomputable section
namespace ATSPCore.Cells
open Finset Circuit
open scoped Classical

variable {X V : Type} [Fintype V]

local notation "n₀" => Fintype.card V

section Program
variable (o : Emit.Order V) (c : Net (X ⊕ V) V)

/-- The engine as a body: its parameters are the retained set (`inl`) and the
answer row (`inr`); the data, the registers and the zero are the search's own. -/
def searchBody : Cmd ((V ⊕ V) ⊕ Slot X V) :=
  netCmd (.inr .zero) (Sum.elim (fun x => .inr (.input x)) fun v => .inl (.inl v))
    (fun t => .inr (.tape t)) c o.items fun v => .inl (.inr v)

/-- The binding of the call at depth `j`: the retained set and the answer row of that depth. -/
def searchBind (j : ℕ) : V ⊕ V → Slot X V := Sum.elim (.mask j) (.out j)

/-- The call at depth `j` is the engine of depth `j`. -/
theorem fire_share (j : ℕ) :
    (searchBody o c).rename (SCmd.bind (searchBind j)) = fireAt o c j := by
  rw [searchBody, rename_netCmd]
  unfold fireAt
  congr 1
  funext x
  cases x <;> rfl

/-- A node with the engine called. -/
def nodeS (j : ℕ) (next : SCmd (Slot X V) Unit (V ⊕ V)) : SCmd (Slot X V) Unit (V ⊕ V) :=
  .seq (.call () (searchBind j))
    (.seq (.ofCmd (orInto (.bad j) o.items (.out j))) (.test (.bad j) next (.ofCmd (reportAt o j))))

/-- The step of the scan at depth `j+1` around a shared child. -/
def stepS (j : ℕ) (child : SCmd (Slot X V) Unit (V ⊕ V)) : SCmd (Slot X V) Unit (V ⊕ V) :=
  .seq (.ofCmd (pickAt (X := X) o (j+1)))
  (.seq (.ofCmd (each o.items fun v => .gate (· && ·) (.cur (j+1) v) (.out (j+1) v) (.both (j+1) v)))
  (.seq (.ofCmd (orInto (.hit (j+1)) o.items (.both (j+1))))
  (.seq (.ofCmd (each o.items fun v =>
      .gate (fun p q => p && !q) (.wait (j+1) v) (.cur (j+1) v) (.wait (j+1) v)))
  (.seq (.test (.hit (j+1))
      (.seq (.ofCmd (each o.items fun v =>
        .gate (fun p q => p && !q) (.mask (j+1) v) (.cur (j+1) v) (.mask j v))) child) .nop)
    (.ofCmd (goAt (X := X) o (j+1)))))))

/-- The scan at depth `j+1` around a shared child. -/
def scanS (j : ℕ) (child : SCmd (Slot X V) Unit (V ⊕ V)) : SCmd (Slot X V) Unit (V ⊕ V) :=
  .seq (.ofCmd (each o.items fun v => put true (.wait (j+1) v)))
    (.seq (.ofCmd (goAt (X := X) o (j+1))) (.loop o.items.length (.go (j+1)) (stepS o j child)))

/-- The shared search at depth `j`. -/
def levelS : ℕ → SCmd (Slot X V) Unit (V ⊕ V)
  | 0 => nodeS o 0 .nop
  | j+1 => nodeS o (j+1) (scanS o j (levelS j))

/-- The shared search: clear the flag, retain every label and search to depth `d`. -/
def shareSearch (d : ℕ) : SCmd (Slot X V) Unit (V ⊕ V) :=
  .seq (.ofCmd (put false .found)) (.seq (.ofCmd (each o.items fun v => put true (.mask d v))) (levelS o d))

theorem level_share (j : ℕ) : (levelS (X := X) o j).inline (fun _ => searchBody o c) = levelAt o c j := by
  induction j with
  | zero => simp [levelS, nodeS, levelAt, nodeAt, SCmd.inline, fire_share]
  | succ j ih =>
      simp [levelS, nodeS, scanS, stepS, levelAt, nodeAt, scanAt, stepAt, SCmd.inline, fire_share, ih]

/-- Inlined, the shared search is the recognition search. -/
theorem share_search (d : ℕ) : (shareSearch (X := X) o d).inline (fun _ => searchBody o c) = searchCmd o c d := by
  simp [shareSearch, searchCmd, SCmd.inline, level_share]

lemma calls_levelS (j : ℕ) : (levelS (X := X) o j).calls = j + 1 := by
  induction j with
  | zero => simp [levelS, nodeS, SCmd.calls]
  | succ j ih => simp [levelS, nodeS, scanS, stepS, SCmd.calls, ih]; omega

/-- One call per depth. -/
lemma calls_shareSearch (d : ℕ) : (shareSearch (X := X) o d).calls = d + 1 := by
  simp [shareSearch, SCmd.calls, calls_levelS]

/-- The body has the engine's nodes once. -/
lemma searchBody_size : (searchBody (X := X) o c).size = 2 * c.ops.length + 2 * n₀ + 3 := by
  rw [searchBody, size_net, o.count]

end Program

/-- The node bound of the stored shared search. -/
def shareCode (n d : ℕ) : ℕ := (d + 1) * (26 * n + 42) + 2 * n + 4

section Resources
variable (o : Emit.Order V) {c : Net (X ⊕ V) V}

/-- The main command of the shared search keeps no engine gate: its size does
not depend on the engine. -/
theorem shareSearch_size (c : Net (X ⊕ V) V) (d : ℕ) :
    ((shareSearch (X := X) o d).enc (Emit.Order.sum o o).items).size ≤ shareCode n₀ d := by
  have e := SCmd.size_enc (Emit.Order.sum o o).items (fun _ => searchBody o c) (shareSearch (X := X) o d)
  rw [SCmd.bodyNodes_const, calls_shareSearch, share_search, searchBody_size, (Emit.Order.sum o o).count,
    Fintype.card_sum] at e
  have b := search_code o c d
  unfold shareCode
  nlinarith

/-- The shared search names the cells the search may. -/
theorem shareSearch_uses (d : ℕ) :
    (shareSearch (X := X) o d).Uses (Allowed c.ops.length d) := by
  have hn (j : ℕ) (k : ℕ) (hk : k ≤ j) (next : SCmd (Slot X V) Unit (V ⊕ V))
      (h : next.Uses (Allowed c.ops.length j)) (hj : j ≤ k) :
      (nodeS o k next).Uses (Allowed c.ops.length j) := by
    refine ⟨fun x => ?_, ?_⟩
    · cases x <;> simp [searchBind, Allowed, hk]
    · exact ⟨SCmd.uses_ofCmd (by simp [orInto, put, Cmd.Uses, Allowed, hk]),
        by simp [Allowed, hk], h, SCmd.uses_ofCmd (by simp [reportAt, put, copy, Cmd.Uses, Allowed, hk])⟩
  have hl : ∀ j, (levelS (X := X) o j).Uses (Allowed c.ops.length j) := by
    intro j
    induction j with
    | zero => exact hn 0 0 le_rfl .nop trivial le_rfl
    | succ j ih =>
        have ih' : (levelS (X := X) o j).Uses (Allowed c.ops.length (j+1)) := by
          have := ih
          clear ih
          revert this
          generalize levelS (X := X) o j = m
          intro h
          induction m with
          | nop => trivial
          | gate f a b c => exact ⟨allowed_succ h.1, allowed_succ h.2.1, allowed_succ h.2.2⟩
          | seq p q ihp ihq => exact ⟨ihp h.1, ihq h.2⟩
          | test a p q ihp ihq => exact ⟨allowed_succ h.1, ihp h.2.1, ihq h.2.2⟩
          | loop k a p ih => exact ⟨allowed_succ h.1, ih h.2⟩
          | call i ρ => exact fun x => allowed_succ (h x)
        refine hn (j+1) (j+1) le_rfl _ ?_ le_rfl
        refine ⟨SCmd.uses_ofCmd (by simp [put, Cmd.Uses, Allowed]),
          SCmd.uses_ofCmd (by simp [goAt, orInto, put, Cmd.Uses, Allowed]), by simp [Allowed], ?_⟩
        refine ⟨SCmd.uses_ofCmd (by simp [pickAt, put, Cmd.Uses, Allowed]),
          SCmd.uses_ofCmd (by simp [Cmd.Uses, Allowed]),
          SCmd.uses_ofCmd (by simp [orInto, put, Cmd.Uses, Allowed]),
          SCmd.uses_ofCmd (by simp [Cmd.Uses, Allowed]), ⟨by simp [Allowed], ⟨?_, ih'⟩, trivial⟩,
          SCmd.uses_ofCmd (by simp [goAt, orInto, put, Cmd.Uses, Allowed])⟩
        exact SCmd.uses_ofCmd (by simp [Cmd.Uses, Allowed])
  exact ⟨SCmd.uses_ofCmd (by simp [put, Cmd.Uses, Allowed]),
    SCmd.uses_ofCmd (by simp [put, Cmd.Uses, Allowed]), hl d⟩

end Resources
end ATSPCore.Cells

/-! ### Layout of the shared search -/

namespace ATSPCore.Build
open Finset Circuit ATSPCore.Cells
open scoped Classical

/-- The room bound of the stored main command: the search's room and one flag
per parameter and the call flag. -/
def shareRoomBound (x n g d : ℕ) : ℕ := x + ((g + n + 2 + (d + 1) * (5 * n + 4)) + (2 * n + 1))

/-- The room bound of the body: the data, the parameters, the registers and the
shared cells of one depth. -/
def bodyRoomBound (x n g : ℕ) : ℕ := x + (2 * n + (g + n + 2 + (5 * n + 4)))

variable {X V : Type} [Fintype V] [DecidableEq V] [Fintype X] [DecidableEq X]
  {c : Net (X ⊕ V) V} {d g : ℕ} (o : Emit.Order V)

lemma share_outside (hg : c.ops.length ≤ g) (d : ℕ) :
    (((shareSearch (X := X) o d).enc (Emit.Order.sum o o).items).cells \
        (searchInputs X V).image Sum.inl).card ≤
      (g + Fintype.card V + 2 + (d + 1) * (5 * Fintype.card V + 4)) + (2 * Fintype.card V + 1) := by
  have u := SCmd.uses_enc (Emit.Order.sum o o).items (shareSearch_uses (c := c) o d)
  have sub : ((shareSearch (X := X) o d).enc (Emit.Order.sum o o).items).cells \
      (searchInputs X V).image Sum.inl ⊆
      (room c.ops.length d : Finset (Slot X V)).image Sum.inl ∪ univ.image Sum.inr := by
    intro z hz
    obtain ⟨h1, h2⟩ := mem_sdiff.mp hz
    have q := u.cells z h1
    rcases z with a | p
    · refine mem_union_left _ (mem_image_of_mem _ (mem_room q fun i e => h2 ?_))
      subst e
      exact mem_image_of_mem _ (mem_image_of_mem _ (mem_univ _))
    · exact mem_union_right _ (mem_image_of_mem _ (mem_univ _))
  refine (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add ?_ ?_))
  · refine card_image_le.trans ((card_room _ d).trans ?_)
    omega
  · refine card_image_le.trans (le_of_eq ?_)
    simp [Fintype.card_sum]
    omega

lemma body_outside (hg : c.ops.length ≤ g) :
    ((searchBody o c).cells \ (searchInputs X V).image Sum.inr).card ≤
      2 * Fintype.card V + (g + Fintype.card V + 2 + (5 * Fintype.card V + 4)) := by
  have u : (searchBody o c).Uses (Sum.elim (fun _ => True) (Allowed c.ops.length 0)) :=
    uses_net (by simp [Allowed]) (fun i => by cases i <;> simp [Allowed])
      (fun t ht => by simpa [Allowed] using ht) (fun _ => trivial)
  have sub : (searchBody o c).cells \ (searchInputs X V).image Sum.inr ⊆
      univ.image Sum.inl ∪ (room c.ops.length 0 : Finset (Slot X V)).image Sum.inr := by
    intro z hz
    obtain ⟨h1, h2⟩ := mem_sdiff.mp hz
    have q := u.cells z h1
    rcases z with p | a
    · exact mem_union_left _ (mem_image_of_mem _ (mem_univ _))
    · refine mem_union_right _ (mem_image_of_mem _ (mem_room q fun i e => h2 ?_))
      subst e
      exact mem_image_of_mem _ (mem_image_of_mem _ (mem_univ _))
  refine (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add ?_ ?_))
  · refine card_image_le.trans (le_of_eq ?_)
    simp [Fintype.card_sum]
    omega
  · refine card_image_le.trans ((card_room _ 0).trans ?_)
    omega

/-- The shared search is laid out: its main command, with one call per depth
and no engine gate, within `shareRoomBound`, `shareCode` and the label count;
its body, the engine once, within `bodyRoomBound`, `2g+2n+3` and the label
count. So both are assembled within the sixth power of their dimensions
(`SLaidOut.assemble`), and the written images determine the search
(`SLaidOut.unique`, `share_search`). -/
theorem sLaidOut_search (hg : c.ops.length ≤ g) :
    SLaidOut (Emit.Order.sum o o).items (shareSearch (X := X) o d) (fun _ => searchBody o c)
      (shareRoomBound (Fintype.card X) (Fintype.card V) g d) (shareCode (Fintype.card V) d)
      (Fintype.card V) (bodyRoomBound (Fintype.card X) (Fintype.card V) g)
      (2 * g + 2 * Fintype.card V + 3) (Fintype.card V) := by
  refine ⟨laidOut_room _ _ _ _ _ _ (card_image_le.trans (card_searchInputs X V))
      (share_outside o hg d) (shareSearch_size o c d) ?_,
    fun _ => laidOut_room _ _ _ _ _ _ (card_image_le.trans (card_searchInputs X V))
      (body_outside o hg) (by rw [searchBody_size]; omega) ?_⟩
  · have t := SCmd.top_enc (Emit.Order.sum o o).items (fun _ => searchBody o c) (shareSearch (X := X) o d)
    rw [share_search] at t
    have t2 := search_top (X := X) (c := c) o d
    have t3 := top_le_pow (Fintype.card V)
    omega
  · have t : (searchBody (X := X) o c).top = 0 := Cmd.top_net _ _ _ _ _ _ _ _
    rw [t]
    exact Nat.zero_le _

/-- The written images of the stored main command and of the body determine the
recognition search among the shared commands and bodies within the same bounds. -/
theorem share_search_unique (hg : c.ops.length ≤ g) :
    ∃ S : Finset (Slot X V ⊕ (Unit ⊕ (V ⊕ V))),
      S.card ≤ shareRoomBound (Fintype.card X) (Fintype.card V) g d ∧
    ∃ Sb : Unit → Finset ((V ⊕ V) ⊕ Slot X V),
      (∀ i, (Sb i).card ≤ bodyRoomBound (Fintype.card X) (Fintype.card V) g) ∧
      ∀ s : Store (TRoom (shareCode (Fintype.card V) d) (Nat.clog 2 (S.card + 1)) (Fintype.card V) S.card),
        (∀ x, s (.inl x) = treeBlueprint _ _ _ (cellIndex S)
          ((shareSearch (X := X) o d).enc (Emit.Order.sum o o).items) x) →
      ∀ sb : (i : Unit) → Store (TRoom (2 * g + 2 * Fintype.card V + 3)
          (Nat.clog 2 ((Sb i).card + 1)) (Fintype.card V) (Sb i).card),
        (∀ i x, sb i (.inl x) = treeBlueprint _ _ _ (cellIndex (Sb i)) (searchBody o c) x) →
        ∃ (s' : Store (TRoom (shareCode (Fintype.card V) d) (Nat.clog 2 (S.card + 1)) (Fintype.card V)
            S.card))
          (sb' : (i : Unit) → Store (TRoom (2 * g + 2 * Fintype.card V + 3)
            (Nat.clog 2 ((Sb i).card + 1)) (Fintype.card V) (Sb i).card)),
          (∀ y, s' (.inr y) = treeImage _ _ (lineCell S)
            ((shareSearch (X := X) o d).enc (Emit.Order.sum o o).items) y) ∧
          (∀ i y, sb' i (.inr y) = treeImage _ _ (lineCell (Sb i)) (searchBody o c) y) ∧
          ∀ (m'' : SCmd (Slot X V) Unit (V ⊕ V)) (b'' : Unit → Cmd ((V ⊕ V) ⊕ Slot X V)),
            (m''.enc (Emit.Order.sum o o).items).cells ⊆ S →
            (m''.enc (Emit.Order.sum o o).items).size ≤ shareCode (Fintype.card V) d →
            (m''.enc (Emit.Order.sum o o).items).top ≤ 2 ^ Fintype.card V →
            (∀ i, (b'' i).cells ⊆ Sb i) → (∀ i, (b'' i).size ≤ 2 * g + 2 * Fintype.card V + 3) →
            (∀ i, (b'' i).top ≤ 2 ^ Fintype.card V) →
            treeImage _ _ (lineCell S) (m''.enc (Emit.Order.sum o o).items) = (fun y => s' (.inr y)) →
            (∀ i, treeImage _ _ (lineCell (Sb i)) (b'' i) = (fun y => sb' i (.inr y))) →
            m''.inline b'' = searchCmd o c d := by
  rw [← share_search o c d]
  exact (sLaidOut_search o hg).unique (Emit.Order.sum o o).full

end ATSPCore.Build
