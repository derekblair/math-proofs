import MathProofs.HasseJump.BagLeafPack

/-! # Generating outgoing groups from mask edits

A unit of budget is either one change to the current mask, a
terminal letter, or a nonterminal word with its arity. Split the
remaining budget before enumerating an ordered pair. Lists may
contain duplicates and malformed records. Only a successful rule
can insert one in the closure.
-/

namespace HasseJump.Frontier.Detour.Leaf.Port.Interior.Edit
open Finset Slack Discovery

variable {n d j i : ℕ} {c : Config n} {C D : Area n} {p : Head n}

def moves (S C : Area n) :=
  let xs := S.sort (· ≤ ·)
  xs.map (fun z => insert z C) ++ xs.map C.erase

theorem move_sub {S : Area n} (sub : C ⊆ S) (m : D ∈ moves S C) : D ⊆ S := by
  rcases List.mem_append.mp m with a | a
  · obtain ⟨x,h,rfl⟩ := List.mem_map.mp a
    exact insert_subset (mem_sort _ |>.mp h) sub
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp a
  exact (erase_subset _ _).trans sub

theorem move_closer {S : Area n} (a : C ⊆ S) (b : D ⊆ S) (ne : C ≠ D) :
    ∃ E ∈ moves S C, gap E D < gap C D := by
  by_cases h : C ⊆ D
  · obtain ⟨x,m,no⟩ := not_subset.mp (show ¬ D ⊆ C from fun f => ne (Subset.antisymm h f))
    refine ⟨insert x C,List.mem_append_left _ (List.mem_map.mpr
      ⟨x,(mem_sort _).mpr (b m),rfl⟩),?_⟩
    have e : D \ insert x C = (D \ C).erase x := by ext; simp; tauto
    have less := card_erase_add_one (mem_sdiff.mpr ⟨m,no⟩)
    rw [gap,gap,e,sdiff_eq_empty_iff_subset.mpr (insert_subset m h),
      sdiff_eq_empty_iff_subset.mpr h,card_empty]
    omega
  obtain ⟨x,m,no⟩ := not_subset.mp h
  refine ⟨C.erase x,List.mem_append_right _ (List.mem_map.mpr
    ⟨x,(mem_sort _).mpr (a m),rfl⟩),?_⟩
  have e : C.erase x \ D = (C \ D).erase x := by ext; simp; tauto
  have f : D \ C.erase x = D \ C := by
    ext y
    by_cases eq : y = x
    · simp [eq,no]
    simp [eq]
  have less := card_erase_add_one (mem_sdiff.mpr ⟨m,no⟩)
  rw [gap,gap,e,f]
  omega

def letters (c : Config n) (C : Area n) :=
  (loads (c.price C) (c.cap-C.card)).sort (· ≤ ·)

def groups (c : Config n) (C : Area n) :=
  (sparse (c.price C) (c.cap-C.card)).sort (· ≤ ·)

def assemble (C : Area n) (w : List ℕ) (L R : List (Head n)) :=
  L.flatMap fun l => R.map fun r => Head.fork C w l.target r.target

def stage (c : Config n) (C : Area n) (d : ℕ) (prev : Area n → ℕ → List (Head n)) :=
  (letters c C).map (Head.tip C) ++
    (moves c.outgoing C).flatMap (fun E => prev E d) ++
    (groups c C).flatMap fun w =>
      (prev C d).map (fun l => Head.fork C w l.target (.tip ∅ 0)) ++
      (List.range (d+1)).flatMap fun k => assemble C w (prev C k) (prev C (d-k))

def generate (c : Config n) : ℕ → Area n → ℕ → List (Head n)
  | 0, _, _ | _+1, _, 0 => []
  | fuel+1, C, d+1 => stage c C d (generate c fuel)

theorem generated (h : Packed c p i) (sub : C ⊆ c.outgoing)
    (size : i + gap C (mask p) ≤ d) (fuel : d ≤ j) : p ∈ generate c j C d := by
  induction j generalizing d i p C with
  | zero =>
    have pos : 1 ≤ i := by cases h <;> omega
    omega
  | succ j ih =>
    cases d with
    | zero =>
      have pos : 1 ≤ i := by cases h <;> omega
      omega
    | succ d =>
      rw [generate,stage]
      by_cases eq : C = mask p
      · subst C
        rw [gap_self,Nat.add_zero] at size
        cases h with
        | tip _ ok =>
          exact List.mem_append_left _ (List.mem_append_left _
            (List.mem_map.mpr ⟨_,(mem_sort _).mpr ok.2,rfl⟩))
        | one _ ok l b =>
          rw [mask] at sub
          have step := ih l sub (d := d) (by omega) (by omega)
          exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨_,(mem_sort _).mpr ok.2,
            List.mem_append_left _ (List.mem_map.mpr ⟨_,step,rfl⟩)⟩)
        | @two D w l r a b _ _ ok left right both =>
          rw [mask] at sub
          let k := a + gap D (mask l)
          have small : k ≤ d := by unfold k; omega
          have ml := ih left sub (d := k) le_rfl (by omega)
          have mr := ih right sub (d := d-k) (by unfold k; omega) (by omega)
          exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨_,(mem_sort _).mpr ok.2,
            List.mem_append_right _ (List.mem_flatMap.mpr ⟨k,List.mem_range.mpr (by omega),
              List.mem_flatMap.mpr ⟨_,ml,List.mem_map.mpr ⟨_,mr,rfl⟩⟩⟩)⟩)
      obtain ⟨E,m,less⟩ := move_closer sub h.sub eq
      exact List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr
        ⟨E,m,ih h (move_sub sub m) (by omega) (by omega)⟩))

def heads (c : Config n) := generate c (budget c.outgoing) ∅ (budget c.outgoing)

theorem mem_heads {pool : List (Cell n)} {v : Cell n} {t : Discovery.Tree (Cell n)}
    (h : Builds (system c pool) d v t) : v.out ∈ heads c :=
  generated (pack h) (empty_subset _) (by rw [(bounded h).face]; exact room_bound _ _) le_rfl

end HasseJump.Frontier.Detour.Leaf.Port.Interior.Edit
