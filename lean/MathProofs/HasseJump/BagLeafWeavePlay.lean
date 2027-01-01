import MathProofs.HasseJump.BagLeafCompact

/-! # Local certificates independent of the directory and the number of rounds -/

namespace HasseJump.Frontier.Detour.Leaf.Port.Interior.Weave
open Finset Guide Discovery

variable {n : ℕ} {c : Config n} {v : Cell n} {s t : Target n}

/-- A finite tree of successful tests, with no list or clock supplied. -/
inductive Plays (c : Config n) : Cell n → Prop where
  | tip {v : Cell n} : test c v .stop = true → Plays c v
  | one {v x : Cell n} : test c v (.one x) = true → Plays c x → Plays c v
  | two {v x y : Cell n} : test c v (.two x y) = true → Plays c x → Plays c y → Plays c v

theorem plays_of_hit {L : List (Cell n)} (m : v ∈ (scan c L).keys) : Plays c v := by
  obtain ⟨d,z,b⟩ := (mem_run (R := system c L)).mp m
  clear m
  induction b with
  | old _ ih => exact ih
  | tip _ p => exact .tip (List.mem_filter.mp p).2
  | one _ p _ ih => exact .one (List.mem_filter.mp p).2 ih
  | two _ p _ _ il ir => exact .two (List.mem_filter.mp p).2 il ir

theorem Plays.support (h : Plays c v) :
    ∃ S : Finset (Cell n), ∀ L : List (Cell n), S ⊆ L.toFinset → v ∈ (scan c L).keys := by
  induction h with
  | @tip v p =>
    refine ⟨{v},fun L sub => closed (system c L) (fired (k := .stop)
      (sub (mem_singleton_self _)) (List.mem_filter.mpr ⟨List.mem_cons_self,p⟩) rfl)⟩
  | @one v x p _ ih =>
    obtain ⟨S,f⟩ := ih
    refine ⟨insert v S,fun L sub => ?_⟩
    have a := f L (fun _ m => sub (mem_insert_of_mem m))
    have j : x ∈ L := List.mem_toFinset.mp (contained (system c L) _ a)
    exact closed (system c L) (fired (k := .one x) (sub (mem_insert_self _ _))
      (List.mem_filter.mpr ⟨one_option j,p⟩) (decide_eq_true a))
  | @two v x y p _ _ il ir =>
    obtain ⟨S,f⟩ := il
    obtain ⟨T,g⟩ := ir
    refine ⟨insert v (S ∪ T),fun L sub => ?_⟩
    have a := f L (fun _ m => sub (mem_insert_of_mem (mem_union_left _ m)))
    have b := g L (fun _ m => sub (mem_insert_of_mem (mem_union_right _ m)))
    have j : x ∈ L := List.mem_toFinset.mp (contained (system c L) _ a)
    have k : y ∈ L := List.mem_toFinset.mp (contained (system c L) _ b)
    exact closed (system c L) (fired (k := .two x y) (sub (mem_insert_self _ _))
      (List.mem_filter.mpr ⟨two_option j k,p⟩) (decide_eq_true ⟨a,b⟩))

theorem compact_iff : v ∈ roots c (Edit.compact c s t) s t ↔
    Plays c v ∧ v.seen = c.localBag ∧ v.fst = some s ∧ v.snd = some t := by
  constructor
  · intro m
    exact ⟨plays_of_hit (mem_filter.mp m).1,(mem_filter.mp m).2⟩
  rintro ⟨p,h⟩
  obtain ⟨S,f⟩ := p.support
  exact Edit.mem_solve.mpr ⟨S.toList,mem_filter.mpr ⟨f _ (by simp),h⟩⟩

end HasseJump.Frontier.Detour.Leaf.Port.Interior.Weave
