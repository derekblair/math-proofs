import MathProofs.HasseJump.BagLeafTraceDirectory

/-! # Enumerating all successful roots with their first labelled trees

Every obtainable root is returned with its own postorder tape. Queries
are repeated over the candidate list, so this proves a polynomial bound
without requiring sharing across different roots.
-/

namespace HasseJump.Frontier.Detour.Leaf.Port.Discovery.Numbered.Program.Local
open HasseTreedepth Param Interior Finset

abbrev Record := Item × List (Item × ℕ)

def root (q : Bundle) (u : Item) :=
  agree u.1.2 q.1.1.1.2 && (decide (u.2.1.1.1.1 = 1) &&
    (decide (u.2.1.2.1.1 = 1) && (query (q,u)).1))

def records (q : Bundle) : List Record :=
  ((generate q).filter (root q)).map fun u => (u,(query (q,u)).2)

variable {n : ℕ} {s t : Target n} {c : Config n} {v : Cell n}

theorem root_code (s : Target n) : (pin s (some s)).1.1 = 1 := by
  rw [pin_code,code,slots]
  cases s <;> simp [parts]

theorem root_iff (m : v ∈ Edit.compact c s t) :
    root (bundle c s t) (item c s t v) = true ↔ v ∈ Edit.solve c s t := by
  have a : (pin s v.fst).1.1 = 1 ↔ v.fst = some s := by
    rw [← root_code s,code_eq (listed m).fst]
  have b : (pin t v.snd).1.1 = 1 ↔ v.snd = some t := by
    rw [← root_code t,code_eq (listed m).snd]
  rw [root,query_eq,Edit.solve,Interior.roots,mem_filter]
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  change agree (names v.seen) (names c.localBag) = true ∧
    (pin s v.fst).1.1 = 1 ∧ (pin t v.snd).1.1 = 1 ∧ _ ↔ _
  rw [(lists_names _).agree (lists_names _),a,b]
  split <;> simp only [and_true,and_false,Bool.false_eq_true] <;> tauto

def record (c : Config n) (s t : Target n) (v : Cell n) : Record :=
  (item c s t v,labelTape (item c s t) ((scan c (Edit.compact c s t)).read v))

theorem mem_records (c : Config n) (s t : Target n) (w : Record) :
    w ∈ records (bundle c s t) ↔
      ∃ v, (∃ L, v ∈ Interior.roots c L s t) ∧ record c s t v = w := by
  rw [records,generate_eq,List.mem_map]
  constructor
  · rintro ⟨u,m,rfl⟩
    obtain ⟨h,ok⟩ := List.mem_filter.mp m
    obtain ⟨v,k,rfl⟩ := List.mem_map.mp h
    have r := (root_iff k).mp ok
    have key := (mem_filter.mp r).1
    refine ⟨v,Edit.mem_solve.mp r,?_⟩
    rw [query_eq,ite_eq_left key]
    rfl
  rintro ⟨v,h,rfl⟩
  have r := Edit.mem_solve.mpr h
  have key := (mem_filter.mp r).1
  have m : v ∈ Edit.compact c s t := List.mem_toFinset.mp
    (contained (system c (Edit.compact c s t)) _ key)
  refine ⟨_,List.mem_filter.mpr ⟨List.mem_map.mpr ⟨_,m,rfl⟩,(root_iff m).mpr r⟩,?_⟩
  rw [query_eq,ite_eq_left key]
  rfl

theorem records_iff (c : Config n) (s t : Target n) :
    records (bundle c s t) ≠ [] ↔ ∃ L v, v ∈ Interior.roots c L s t := by
  constructor
  · intro ne
    obtain ⟨w,m⟩ := List.exists_mem_of_ne_nil _ ne
    obtain ⟨v,⟨L,h⟩,_⟩ := (mem_records _ _ _ _).mp m
    exact ⟨L,v,h⟩
  rintro ⟨L,v,h⟩
  exact List.ne_nil_of_mem ((mem_records _ _ _ _).mpr ⟨_,⟨L,h⟩,rfl⟩)

theorem record_tree (c : Config n) (s t : Target n) (v : Cell n) :
    unpack (record c s t v).2 =
      some (renameTree (item c s t) ((scan c (Edit.compact c s t)).read v)) :=
  unpack_eq _ _

set_option synthInstance.maxSize 1024

variable {M : CostModel}

theorem pts_root : PTS M fun q : Bundle × Item => root q.1 q.2 :=
  (pts_agree PTS.snd.fst'.snd' PTS.fst.fst'.fst'.fst'.snd').and'
    ((PTS.eq' PTS.snd.snd'.fst'.fst'.fst'.fst' (PTS.const 1)).and'
      ((PTS.eq' PTS.snd.snd'.fst'.snd'.fst'.fst' (PTS.const 1)).and' pts_query.fst'))

theorem pts_records : PTS M records :=
  PTS.map₂ (F := fun q u => (u,(query (q,u)).2)) (PTS.filter₂ (P := root) pts_generate pts_root)
    (PTS.snd.pair pts_query.snd')

theorem records_time (M : CostModel) :
    ∃ τ, M.Runs records τ ∧ PolyIn τ csize := (pts_records (M := M)).1

end HasseJump.Frontier.Detour.Leaf.Port.Discovery.Numbered.Program.Local
