import MathProofs.HasseJump.BagLeafInteriorTree

/-! # Evaluating an explicit rule table on numbered states

Each row contains a state number followed by the alternatives for its
children. Duplicates in the supplied list do not affect membership.
The cost of generating the list is separate.
-/

namespace HasseJump.Frontier.Detour.Leaf.Port.Discovery.Numbered
open Finset

abbrev Line := ℕ × List (List ℕ)
abbrev Table := List Line

def accepts (prev : List ℕ) (q : Line) : Bool :=
  decide (q.1 ∈ prev) || q.2.any fun ks => ks.all fun j => decide (j ∈ prev)

def step (T : Table) (prev : List ℕ) := (T.filter (accepts prev)).map Prod.fst

def evaluate (T : Table) (d : ℕ) := (step T)^[d] []

variable {α : Type} [DecidableEq α] {R : System α} {tag : α → ℕ}
  {vs : List α} {v : α} {prev : List ℕ} {S : Finset α}

def children (tag : α → ℕ) : Kids α → List ℕ
  | .stop => []
  | .one x => [tag x]
  | .two x y => [tag x,tag y]

def line (R : System α) (tag : α → ℕ) (v : α) : Line :=
  (tag v, (R.rules v).map (children tag))

def encode (R : System α) (tag : α → ℕ) (vs : List α) : Table :=
  vs.map (line R tag)

theorem all_iff (agree : ∀ x, tag x ∈ prev ↔ x ∈ S) (k : Kids α) :
    ((children tag k).all fun j => decide (j ∈ prev)) = true ↔ k.enabled S = true := by
  cases k <;> simp [children,Kids.enabled,agree]

theorem pick_iff :
    (pick R S v).isSome = true ↔ ∃ k ∈ R.rules v, k.enabled S = true := by
  unfold pick
  cases e : (R.rules v).find? (Kids.enabled S) with
  | none =>
    constructor
    · intro h
      cases h
    rintro ⟨k,m,ok⟩
    exact (List.find?_eq_none.mp e k m ok).elim
  | some k =>
    exact ⟨fun _ => ⟨k,List.mem_of_find?_eq_some e,List.find?_some e⟩,fun _ => rfl⟩

theorem accepts_iff (agree : ∀ x, tag x ∈ prev ↔ x ∈ S) :
    accepts prev (line R tag v) = true ↔ v ∈ S ∨ (pick R S v).isSome = true := by
  simp only [accepts,line,Bool.or_eq_true,decide_eq_true_eq,agree,List.any_eq_true,pick_iff]
  apply or_congr Iff.rfl
  constructor
  · rintro ⟨xs,h,ok⟩
    obtain ⟨k,m,rfl⟩ := List.mem_map.mp h
    exact ⟨k,m,(all_iff agree k).mp ok⟩
  rintro ⟨k,m,ok⟩
  exact ⟨_,List.mem_map.mpr ⟨k,m,rfl⟩,(all_iff agree k).mpr ok⟩

theorem evaluate_iff (inj : ∀ x ∈ vs, ∀ y, tag x = tag y → x = y) (pool : vs.toFinset = R.pool)
    (d : ℕ) (v : α) :
    tag v ∈ evaluate (encode R tag vs) d ↔ v ∈ (run R d).keys := by
  induction d generalizing v with
  | zero => simp [evaluate,run]
  | succ d ih =>
    let T := encode R tag vs
    have eq : evaluate T (d+1) = step T (evaluate T d) := Function.iterate_succ_apply' _ _ _
    rw [eq,step,List.mem_map]
    change _ ↔ v ∈ (run R d).keys ∪ add R (run R d).keys
    constructor
    · rintro ⟨q,h,ht⟩
      obtain ⟨m,ok⟩ := List.mem_filter.mp h
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp m
      have same : x = v := inj x hx v ht
      subst x
      rcases (accepts_iff ih).mp ok with old | new
      · exact mem_union_left _ old
      exact mem_union_right _ (mem_filter.mpr ⟨pool ▸ List.mem_toFinset.mpr hx,new⟩)
    intro h
    have m := contained R (d+1) h
    have hv : v ∈ vs := List.mem_toFinset.mp (pool.symm ▸ m)
    refine ⟨line R tag v,List.mem_filter.mpr
      ⟨List.mem_map.mpr ⟨v,hv,rfl⟩,(accepts_iff ih).mpr ?_⟩,rfl⟩
    rcases mem_union.mp h with z | z
    · exact .inl z
    unfold add at z
    exact .inr (mem_filter.mp z).2

def compile {n : ℕ} (c : Interior.Config n) (L : List (Interior.Cell n)) :=
  encode (Interior.system c L) (fun x => L.idxOf x) L

theorem interior_iff {n : ℕ} (c : Interior.Config n) (L : List (Interior.Cell n))
    (x : Interior.Cell n) :
    L.idxOf x ∈ evaluate (compile c L) L.toFinset.card ↔
      ∃ j w, Builds (Interior.system c L) j x w :=
  (evaluate_iff (R := Interior.system c L) (vs := L) (tag := fun v => L.idxOf v)
    (fun _ m _ => (List.idxOf_inj m).mp) rfl L.toFinset.card x).trans mem_run

end HasseJump.Frontier.Detour.Leaf.Port.Discovery.Numbered
