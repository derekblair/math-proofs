import MathProofs.Erdos151.RamseyCutFamily

/-! A sequential certificate for larger families. Each natural encodes
a target index and one slot per target vertex. Pair the certificates
with the search outputs in order, avoiding a scan through all records
for each output. Only matchesOrder gives the numbering mathematical
meaning. -/
open Finset
namespace Erdos151.ActiveCuts.RowMasks.CutSearch.PackedCuts

open Slot

def unpack (q n code : ℕ) : List Slot :=
  (List.range n).map fun j =>
    let i := (code >>> (5*j)) % 32
    if i < q then inner i else if i+1 = n then root else spoke (i-q)

def fits (g : List ℕ) (n : ℕ) (gs : Family) (xs : List ℕ) (code : ℕ) : Bool :=
  let i := code % 1024
  let target := gs.getD i []
  (decide (i < gs.length) && decide (target.length = n)) &&
    matchesOrder g xs target (unpack g.length n (code / 1024))

def aligned (g : List ℕ) (n : ℕ) (gs : Family) : List (List ℕ) → List ℕ → Bool
  | [], [] => true
  | xs :: more, c :: rest => fits g n gs xs c && aligned g n gs more rest
  | _, _ => false

def verify (g : List ℕ) (k d t n : ℕ) (gs : Family) (cs : List ℕ) :=
  aligned g n gs (completions g k d t) cs

variable {base gs : Family} {k d t n q c e : ℕ} {g cs xs : List ℕ}

theorem lookup {ls : List (List ℕ)} (ok : aligned g n gs ls cs = true) (m : xs ∈ ls) :
    ∃ target ∈ gs, target.length = n ∧ ∃ order, matchesOrder g xs target order = true := by
  induction ls generalizing cs with
  | nil => exact (List.not_mem_nil m).elim
  | cons a ls ih =>
    cases cs with
    | nil => simp [aligned] at ok
    | cons code rest =>
      rw [aligned,Bool.and_eq_true] at ok
      rcases List.mem_cons.mp m with rfl|i
      · have test := ok.1
        simp only [fits,Bool.and_eq_true,decide_eq_true_eq] at test
        refine ⟨gs.getD (code % 1024) [],?_,test.1.2,_,test.2⟩
        rw [← List.getElem_eq_getD (h := test.1.1)]
        exact List.getElem_mem test.1.1
      exact ih ok.2 i

/-- Each completion must have a target. A single aligned code list and a
partition into independently aligned intervals both imply this property. -/
def Numbered (g : List ℕ) (n : ℕ) (gs : Family) (xs : List ℕ) : Prop :=
  ∃ target ∈ gs, target.length = n ∧ ∃ order, matchesOrder g xs target order = true

def Verified (base : Family) (k d t n : ℕ) (gs : Family) : Prop :=
  ∀ g ∈ base, ∀ xs ∈ completions g k d t, Numbered g n gs xs

theorem Verified.cons (ok : verify g k d t n gs cs = true)
    (rest : Verified base k d t n gs) : Verified (g :: base) k d t n gs := by
  intro x h
  rcases List.mem_cons.mp h with rfl|i
  · unfold verify at ok
    exact fun _ m => lookup ok m
  exact rest x i

theorem Verified.nil : Verified [] k d t n gs :=
  fun _ i => (List.not_mem_nil i).elim

/-- Half-open range of first masks, with zero as an unbounded upper end.
Only the first choice is restricted. Later rows still use the full pool. -/
def chunk (g : List ℕ) (k d t lo hi : ℕ) (tests : List (ℕ × ℕ)) :=
  let pool := (allRows g).map (pick g k)
  let first := pool.filter fun x => decide (lo ≤ x.bits ∧ (hi = 0 ∨ x.bits < hi))
  (first.flatMap fun x =>
    if (d+1)*x.size ≤ t ∧ t ≤ x.size + d*k then
      (chooseRows k d (t-x.size) (pool.filter (follows x))).map (x.bits :: ·)
    else []).filter (passes tests k)

def NumberedBetween (g : List ℕ) (k d t n : ℕ) (gs : Family) (lo hi : ℕ) : Prop :=
  ∀ xs ∈ completions g k d t, lo ≤ xs.headD 0 → (hi = 0 ∨ xs.headD 0 < hi) →
    Numbered g n gs xs

variable {lo mid hi : ℕ}

theorem verify_chunk (tests : List (ℕ × ℕ)) (codes : List ℕ)
    (sub : validTests g tests = true)
    (ok : aligned g n gs (chunk g k d t lo hi tests) codes = true) :
    NumberedBetween g k (d+1) t n gs lo hi := by
  intro ys m left right
  have hit := mem_screened sub m
  unfold screened candidates at hit
  obtain ⟨mem,pass⟩ := List.mem_filter.mp hit
  rw [chooseRows,List.mem_flatMap] at mem
  obtain ⟨a,i,tail⟩ := mem
  unfold Numbered
  apply lookup ok
  unfold chunk
  refine List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨a,?_,tail⟩,pass⟩
  split at tail
  · obtain ⟨_,_,rfl⟩ := List.mem_map.mp tail
    exact List.mem_filter.mpr ⟨i,decide_eq_true ⟨left,right⟩⟩
  exact (List.not_mem_nil tail).elim

theorem NumberedBetween.join (a : NumberedBetween g k d t n gs lo mid)
    (b : NumberedBetween g k d t n gs mid hi) : NumberedBetween g k d t n gs lo hi := by
  intro ys m left right
  rcases lt_or_ge (ys.headD 0) mid with lt|ge
  · exact a ys m left (.inr lt)
  exact b ys m ge right

theorem Verified.consChunks (ok : NumberedBetween g k d t n gs 0 0)
    (rest : Verified base k d t n gs) : Verified (g :: base) k d t n gs := by
  intro x h
  rcases List.mem_cons.mp h with rfl|i
  · exact fun ys m => ok ys m (Nat.zero_le _) (.inl rfl)
  exact rest x i

open scoped Classical in
theorem branch {V : Type*} (known : Known V k q c base)
    (ok : Verified base k d t n gs) (order : n = q+d+1) (budget : e = c+d+t) :
    Branch V (k+1) n e d c gs := by
  intro G S h size massS v i deg count
  have := dual_size (G := G) i
  obtain ⟨a,u,f,r⟩ := known (h.away i) (by omega) count
  obtain ⟨ws,p,nd,allW,enc,found⟩ := complete h i r deg (t := t) (by omega)
  obtain ⟨target,m,len,slots,test⟩ := ok a u _ found
  exact ⟨target,m,realize h i r (size.trans len.symm) nd allW enc test⟩

end Erdos151.ActiveCuts.RowMasks.CutSearch.PackedCuts
