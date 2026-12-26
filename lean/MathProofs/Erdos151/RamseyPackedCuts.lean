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

def Verified (base : Family) (k d t n : ℕ) (gs : Family) : Prop :=
  ∀ g ∈ base, ∃ cs, verify g k d t n gs cs = true

variable {base gs : Family} {k d t n q c e : ℕ} {g cs xs : List ℕ}

theorem Verified.cons (ok : verify g k d t n gs cs = true)
    (rest : Verified base k d t n gs) : Verified (g :: base) k d t n gs := by
  intro x h
  rcases List.mem_cons.mp h with rfl|i
  · exact ⟨cs,ok⟩
  exact rest x i

theorem Verified.nil : Verified [] k d t n gs :=
  fun _ i => (List.not_mem_nil i).elim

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

open scoped Classical in
theorem branch {V : Type*} (known : Known V k q c base)
    (ok : Verified base k d t n gs) (order : n = q+d+1) (budget : e = c+d+t) :
    Branch V (k+1) n e d c gs := by
  intro G S h size massS v i deg count
  have := dual_size (G := G) i
  obtain ⟨a,u,f,r⟩ := known (h.away i) (by omega) count
  obtain ⟨codes,pass⟩ := ok a u
  obtain ⟨ws,p,nd,allW,enc,found⟩ := complete h i r deg (t := t) (by omega)
  obtain ⟨target,m,len,slots,test⟩ := lookup (ls := completions a k d t) (cs := codes) (g := a) (n := n) (gs := gs) pass found
  exact ⟨target,m,realize h i r (size.trans len.symm) nd allW enc test⟩

end Erdos151.ActiveCuts.RowMasks.CutSearch.PackedCuts
