import MathProofs.Erdos151.RamseyCutNumbering

/-! Allow different targets for different leaves of a single search.
Membership in the supplied catalogue and the target order are checked
along with the numbering. -/
open Finset
namespace Erdos151.ActiveCuts.RowMasks.CutSearch

abbrev Record := List ℕ × List ℕ × List Slot

def coversCuts (g : List ℕ) (k d t n : ℕ) (graphs : List (List ℕ))
    (cert : List Record) : Bool :=
  (completions g k d t).all fun xs =>
    cert.any fun c => ((decide (xs = c.1) && decide (c.2.1 ∈ graphs)) &&
      decide (c.2.1.length = n)) && matchesOrder g xs c.2.1 c.2.2

/-- Check an ordered certificate once, independently of the row search.
This avoids scanning the record list again for every surviving tuple. -/
def recordsValid (g : List ℕ) (n : ℕ) (graphs : List (List ℕ)) (cert : List Record) :=
  cert.all fun c => (decide (c.2.1 ∈ graphs) && decide (c.2.1.length = n)) &&
    matchesOrder g c.1 c.2.1 c.2.2

def Recorded (g : List ℕ) (n : ℕ) (graphs : List (List ℕ)) (cert : List Record)
    (xs : List ℕ) : Prop :=
  ∃ c ∈ cert, xs = c.1 ∧ c.2.1 ∈ graphs ∧ c.2.1.length = n ∧
    matchesOrder g xs c.2.1 c.2.2 = true

theorem recorded_of_mem {g xs : List ℕ} {n : ℕ} {graphs : List (List ℕ)}
    {cert part : List Record} (inc : ∀ c ∈ part, c ∈ cert)
    (ok : recordsValid g n graphs part = true) (hit : xs ∈ part.map Prod.fst) :
    Recorded g n graphs cert xs := by
  obtain ⟨c,j,rfl⟩ := List.mem_map.mp hit
  unfold recordsValid at ok
  have good := List.all_eq_true.mp ok c j
  simp only [Bool.and_eq_true,decide_eq_true_eq] at good
  exact ⟨c,inc c j,rfl,good.1.1,good.1.2,good.2⟩

theorem coversCuts_of_between {g : List ℕ} {k d t n : ℕ} {graphs : List (List ℕ)}
    {cert : List Record}
    (ok : Between (completions g k d t) (Recorded g n graphs cert) 0 0) :
    coversCuts g k d t n graphs cert = true := by
  unfold coversCuts
  apply List.all_eq_true.mpr
  intro xs i
  obtain ⟨c,j,e,m,len,order⟩ := ok xs i (Nat.zero_le _) (.inl rfl)
  refine List.any_eq_true.mpr ⟨c,j,?_⟩
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨⟨⟨e,m⟩,len⟩,order⟩

def recordsBetween (cert : List Record) (lo hi : ℕ) :=
  cert.filter fun c => decide (lo ≤ c.1.headD 0 ∧ (hi = 0 ∨ c.1.headD 0 < hi))

theorem record_chunk {g : List ℕ} {k d t n lo hi : ℕ} {graphs : List (List ℕ)}
    {cert : List Record} {tests : List (ℕ × ℕ)} (sub : validTests g tests = true)
    (rows : chunk g k d t lo hi tests = (recordsBetween cert lo hi).map Prod.fst)
    (ok : recordsValid g n graphs (recordsBetween cert lo hi) = true) :
    Between (completions g k (d+1) t) (Recorded g n graphs cert) lo hi := by
  intro ys m left right
  have hit := mem_chunk (lo := lo) (hi := hi) sub ys m left right
  rw [rows] at hit
  exact recorded_of_mem (part := recordsBetween cert lo hi)
    (fun _ j => (List.mem_filter.mp j).1) ok hit

/-- Bound the cost of numbering even when many records have the same
first mask. Check a short prefix of the suffix, then reuse its checked tail. -/
theorem recordsValid_step {g : List ℕ} {n : ℕ} {graphs : List (List ℕ)}
    (cert : List Record) (i width : ℕ)
    (part : recordsValid g n graphs ((cert.drop i).take width) = true)
    (tail : recordsValid g n graphs (cert.drop (i + width)) = true) :
    recordsValid g n graphs (cert.drop i) = true := by
  have rest : recordsValid g n graphs ((cert.drop i).drop width) = true := by
    rw [List.drop_drop]
    exact tail
  unfold recordsValid at part rest ⊢
  rw [← List.take_append_drop width (cert.drop i), List.all_append, part, rest, Bool.and_self]

theorem record_chunk_of_valid {g : List ℕ} {k d t n lo hi : ℕ} {graphs : List (List ℕ)}
    {cert : List Record} {tests : List (ℕ × ℕ)} (sub : validTests g tests = true)
    (rows : chunk g k d t lo hi tests = (recordsBetween cert lo hi).map Prod.fst)
    (ok : recordsValid g n graphs cert = true) :
    Between (completions g k (d+1) t) (Recorded g n graphs cert) lo hi := by
  apply record_chunk sub rows
  unfold recordsValid at ok ⊢
  exact List.all_eq_true.mpr fun c j => List.all_eq_true.mp ok c (List.mem_filter.mp j).1

theorem coversCuts_of_screen {g : List ℕ} {k d t n : ℕ} {graphs : List (List ℕ)}
    {cert : List Record} (tests : List (ℕ × ℕ)) (sub : validTests g tests = true)
    (rows : screened g k d t tests = cert.map Prod.fst)
    (ok : recordsValid g n graphs cert = true) : coversCuts g k d t n graphs cert = true := by
  apply coversCuts_of_between
  intro xs i _ _
  have hit := mem_screened sub i
  rw [rows] at hit
  exact recorded_of_mem (fun _ j => j) ok hit

noncomputable section
open scoped Classical

theorem coversCuts_sound {V : Type*} {G : SimpleGraph V} {S : Finset V} {v : V}
    {g : List ℕ} {f : ℕ → V} {k d t n : ℕ} {graphs : List (List ℕ)} {cert : List Record}
    (h : Thin G S (k+1)) (m : v ∈ S) (r : Layout G (dual G S v) g f)
    (ok : coversCuts g k d t n graphs cert = true) (size : S.card = n)
    (num : (neighborsIn G S v).card = d)
    (budget : mass G S = mass G (dual G S v) + 2*(d+t)) :
    ∃ a ∈ graphs, ∃ F, Layout G S a F := by
  obtain ⟨ws,p,nd,allW,enc,found⟩ := complete h m r num budget
  unfold coversCuts at ok
  obtain ⟨c,_,pass⟩ := List.any_eq_true.mp (List.all_eq_true.mp ok _ found)
  simp only [Bool.and_eq_true,decide_eq_true_eq] at pass
  exact ⟨c.2.1,pass.1.1.2,realize h m r (size.trans pass.1.2.symm) nd allW enc pass.2⟩

end
end Erdos151.ActiveCuts.RowMasks.CutSearch
