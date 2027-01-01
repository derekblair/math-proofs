import MathProofs.Erdos151.RamseyLane98

/-! Reprice a smaller set of rows after each removal. All five prices
are bounded below by b. A single row with price at least u is impossible
if the full budget is less than u + 4b. The steps may use unrelated prices. -/
namespace Erdos151.ActiveCuts.RowMasks.CutSearch.Reprice98
open Weight97

abbrev Row := ℕ × ℕ

structure Step where
  drop : List Row
  ps : Prices
  c : ℕ
  b : ℕ
  u : ℕ

def pool (ss : List Step) := ss.flatMap Step.drop

def paid (ps : Prices) := ps.map fun p => (p.1,p.2.1)

def verify (tests : List Row) (s : Step) (rest : List Row) : Bool :=
  (paid s.ps).isSublist tests &&
  Lane98.checkRows s.drop s.ps s.c s.u &&
  Lane98.checkRows rest s.ps s.c s.b &&
  decide (s.b ≤ s.u ∧ 21*s.c + allowance 6 s.ps < s.u + 4*s.b)

def verifyAll (tests : List Row) : List Step → Bool
  | [] => true
  | s :: ss => verify tests s (pool ss) && verifyAll tests ss

variable {g xs : List ℕ} {ys tests : List Row} {ss : List Step} {ps : Prices}

private theorem recover {d t : ℕ} {p : List Pick} (m : xs ∈ within d t p)
    (src : ∀ z ∈ p, (z.bits,z.size) ∈ allRows g) :
    ∃ ys : List Row, ys ⊆ allRows g ∧ ys.map Prod.fst = xs ∧
      ys.length = d ∧ (ys.map Prod.snd).sum ≤ t := by
  induction d generalizing p t xs with
  | zero =>
    obtain rfl := List.mem_singleton.mp m
    exact ⟨[],List.nil_subset _,rfl,rfl,Nat.zero_le _⟩
  | succ d ih =>
    rw [within,List.mem_flatMap] at m
    obtain ⟨z,i,u⟩ := m
    split at u
    next bound =>
      obtain ⟨as,j,rfl⟩ := List.mem_map.mp u
      obtain ⟨ys,sub,rfl,len,le⟩ := ih j (fun y k => src y (List.mem_filter.mp k).1)
      refine ⟨(z.bits,z.size) :: ys,List.cons_subset.mpr ⟨src z i,sub⟩,rfl,by simp [len],?_⟩
      rw [Nat.succ_mul] at bound
      change z.size + (ys.map Prod.snd).sum ≤ t
      omega
    exact (List.not_mem_nil u).elim

private theorem price_sum (valid : paid ps ⊆ allRows g)
    (pass : respects g 6 (ys.map Prod.fst) = true) :
    (ys.map fun z => price z.1 ps).sum ≤ allowance 6 ps := by
  induction ps with
  | nil => simp [price,allowance]
  | cons p ps ih =>
    obtain ⟨a,s,w⟩ := p
    have i : (a,s) ∈ allRows g := valid (List.mem_cons_self ..)
    have count : s + ((ys.map Prod.fst).filter fun x => a &&& x == 0).length ≤ 7 :=
      of_decide_eq_true (List.all_eq_true.mp pass _ i)
    have eq (zs : List Row) :
        (zs.map fun z => price z.1 ((a,s,w)::ps)).sum =
          ((zs.map Prod.fst).filter fun x => a &&& x == 0).length*w +
          (zs.map fun z => price z.1 ps).sum := by
      induction zs with
      | nil => simp
      | cons z zs h =>
        rw [List.map_cons,List.sum_cons,h,List.map_cons,List.map_cons,List.sum_cons,
          price,List.filter_cons]
        split
        · rw [List.length_cons,Nat.succ_mul]
          omega
        omega
    rw [eq,allowance]
    exact Nat.add_le_add (Nat.mul_le_mul_right w (by omega))
      (ih (fun _ i => valid (List.mem_cons_of_mem _ i)))

private theorem bill {c : ℕ} (valid : paid ps ⊆ allRows g)
    (pass : respects g 6 (ys.map Prod.fst) = true) (le : (ys.map Prod.snd).sum ≤ 21) :
    (ys.map fun z => c*z.2 + price z.1 ps).sum ≤ 21*c + allowance 6 ps := by
  have eq (zs : List Row) : (zs.map fun z => c*z.2 + price z.1 ps).sum =
      (zs.map Prod.snd).sum*c + (zs.map fun z => price z.1 ps).sum := by
    induction zs with
    | nil => simp
    | cons z zs h =>
      simp only [List.map_cons,List.sum_cons,h,Nat.add_mul,Nat.mul_comm c z.2]
      omega
  rw [eq]
  exact Nat.add_le_add (Nat.mul_le_mul_right c le) (price_sum valid pass)

theorem removed (sub : tests ⊆ allRows g) (pass : respects g 6 (ys.map Prod.fst) = true)
    (le : (ys.map Prod.snd).sum ≤ 21) (len : ys.length = 5)
    (inside : ys ⊆ pool ss) (ok : verifyAll tests ss = true) : False := by
  induction ss with
  | nil =>
    have : ys = [] := List.eq_nil_iff_forall_not_mem.mpr
      (fun _ i => List.not_mem_nil (inside i))
    simp [this] at len
  | cons s ss ih =>
    rw [verifyAll,Bool.and_eq_true] at ok
    obtain ⟨head,rest⟩ := ok
    simp only [verify,Bool.and_eq_true,decide_eq_true_eq,List.isSublist_iff_sublist] at head
    obtain ⟨⟨⟨paid,high⟩,low⟩,b,gap⟩ := head
    let f := fun z : Row => s.c*z.2 + price z.1 s.ps
    have ub : (ys.map f).sum ≤ 21*s.c + allowance 6 s.ps :=
      bill (fun _ i => sub (paid.subset i)) pass le
    have split (z : Row) (i : z ∈ ys) : z ∈ s.drop ∨ z ∈ pool ss :=
      List.mem_append.mp (inside i)
    have both (z : Row) (i : z ∈ ys) : s.b ≤ f z :=
      (split z i).elim (fun j => b.trans (Lane98.lower_of_rows high z j))
        (Lane98.lower_of_rows low z)
    apply ih _ rest
    intro x i
    rcases split x i with j|j
    · have hx : s.u ≤ f x := Lane98.lower_of_rows high x j
      have others : ((ys.erase x).map (fun _ => s.b)).sum ≤ ((ys.erase x).map f).sum :=
        List.sum_le_sum (fun z k => both z (List.mem_of_mem_erase k))
      have eq (us : List Row) : (us.map fun _ => s.b).sum = us.length*s.b := by
        induction us with
        | nil => simp
        | cons _ _ h =>
          rw [List.map_cons,List.sum_cons,h,List.length_cons,Nat.succ_mul,Nat.add_comm]
      rw [eq,List.length_erase_of_mem i,len] at others
      rw [((List.perm_cons_erase i).map f).sum_eq,List.map_cons,List.sum_cons] at ub
      omega
    exact j

def arrange : ℕ → List Row → List Row
  | 0, zs => zs
  | k+1, zs =>
    if zs.isEmpty then [] else
    arrange k (zs.filter fun z => !(z.1.testBit k)) ++
      arrange k (zs.filter fun z => z.1.testBit k)

theorem subset (k : ℕ) (zs : List Row) : arrange k zs ⊆ zs := by
  induction k generalizing zs with
  | zero => exact List.Subset.refl _
  | succ k ih =>
    intro x i
    rw [arrange] at i
    split at i
    · exact (List.not_mem_nil i).elim
    rw [List.mem_append] at i
    rcases i with a|b
    · exact (List.mem_filter.mp (ih _ a)).1
    exact (List.mem_filter.mp (ih _ b)).1

theorem empty (valid : tests.isSublist (allRows g) = true)
    (order : arrange 19 (pool ss) = allRows g) (ok : verifyAll tests ss = true) :
    survivors g 6 5 21 false = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro xs m
  obtain ⟨u,pass⟩ := List.mem_filter.mp m
  obtain ⟨ys,sub,rfl,len,le⟩ := recover (g := g) u (by
    intro z i
    obtain ⟨p,k,rfl⟩ := List.mem_map.mp i
    exact k)
  have poolSub := subset 19 (pool ss)
  rw [order] at poolSub
  exact removed (List.isSublist_iff_sublist.mp valid).subset pass le len (fun _ i => poolSub (sub i)) ok

/-- A segment of a large certificate must see all later row blocks. -/
def segment (tests : List Row) (tail : List Step) : List Step → Bool
  | [] => true
  | s :: ss => verify tests s (pool (ss ++ tail)) && segment tests tail ss

theorem join {tail : List Step} (ok : segment tests tail ss = true)
    (later : verifyAll tests tail = true) : verifyAll tests (ss ++ tail) = true := by
  induction ss with
  | nil => exact later
  | cons s ss ih =>
    rw [segment,Bool.and_eq_true] at ok
    rw [List.cons_append,verifyAll,Bool.and_eq_true]
    exact ⟨ok.1,ih ok.2⟩

end Erdos151.ActiveCuts.RowMasks.CutSearch.Reprice98
