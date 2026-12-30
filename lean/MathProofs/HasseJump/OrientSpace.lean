import MathProofs.HasseJump.OrientBlocks

/-! # Space along arbitrary prefixes of the orientation pass

Only a leaf increases the total number of stored vertex rows. A paint
can copy a large colour into every row of the top frame. The old output
is never an argument of the local block generator.
-/
namespace HasseJump.Clique.Slots.Syntax.Orientation
open HasseTreedepth Param

def mass (fs : Stack) := (fs.map List.length).sum

theorem mass_cons (us : Frame) (fs : Stack) :
    mass (us :: fs) = us.length + mass fs := by
  simp only [mass,List.map_cons,List.sum_cons]

theorem repaint_size (i j : ℕ) (us : Frame) :
    csize (repaint i j us) ≤ csize us + us.length*j := by
  unfold repaint
  induction us with
  | nil => simp
  | cons a us ih =>
    have le : Term.recode i j a.2 ≤ a.2+j := by
      unfold Term.recode
      split <;> omega
    rw [List.map_cons,csize_cons,csize_cons a,List.length_cons,Nat.succ_mul]
    have old : csize a = csize a.1 + (a.2+1) + 1 := rfl
    rw [old,csize_prod,csize_nat (Term.recode i j a.2)]
    omega

def growth (m : ℕ) := m*m + m + 3

private theorem join_size (fs : Stack) :
    let s := (fs.getD 1 [] ++ fs.getD 0 []) :: fs.tail.tail
    mass s = mass fs ∧ csize s ≤ csize fs + 2 := by
  match fs with
  | [] => decide
  | [r] =>
    change mass (r :: []) = mass [r] ∧ csize (r :: []) ≤ csize [r] + 2
    exact ⟨rfl,Nat.le_add_right _ _⟩
  | r :: l :: z =>
    change mass ((l ++ r) :: z) = mass (r :: l :: z) ∧
      csize ((l ++ r) :: z) ≤ csize (r :: l :: z) + 2
    have := csize_append l r
    simp only [mass_cons,List.length_append,csize_cons]
    constructor <;> omega

private theorem paint_size {m j : ℕ} (i : ℕ) (fs : Stack) (h : mass fs ≤ m) (hj : j ≤ m) :
    let s := repaint i j (fs.getD 0 []) :: fs.tail
    mass s = mass fs ∧ csize s ≤ csize fs + growth m := by
  cases fs with
  | nil =>
    change 0 = 0 ∧ 3 ≤ 1 + growth m
    unfold growth
    omega
  | cons r z =>
    change mass (repaint i j r :: z) = mass (r :: z) ∧
      csize (repaint i j r :: z) ≤ csize (r :: z) + growth m
    rw [mass_cons] at h
    have le := (repaint_size i j r).trans (Nat.add_le_add_left
      (Nat.mul_le_mul (show r.length ≤ m by omega) hj) (csize r))
    constructor
    · simp only [mass_cons,repaint,List.length_map]
    · rw [csize_cons,csize_cons r,growth]
      omega

theorem advance_size {m : ℕ} (fs : Stack) (a : Compiler.Node) (h : mass fs ≤ m) (ha : csize a ≤ m) :
    mass (advance fs a) ≤ mass fs + 1 ∧ csize (advance fs a) ≤ csize fs + growth m := by
  rcases a with ⟨b,t,i,j⟩
  simp only [csize_prod,csize_nat] at ha
  have hj : j ≤ m := by omega
  dsimp only [advance]
  cases decide (t = 0) with
  | true =>
    change mass ([] :: fs) ≤ _ ∧ csize (([] : Frame) :: fs) ≤ _
    simp only [mass_cons,List.length_nil,csize_cons,csize_nil,growth]
    omega
  | false =>
    rw [Bool.cond_false]
    cases decide (t = 1) with
    | true =>
      change mass ([(j,i)] :: fs) ≤ _ ∧ csize ([(j,i)] :: fs) ≤ _
      simp only [mass_cons,List.length_singleton,csize_cons,csize_nil,csize_prod,csize_nat,growth]
      omega
    | false =>
      rw [Bool.cond_false]
      cases decide (t = 2) with
      | true =>
        obtain ⟨eq,le⟩ := join_size fs
        exact ⟨eq.le.trans (Nat.le_succ _),le.trans (Nat.add_le_add_left
          (show 2 ≤ growth m by unfold growth; omega) _)⟩
      | false =>
        rw [Bool.cond_false]
        cases decide (t = 3) with
        | true =>
          obtain ⟨eq,le⟩ := paint_size i fs h hj
          exact ⟨eq.le.trans (Nat.le_succ _),le⟩
        | false => exact ⟨Nat.le_succ _,Nat.le_add_right _ _⟩

def stackLimit (m : ℕ) := 1 + m * growth m

def argument (m : ℕ) := m + (stackLimit m + m + 1) + 1

def blockLimit (c d m : ℕ) := c * (argument m + 1)^d

def room (c d m : ℕ) := stackLimit m + (1 + m * blockLimit c d m) + 1

theorem blocks_size {E : Type} [Code E] (block : E → Stack → Compiler.Node → Tape) {c d m : ℕ}
    (lim : ∀ q : E × Stack × Compiler.Node, csize (block q.1 q.2.1 q.2.2) ≤ c * (csize q + 1)^d)
    (e : E) (xs : List Compiler.Node) (he : csize e ≤ m) (len : xs.length ≤ m)
    (small : ∀ a ∈ xs, csize a ≤ m) :
    let s := xs.foldl (writeBlock block e) ([],[])
    mass s.1 ≤ xs.length ∧ csize s.1 ≤ 1 + xs.length * growth m ∧
      csize s.2 ≤ 1 + xs.length * blockLimit c d m := by
  induction xs using List.reverseRecOn with
  | nil => simp [mass]
  | append_singleton xs a ih =>
    rw [List.length_append,List.length_singleton] at len
    have n : xs.length ≤ m := by omega
    have ha := small a (List.mem_append.mpr (Or.inr List.mem_cons_self))
    let s := xs.foldl (writeBlock block e) ([],[])
    obtain ⟨count,fs,out⟩ := ih n (fun i hi => small i (List.mem_append.mpr (Or.inl hi)))
    have bound : csize s.1 ≤ stackLimit m :=
      fs.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ n) _)
    have req : csize (e,s.1,a) ≤ argument m := by
      rw [csize_prod,csize_prod,argument]
      omega
    have blockBound : csize (block e s.1 a) ≤ blockLimit c d m :=
      (lim (e,s.1,a)).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ req) _))
    obtain ⟨inc,space⟩ := advance_size s.1 a (count.trans n) ha
    have app := csize_append s.2 (block e s.1 a)
    rw [List.foldl_append,List.foldl_cons,List.foldl_nil,List.length_append,
      List.length_singleton,Nat.succ_mul,Nat.succ_mul]
    refine ⟨inc.trans (Nat.succ_le_succ count),?_,?_⟩
    · rw [← Nat.add_assoc 1 (xs.length * growth m) (growth m)]
      exact space.trans (Nat.add_le_add_right fs _)
    · change csize (s.2 ++ block e s.1 a) ≤ _
      have prev : csize s.2 ≤ 1 + xs.length * blockLimit c d m := out
      omega

theorem scan_size {c d m : ℕ}
    (lim : ∀ q : Env × Stack × Compiler.Node, csize (emit q.1 q.2.1 q.2.2) ≤ c * (csize q + 1)^d)
    (e : Env) (xs : List Compiler.Node) (he : csize e ≤ m) (len : xs.length ≤ m)
    (small : ∀ a ∈ xs, csize a ≤ m) :
    let s := xs.foldl (step e) ([],[])
    mass s.1 ≤ xs.length ∧ csize s.1 ≤ 1 + xs.length * growth m ∧
      csize s.2 ≤ 1 + xs.length * blockLimit c d m :=
  blocks_size emit lim e xs he len small

end HasseJump.Clique.Slots.Syntax.Orientation
