import MathProofs.HasseJump.Storage
import MathProofs.HasseJump.Regions

/-! # Fused separator search and routed evaluation

Only the specification mentions schedules. Search always sees the original graph.
The matrix carried by a visit is used solely for routing and leaf evaluation.
-/
namespace HasseJump.Frontier.Transfer.Traversal
open Binary HasseTreedepth Param Certificate Transport

inductive Job where
  | visit (fuel : ℕ) (region boundary : Finset ℕ) (mask : Graph)
  | join (bag : List ℕ)

abbrev Result := List ℕ × Rows
abbrev Stacks := List Job × List Result

def merge (b : List ℕ) (l r : Result) : Result :=
  let u := allStates b.length
  let c := allCodes b.length
  let p := transfer b l.1 c u (start u) l.2
  (b, transfer b r.1 c u p r.2)

def answer (w : Matrix) (s : Schedule ℕ) (g : Graph) : Result :=
  (s.root, routed w s g)

open Job
variable (xs : List ℕ) (g : Graph) (k : ℕ) (w : Matrix)

def step : Stacks → Stacks
  | (visit 0 D _ H :: a, z) =>
    (a, answer w (.tip (listing xs D)) H :: z)
  | (visit (h+1) D B H :: a, z) =>
    if D.card ≤ 5*k+1 then (a, answer w (.tip (listing xs D)) H :: z) else
    let q := decodePair (forkSplit xs g k (listing xs D) (listing xs B))
    let T := D ∩ q.1
    let X := marks xs k D B ∪ T
    let L := q.2 ∪ T
    let R := ((D \ q.1) \ q.2) ∪ T
    let l := listing xs L
    (visit h L (L ∩ X) (routeMatrix H l true) ::
      visit h R (R ∩ X) (routeMatrix H l false) :: Job.join (listing xs X) :: a, z)
  | (Job.join b :: a, r :: l :: z) => (a, merge b l r :: z)
  | s => s

/-- A segment includes both endpoints, even when its duration is zero. -/
def Segment (F : Stacks → Stacks) (P : Stacks → Prop) (n : ℕ) (x y : Stacks) :=
  F^[n] x = y ∧ ∀ j ≤ n, P (F^[j] x)

variable {F : Stacks → Stacks} {P : Stacks → Prop} {x y z : Stacks} {m n : ℕ}

theorem Segment.one (hx : P x) (hy : P y) (e : F x = y) : Segment F P 1 x y := by
  refine ⟨e, ?_⟩
  intro j hj
  rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
  · exact hx
  · change P (F x)
    rw [e]
    exact hy

theorem Segment.append (a : Segment F P m x y) (b : Segment F P n y z) :
    Segment F P (m+n) x z := by
  constructor
  · rw [Nat.add_comm, Function.iterate_add_apply, a.1, b.1]
  intro j hj
  by_cases h : j ≤ m
  · exact a.2 j h
  rw [show j = (j-m)+m by omega, Function.iterate_add_apply, a.1]
  exact b.2 _ (by omega)

def Good (b N : ℕ) (r : Result) :=
  r.1.length ≤ b ∧ Binary.Fits (Q (b+1)) (csize w + 2 + b*b + 2*N) r.2

def Safe (b N : ℕ) (s : Stacks) :=
  s.1.length ≤ 2*N+1 ∧ s.2.length ≤ N+1 ∧ ∀ r ∈ s.2, Good w b N r

theorem good_answer {s : Schedule ℕ} {b N f : ℕ} (H : Graph)
    (hs : s.Fits b f) (hf : f ≤ N) : Good w b N (answer w s H) := by
  refine ⟨?_, (fits_routed w s H hs).mono (by omega)⟩
  cases s <;> rw [Schedule.Fits] at hs <;> exact hs.1

/-- Reserve space above arbitrary tails. The left child runs above two
pending jobs, the right above one saved result. -/
theorem visit_spec (h : ℕ) (D B : Finset ℕ) (H : Graph) (a : List Job) (v : List Result)
    {b N f : ℕ} (hs : (indexed xs g k h D B).Fits b f)
    (ha : a.length + 2*f ≤ 2*N) (hv : v.length + f ≤ N)
    (ok : ∀ r ∈ v, Good w b N r) :
    Segment (step xs g k w) (Safe w b N) (3*f+1)
      (visit h D B H :: a, v) (a, answer w (indexed xs g k h D B) H :: v) := by
  induction h generalizing D B H a v f with
  | zero =>
    rw [indexed] at hs ⊢
    have good := good_answer w H hs (N := N) (by omega)
    rw [Schedule.Fits] at hs
    obtain ⟨_,rfl⟩ := hs
    exact Segment.one ⟨by simp; omega, by simp; omega, ok⟩
      ⟨by simp; omega, by simp; omega, List.forall_mem_cons.mpr ⟨good,ok⟩⟩ rfl
  | succ h ih =>
    rw [indexed] at hs ⊢
    by_cases small : D.card ≤ 5*k+1
    · rw [if_pos small] at hs ⊢
      have good := good_answer w H hs (N := N) (by omega)
      rw [Schedule.Fits] at hs
      obtain ⟨_,rfl⟩ := hs
      exact Segment.one ⟨by simp; omega, by simp; omega, ok⟩
        ⟨by simp; omega, by simp; omega, List.forall_mem_cons.mpr ⟨good,ok⟩⟩
        (by rw [step, if_pos small])
    rw [if_neg small] at hs ⊢
    let q := decodePair (forkSplit xs g k (listing xs D) (listing xs B))
    let T := D ∩ q.1
    let X := marks xs k D B ∪ T
    let L := q.2 ∪ T
    let R := ((D \ q.1) \ q.2) ∪ T
    let l := listing xs L
    let c := listing xs X
    let A := indexed xs g k h L (L ∩ X)
    let C := indexed xs g k h R (R ∩ X)
    let U := routeMatrix H l true
    let V := routeMatrix H l false
    change (Schedule.fork c l A C).Fits b f at hs
    have good := good_answer w H hs (N := N) (by omega)
    rw [Schedule.Fits] at hs
    obtain ⟨_,i,j,rfl,hi,hj⟩ := hs
    let rest := visit h R (R ∩ X) V :: Job.join c :: a
    have left := ih L (L ∩ X) U rest v hi
      (by simp only [rest,List.length_cons]; omega) (by omega) ok
    have right := ih R (R ∩ X) V (Job.join c :: a) (answer w A U :: v) hj
      (by simp only [List.length_cons]; omega) (by simp only [List.length_cons]; omega)
      (List.forall_mem_cons.mpr ⟨good_answer w U hi (by omega),ok⟩)
    have first : Segment (step xs g k w) (Safe w b N) 1
        (visit (h+1) D B H :: a,v) (visit h L (L ∩ X) U :: rest,v) :=
      Segment.one ⟨by simp; omega, by simp; omega, ok⟩ (left.2 0 (Nat.zero_le _))
        (by rw [step, if_neg small])
    have last : Segment (step xs g k w) (Safe w b N) 1
        (Job.join c :: a, answer w C V :: answer w A U :: v)
        (a, answer w (.fork c l A C) H :: v) := by
      apply Segment.one
      · have e := right.2 _ (le_refl _)
        rw [right.1] at e
        exact e
      · exact ⟨by simp; omega, by simp; omega, List.forall_mem_cons.mpr ⟨good,ok⟩⟩
      · rfl
    rw [show 3*(i+j+1)+1 = 1+(3*i+1)+(3*j+1)+1 by omega]
    exact ((first.append left).append right).append last

theorem Segment.pad (a : Segment F P m x y) (idle : F y = y) (h : m ≤ n) :
    Segment F P n x y := by
  have after (j : ℕ) (hj : m ≤ j) : F^[j] x = y := by
    rw [show j = (j-m)+m by omega, Function.iterate_add_apply, a.1]
    exact Function.iterate_fixed idle _
  refine ⟨after n h, ?_⟩
  intro j _
  rcases le_total j m with hj | hj
  · exact a.2 j hj
  rw [after j hj, ← a.1]
  exact a.2 m (le_refl _)

def initial : Stacks := ([visit xs.length xs.toFinset ∅ g], [])

theorem execute {b f : ℕ} (hs : (plan xs g k).Fits b f) (hf : f ≤ xs.length) :
    Segment (step xs g (k+1) w) (Safe w b xs.length) (3*xs.length+1)
      (initial xs g) ([], [answer w (plan xs g k) g]) := by
  have a := visit_spec xs g (k+1) w xs.length xs.toFinset ∅ g [] []
    (N := xs.length) (f := f) (b := b) hs (by simp only [List.length_nil]; omega)
    (by simpa using hf) (by simp)
  exact a.pad rfl (by omega)

/-- Total coded size of the list of all retained tables at any prefix. -/
theorem saved_size {b N : ℕ} {s : Stacks} (h : Safe w b N s) :
    let u := Q (b+1)
    let d := csize w + 2 + b*b + 2*N
    csize (s.2.map Prod.snd) ≤ listBudget (N+1) (u*(u+3*d+2)+u+1) := by
  intro u d
  have len : (s.2.map Prod.snd).length ≤ N+1 := by simpa using h.2.1
  have bound : ∀ t ∈ s.2.map Prod.snd, csize t ≤ u*(u+3*d+2)+u+1 := by
    intro t ht
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp ht
    exact (h.2.2 r hr).2.size
  rw [csize_list]
  exact Nat.succ_le_succ (Nat.add_le_add ((sum_map_le_of_mem bound).trans
    (Nat.mul_le_mul_right _ len)) len)

def allowance (k : ℕ) :=
  let b := 5*k+1
  powF (b+5) (2*b+6)

theorem allowance_eq : allowance k = Q (5*k+1+1) := by
  unfold allowance Q
  dsimp only
  rw [powF_eq]
  congr 1 <;> omega

theorem padding {a : ℕ} (ha : a ≤ 5*k+1) :
    3^(4*k+1) ≤ allowance k ∧ Q a ≤ allowance k := by
  rw [allowance_eq]
  refine ⟨?_, Q_mono (by omega)⟩
  unfold Q
  exact (Nat.pow_le_pow_left (show 3 ≤ 5*k+1+1+4 by omega) _).trans
    (Nat.pow_le_pow_right (by omega) (by omega))

def recoverList (p : PosetCode) (t : ℕ) (r : Matrix) :=
  let l := List.range p.N
  let G := coverRows p
  let W := tagged p.N r
  let s := (step l G (t+1) W)^[3*l.length+1] (initial l G)
  output p (s.2.getD 0 ([],[])).2

theorem recoverList_eq (p : Poset) (t : ℕ) (r : Matrix)
    (hw : TreewidthLE (Covers p.code.rel) t) :
    recoverList p.code t r = Transfer.run p.code t r := by
  obtain ⟨⟨f,hf,hs⟩,_⟩ := optimize_correct p t r hw
  have e := execute (List.range p.code.N) (coverRows p.code) t
    (tagged p.code.N r) hs (by simpa using hf)
  unfold recoverList
  dsimp only
  rw [e.1]
  simp only [answer,routed_eq,Transfer.run,List.getD,List.getElem?_cons_zero,Option.getD]

end HasseJump.Frontier.Transfer.Traversal
