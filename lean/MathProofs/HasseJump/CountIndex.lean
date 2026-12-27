import MathProofs.HasseJump.CountOutput
import MathProofs.HasseJump.BinaryIndexCost
import MathProofs.HasseJump.BinaryCorrect

/-! # Binary indices for maximum-score required subsets

Ask about all ordered pairs in row-major order. A generator provides a
signed table program and flags for each prefix. Its cost and output size
may depend on the width. The arithmetic and both index walks are charged.
-/

namespace HasseJump.CountProgram
open Binary (Word value pairs)
open HasseTreedepth Param SignedDecisions

abbrev Job := ℕ × Plan × Flags

/-- Adapt the root word to the binary indexer's one-bit-per-question
budget. For n = 1 this shortens the word, so a second bound is needed. -/
def reply (q : Job) := takeB (q.1*q.1+1) (finish q.1 q.2.1 q.2.2)

theorem pts_reply {M : CostModel} : PTS M reply := by
  have n : PTS M fun q : Job => q.1 := PTS.fst
  exact pts_takeB ((n.mul n).add (PTS.const 1)) pts_finish

def walk (n : ℕ) (make : Word → Job) (seek : Bool) (arg : Word) :=
  BinaryIndex.run (fun w => reply (make w)) (n*n) seek arg

variable (P : Poset) (v : Sheets.Weight (Fin P.code.N)) (make : Word → Job)

def Supplies : Prop :=
  ∀ w : Word, w.length ≤ P.code.N * P.code.N →
    let d := ((pairs P.code.N).zip w).reverse
    (make w).1 = P.code.N ∧
    Reads (make w).2.1 (make w).2.2
      (Sheets.optimal (Sheets.fixes d) v (Sheets.selected P) (coversB P.code.rel))
      (fun r => Sheets.atLevel (coversB P.code.rel) d (Sheets.baseline P v) r.1 r.2)

theorem pairs_length (n : ℕ) : (pairs n).length = n*n := by
  change (List.finRange n ×ˢ List.finRange n).length = n*n
  rw [List.length_product,List.length_finRange]

theorem reply_eq {q : Job} {n m : ℕ} (size : q.1 = n)
    (eq : value (finish n q.2.1 q.2.2) = m) (le : m ≤ 2^(n*n)) :
    value (reply q) = m := by
  have fits := CountWord.reduce (n*n+1) (finish n q.2.1 q.2.2)
  rw [eq] at fits
  rw [reply,size]
  refine CountWord.exact_value fits (by simp [takeB]) ?_
  rw [pow_succ]
  have : 0 < 2^(n*n) := Nat.pow_pos (by decide)
  omega

theorem answers (h : Supplies P v make) :
    BinaryIndex.Answers (fun w => reply (make w)) (pairs P.code.N) (Sheets.counter P v) := by
  classical
  intro w hw
  rw [pairs_length] at hw
  obtain ⟨size,rows⟩ := h w hw
  let d := ((pairs P.code.N).zip w).reverse
  have ok := separator P v d rows
  have le : Sheets.counter P v d ≤ 2^(P.code.N*P.code.N) := by
    rw [Sheets.counter_eq]
    have bound := Finset.card_le_univ (PrefixRank.fiber bit (winners v P.code.rel) d)
    simpa only [Selection,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,pow_mul] using bound
  exact reply_eq size ok le

/-- All ordered pairs distinguish any family of Boolean matrices. -/
theorem inverse_family (n : ℕ) (gen : Word → Job) (family : Finset (Selection (Fin n)))
    (c : PrefixRank.Decisions (Fin n × Fin n) → ℕ)
    (correct : ∀ d, c d = (PrefixRank.fiber bit family d).card)
    (ans : BinaryIndex.Answers (fun w => reply (gen w)) (pairs n) c) :
    let bits := fun S : Selection (Fin n) => (pairs n).map fun e => bit e S
    let rank := fun S => (walk n gen false (bits S)).2
    let read := fun i => (walk n gen true i).1
    (∀ S ∈ family, value (rank S) < c [] ∧ read (rank S) = bits S) ∧
    ∀ i, value i < c [] → ∃ S ∈ family, value (rank S) = value i ∧ read i = bits S := by
  have seek (i : Word) : (walk n gen true i).1 =
      PrefixRank.unrank c (pairs n) [] (value i) := by
    simpa only [walk,pairs_length] using BinaryIndex.seek_eq ans i
  have rank (S : Selection (Fin n)) :
      value (walk n gen false ((pairs n).map fun e => bit e S)).2 =
        PrefixRank.rank bit c S (pairs n) [] := by
    simpa only [walk,pairs_length] using BinaryIndex.rank_eq bit S ans
  have sep : Separates ((pairs n).map bit) family := by
    intro S _ T _ agree
    funext x y
    have mem : (x,y) ∈ pairs n := List.mem_product.mpr ⟨by simp,by simp⟩
    exact agree _ (List.mem_map_of_mem (f := bit) mem)
  obtain ⟨forward,back⟩ := PrefixRank.inverse bit family c correct (pairs n) sep
  dsimp only
  constructor
  · intro S mem
    rw [seek,rank]
    exact forward S mem
  · intro i hi
    obtain ⟨S,mem,eq,bits⟩ := back (value i) hi
    exact ⟨S,mem,(rank S).trans eq,(seek i).trans bits⟩

/-- Both inverse laws use binary indices. Zero-weight choices remain
distinct, even if one extension realizes several winning subsets. -/
theorem inverse (h : Supplies P v make) :
    let n := P.code.N
    let bits := fun S : Selection (Fin n) => (pairs n).map fun e => bit e S
    let rank := fun S => (walk n make false (bits S)).2
    let read := fun i => (walk n make true i).1
    let total := Sheets.counter P v []
    let win := winners v P.code.rel
    (∀ S ∈ win, value (rank S) < total ∧ read (rank S) = bits S) ∧
    ∀ i, value i < total → ∃ S ∈ win, value (rank S) = value i ∧ read i = bits S :=
  inverse_family P.code.N make (winners v P.code.rel) (Sheets.counter P v)
    (Sheets.counter_eq P v) (answers P v make h)

/-- T and B bound generation time and code size of the job on a prefix.
The exponents for arithmetic are independent of these two bounds. -/
theorem walk_time {A : Type} [Code A] {M : CostModel}
    {N T B : A → ℕ} {mode : A → Bool} {arg : A → Word}
    {build : A × Word → Job} {τ : A × Word → ℕ}
    (n : PTS M N) (b : PTS M mode) (a : PTS M arg) (gen : M.Runs build τ)
    (bound : ∀ x (w : Word), w.length ≤ N x*N x →
      (build (x,w)).1 = N x ∧ τ (x,w) ≤ T x ∧ csize (build (x,w)) ≤ B x) :
    ∃ (overhead : A → ℕ) (C e : ℕ), PolyIn overhead csize ∧
      M.Runs (fun x => walk (N x) (fun w => build (x,w)) (mode x) (arg x))
        (fun x => overhead x + (N x*N x) * (T x + C * (B x + 1)^e)) := by
  obtain ⟨u,run,C,e,cost⟩ := (pts_reply (M := M)).1
  let cap := fun x => T x + C * (B x + 1)^e
  have time (x : A) (w : Word) (hw : w.length ≤ N x*N x) :
      τ (x,w) + u (build (x,w)) ≤ cap x := by
    obtain ⟨_,t,s⟩ := bound x w hw
    exact Nat.add_le_add t ((cost _).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ s) _)))
  have short (x : A) (w : Word) (hw : w.length ≤ N x*N x) :
      (reply (build (x,w))).length ≤ N x*N x+1 := by
    simp only [reply,takeB,List.length_map,List.length_range,(bound x w hw).1,le_refl]
  obtain ⟨over,poly,exec⟩ := BinaryIndex.run_time (n.mul n) b a (M.comp gen run) time short
  exact ⟨over,C,e,poly,exec⟩

end HasseJump.CountProgram
