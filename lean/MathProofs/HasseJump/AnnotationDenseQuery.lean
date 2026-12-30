import MathProofs.HasseJump.AnnotationDenseTime
import MathProofs.HasseJump.AnnotationMaximum

/-! # Direct prefix counts and both index walks

The number of generated masks fixes the word width. An entire column
list shares the root frame of one traversal. The equality with the
prepared interface includes padding and holds on overlong prefixes.
-/

namespace HasseJump.Clique.Verifier.Sparse.Dense
open HasseTreedepth Param
open Binary (Word value)
open Slots.Syntax (named)
noncomputable section

variable {k n : ℕ} {M : CostModel}

def input (ks : List (Fin k)) (t : Term (Fin n) (Fin k)) : Input k := (n,ks,named t)

def route (q : Input k) : Routes.Input := ((q.1,q.2.1.map Fin.val),q.2.2)

def width (q : Input k) := (Routes.generate (route q)).1.length

theorem pts_route : PTS M (route (k := k)) := by
  have val : PTS M fun i : Fin k => i.val := PTS.ident.recode fun _ => rfl
  have ks : PTS M fun q : Input k => q.2.1.map Fin.val :=
    PTS.map₂ (F := fun _ => Fin.val) PTS.snd.fst' (PTS.snd.comp val)
  exact (PTS.fst.pair ks).pair PTS.snd.snd'

theorem pts_width : PTS M (width (k := k)) :=
  PTS.length' (pts_route.comp Routes.pts_generate).fst'

variable {ks : List (Fin k)} {t : Term (Fin n) (Fin k)}

theorem width_eq (all : ∀ i, i ∈ ks) (valid : t.Valid) (full : ∀ x, x ∈ t.verts) :
    width (input ks t) = (table ks t).width := by
  change (Routes.generate (Routes.input ks t)).1.length = _
  rw [Routes.generate_eq ks valid full,(table_matches all t).width,Counter.width_eq]
  exact List.length_map _

variable [NeZero k]

abbrev Root (k : ℕ) := ℕ × Bool × Frame k

def root (q : Input k) (w : Word) : Root k :=
  let m := width q
  let s := q.2.2.foldl (tick (q.2.1,q.1,m+1,w)) (0,[])
  (m+1,decide (w.length ≤ m),s.2.getD 0 [])

def read (z : Root k) (j : ℕ) :=
  collect z.1 z.2.2 fun u => z.2.1 && pass u.1 && decide (u.2 = j)

def ask (q : Input k) (j : ℕ) (w : Word) := read (root q w) j

def columns (q : Input k) (w : Word) (js : List ℕ) := js.map (read (root q w))

def index (q : Input k) (j : ℕ) := BinaryIndex.run (ask q j) (width q)

theorem ask_length (q : Input k) (j : ℕ) (w : Word) : (ask q j w).length = width q + 1 := by
  rw [ask,read,collect_length]
  rfl

theorem ask_value (all : ∀ i, i ∈ ks) (valid : t.Valid) (full : ∀ x, x ∈ t.verts)
    (j : ℕ) (w : Word) : value (ask (input ks t) j w) = count ks t w j := by
  let m := (table ks t).width
  obtain ⟨x,eq,h⟩ := scan all valid w (m+1) 0 []
  rw [List.drop_zero] at h
  let test := fun u : Row (Fin k) => decide (w.length ≤ m) && pass u.1 && decide (u.2 = j)
  have answer : ask (input ks t) j w = collect (m+1) x test := by
    rw [ask,root,width_eq all valid full]
    change read (m+1,decide (w.length ≤ m),
      ((named t).foldl (tick (ks,n,m+1,w)) (0,[])).2.getD 0 []) j = _
    rw [eq]
    rfl
  have spec : Same (m+1) (value (collect (m+1) x test)) (count ks t w j) := by
    simpa only [count,test,m,Bool.and_eq_true,decide_eq_true_eq,and_assoc] using h.collect test
  have bound : count ks t w j ≤ ∑ z ∈ (table ks t).query w, z.2 := by
    simp only [count,Ledger.eval]
    apply Finset.sum_le_sum
    intro z _
    split <;> simp
  have le : count ks t w j ≤ 2^m := bound.trans (mass all t w)
  rw [answer]
  exact CountWord.exact_value (k := m+1) spec (collect_length _ _ _).le
    (le.trans_lt (Nat.pow_lt_pow_succ (by decide)))

theorem ask_eq (all : ∀ i, i ∈ ks) (valid : t.Valid) (full : ∀ x, x ∈ t.verts)
    (j : ℕ) : ask (input ks t) j = Circuit.ask (Circuit.prepare ks t) j := by
  funext w
  apply Slots.Packed.same_word
  · rw [ask_length,Circuit.ask_length,width_eq all valid full] <;> rfl
  · rw [ask_value all valid full,Circuit.ask_eq all]

theorem columns_eq (all : ∀ i, i ∈ ks) (valid : t.Valid) (full : ∀ x, x ∈ t.verts)
    (w : Word) (js : List ℕ) :
    columns (input ks t) w js = Circuit.columns (Circuit.prepare ks t) w js := by
  rw [Circuit.columns_eq]
  change (js.map fun j => ask (input ks t) j w) = _
  simp only [ask_eq all valid full]

theorem index_eq (all : ∀ i, i ∈ ks) (valid : t.Valid) (full : ∀ x, x ∈ t.verts)
    (j : ℕ) : index (input ks t) j = Circuit.index (Circuit.prepare ks t) j := by
  rw [index,ask_eq all valid full,width_eq all valid full] <;> rfl

end
end HasseJump.Clique.Verifier.Sparse.Dense
