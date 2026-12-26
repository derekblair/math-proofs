import HasseDecode
import HasseSeek
import HasseUniform

/-! Apply the indexed read to the original comparison matrix,
and allow arbitrary high-zero padding in the counted body's return
word. Only a numerical invariant on that word remains necessary. -/
namespace HasseCounting.Stack
open HasseVertexCoverFPT

section Access
variable {K L : Type} [DecidableEq K] (b : Bank K) (s : Store K)
    (p : Program K L) (scan : L) (back exit : Bool → L)

theorem indexed_read (go : p scan = seekCode b scan back id)
    (ret : ∀ d, p (back d) = restoreCode b back exit d)
    (x : List Bool) (i : ℕ) (h : i < x.length) :
    Trace p (some scan) (bank b s x (List.replicate i true) [])
      (some (exit x[i])) (bank b s x (List.replicate i true) []) (2*i+2) := by
  have e : x.take i ++ x[i] :: x.drop (i+1) = x := by
    rw [← List.drop_eq_getElem_cons h,List.take_append_drop]
  have f := seek_trace b scan back exit id s p go ret (x.take i) (x.drop (i+1)) x[i]
  simpa only [id_eq,e,List.length_take,min_eq_left h.le] using f

theorem read_comparison (go : p scan = seekCode b scan back id)
    (ret : ∀ d, p (back d) = restoreCode b back exit d)
    (I : Input) (i j : Fin I.n) :
    let a := (finProdFinEquiv (i,j)).val
    let t := bank b s (comparisonBits I) (List.replicate a true) []
    Trace p (some scan) t (some (exit (I.ltTable i j))) t (2*a+2) ∧
      2*a+2 ≤ 2*I.n*I.n := by
  intro a t
  have ha : a < I.n*I.n := (finProdFinEquiv (i,j)).isLt
  have m : a < (comparisonBits I).length := by
    rw [comparisonBits,Exec.matrix_flat,List.length_ofFn]
    exact ha
  have e : (comparisonBits I)[a] = I.ltTable i j := by
    have g := congrFun (congrFun (Exec.entry_eq I.n I.ltTable) i) j
    change ((comparisonBits I)[a]?).getD false = _ at g
    rwa [List.getElem?_eq_getElem m,Option.getD_some] at g
  rw [← e,Nat.mul_assoc]
  exact ⟨indexed_read b s p scan back exit go ret _ _ m,by omega⟩

end Access

variable {K L : Type} [DecidableEq K] (entry : L) (p : Body K L)

def Computes (f : ℕ → ℕ) (d : ℕ) : Prop :=
  ∀ (I : Input) (k : ℕ), hasCoverAtMost I k → ∃ n w,
    Trace (framed entry p) (some (.body entry)) (start I)
      (some .trim) (slots [] [] w.reverse []) n ∧
    value w = count I ∧ n+w.length ≤ f k*((encodeInput I).length+1)^d

theorem computes_realizes {f : ℕ → ℕ} {d : ℕ} (h : Computes entry p f d) :
    Realizes entry p f d := by
  intro I k hit
  obtain ⟨n,w,t,e,b⟩ := h I k hit
  obtain ⟨pad,hw⟩ := pad_word w
  rw [e] at hw
  refine ⟨n,pad,?_,?_⟩
  · rw [hw,List.reverse_append,List.reverse_replicate] at t
    exact t
  · rw [hw,List.length_append,List.length_replicate] at b
    omega

theorem time_of_computes [Fintype K] [Fintype L]
    {f : ℕ → ℕ} {d : ℕ} (hf : Nat.Primrec f) (h : Computes entry p f d) :
    BooleanTime (max 1 d) :=
  boolean_of_body entry p hf (computes_realizes entry p h)

theorem headline_of_computes [Fintype K] [Fintype L]
    {f : ℕ → ℕ} {d : ℕ} (hf : Nat.Primrec f) (h : Computes entry p f d) :
    HasseCoverCountingFPT :=
  (time_of_computes entry p hf h).original

end HasseCounting.Stack
