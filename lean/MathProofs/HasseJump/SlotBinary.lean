import MathProofs.HasseJump.BinaryIndexCost
import MathProofs.HasseJump.SlotCorrect
import MathProofs.HasseTreedepth.BuildWeftCliqueWide

/-! # Binary cardinality indices on a supplied expression

The logical counter is the interpolated histogram query. Its implementation
cost is a premise, including the production of the binary answer. All work
between calls and the final vertex recovery are charged here.
-/

namespace HasseJump.Clique.Slots.Machine
open HasseTreedepth Param
open Binary (Word)

theorem value_digits (m a : ℕ) (h : a < 2^m) :
    Binary.value ((digits m 2 a).map (fun d => decide (d = 1))) = a := by
  induction m generalizing a with
  | zero =>
    rw [pow_zero] at h
    have : a = 0 := by omega
    subst a
    rfl
  | succ m ih =>
    rw [pow_succ] at h
    rw [digits_succ,List.map_cons,Binary.value,ih (a / 2) (by omega)]
    change (decide (a % 2 = 1)).toNat + 2 * (a / 2) = a
    by_cases b : a % 2 = 1
    · rw [decide_eq_true b,Bool.toNat_true]
      omega
    · rw [decide_eq_false b,Bool.toNat_false]
      omega

variable {K : Type} [DecidableEq K] {n : ℕ}

/-- A specification for a counter on chronological bit prefixes. The
extra digit accommodates the inclusive bound on the size of a family. -/
noncomputable def reply (t : Term (Fin n) K) (j : ℕ) (w : Word) : Word :=
  let d := ((questions (List.finRange n)).zip w).reverse
  (digits (2*n+1) 2 (query t j d)).map fun a => decide (a = 1)

theorem reply_length (t : Term (Fin n) K) (j : ℕ) (w : Word) :
    (reply t j w).length = 2*n+1 := by
  simp only [reply,List.length_map,digits_length]

variable {p : Poset} {t : Term (Fin p.code.N) K}

theorem reply_value (h : t.Presents true (Covers p.code.rel)) (j : ℕ) (w : Word) :
    Binary.value (reply t j w) =
      query t j ((questions (List.finRange p.code.N)).zip w).reverse := by
  apply value_digits
  apply lt_of_le_of_lt (query_bound h j _)
  rw [pow_succ]
  have : 0 < 2^(2*p.code.N) := Nat.pow_pos (by decide)
  omega

theorem reply_correct (h : t.Presents true (Covers p.code.rel)) (j : ℕ) :
    BinaryIndex.Answers (reply t j) (questions (List.finRange p.code.N)) (query t j) :=
  fun w _ => reply_value h j w

theorem seek_word (h : t.Presents true (Covers p.code.rel)) (j : ℕ) (i : Word) :
    (BinaryIndex.run (reply t j) (2*p.code.N) true i).1 = word t j (Binary.value i) := by
  simpa only [word,questions_length,List.length_finRange] using
    BinaryIndex.seek_eq (reply_correct h j) i

theorem rank_word (h : t.Presents true (Covers p.code.rel)) (j : ℕ)
    (S : Fin p.code.N → Fin p.code.N → Bool) :
    let qs := questions (List.finRange p.code.N)
    Binary.value (BinaryIndex.run (reply t j) (2*p.code.N) false (qs.map fun q => bit q S)).2 =
      PrefixRank.rank bit (query t j) S qs [] := by
  simpa only [questions_length,List.length_finRange] using
    BinaryIndex.rank_eq bit S (reply_correct h j)

/-- At any size the rank word of a member can be fed directly to the
other direction, including any high zeroes produced by addition. -/
theorem rank_roundtrip (h : t.Presents true (Covers p.code.rel)) {j : ℕ}
    {S : Fin p.code.N → Fin p.code.N → Bool} (mem : S ∈ atSize (coversB p.code.rel) j) :
    let qs := questions (List.finRange p.code.N)
    let i := (BinaryIndex.run (reply t j) (2*p.code.N) false (qs.map fun q => bit q S)).2
    Binary.value i < query t j [] ∧
      relation p.code.N (run (p.code,(BinaryIndex.run (reply t j) (2*p.code.N) true i).1)) = S := by
  have : IsStrictOrder _ p.code.rel := p.isPoset
  obtain ⟨d,hd⟩ := coversB_labelable (lt := p.code.rel)
  have pres : t.Presents true (fun x y => coversB p.code.rel x y = true) :=
    ⟨h.1,h.2.1,fun x y => (h.2.2 x y).trans (coversB_eq_true p.code.rel).symm⟩
  have all : ∀ x : Fin p.code.N, x ∈ List.finRange p.code.N := by simp
  have rank := rank_word h j S
  dsimp only at rank ⊢
  rw [seek_word h,run_index h,rank]
  exact (indices all pres d hd j).1 S mem

noncomputable def indexedVertices (p : PosetCode) (t : Term (Fin p.N) K) (j : ℕ) (i : Word) :=
  vertices (p,(BinaryIndex.run (reply t j) (2*p.N) true i).1)

theorem indexed_optimal (h : t.Presents true (Covers p.code.rel)) {i : Word}
    (hi : Binary.value i < query t (Extrema.best t) []) :
    ∃ w ∈ minJumpExts (R := p.code.rel) Finset.univ,
      indexedVertices p.code t (Extrema.best t) i = w.map Fin.val ∧
      ∀ x y, subsetAt (List.finRange p.code.N) t (Extrema.best t) (Binary.value i) x y = true →
        selOf p.code.rel (posUnder w) x y = true := by
  rw [indexedVertices,seek_word h]
  exact vertices_index h hi

/-- Keep the cursor computation abstract while charging the final scan.
The term, query and digit expansion play no role in this composition. -/
private theorem finish_time {A : Type} [Code A] {M : CostModel}
    {order : A → PosetCode} {result : A → BinaryIndex.Cursor} {u m T : A → ℕ}
    (get : PTS M order) (pu : PolyIn u csize)
    (read : M.Runs result (fun x => u x + m x * T x))
    (ps : PolyIn (fun x => csize (order x,result x)) csize) :
    ∃ overhead, PolyIn overhead csize ∧
      M.Runs (fun x => vertices (order x,(result x).1))
        (fun x => overhead x + m x * T x) := by
  have finish : PTS M fun q : PosetCode × BinaryIndex.Cursor => vertices (q.1,q.2.1) :=
    (PTS.fst.pair PTS.snd.fst').comp pts_vertices
  obtain ⟨v,load,pv⟩ := get.1
  obtain ⟨z,write,pz⟩ := finish.1
  have endCost := PolyIn.comp (f := fun x => (order x,result x)) pz ps
  have exec := M.comp (M.pair load read) write
  refine ⟨fun x => v x + u x + z (order x,result x),(pv.add pu).add endCost,?_⟩
  refine M.mono exec ?_
  intro x
  change v x + (u x + m x * T x) + z (order x,result x) ≤
    v x + u x + z (order x,result x) + m x * T x
  omega

/-- Bound the scan for any short-word service before instantiating it
with the expression counter. Only the length of a reply matters here. -/
theorem service_time {A : Type} [Code A] {M : CostModel}
    {order : A → PosetCode} {m : A → ℕ} {index : A → Word}
    {ask : A × Word → Word} {τ : A × Word → ℕ} {T : A → ℕ}
    (get : PTS M order) (n : PTS M m) (arg : PTS M index) (call : M.Runs ask τ)
    (time : ∀ x (w : Word), w.length ≤ m x → τ (x,w) ≤ T x)
    (short : ∀ x (w : Word), w.length ≤ m x → (ask (x,w)).length ≤ m x+1) :
    ∃ overhead, PolyIn overhead csize ∧
      M.Runs (fun x => vertices (order x,
        (BinaryIndex.run (fun w => ask (x,w)) (m x) true (index x)).1))
        (fun x => overhead x + m x * T x) := by
  obtain ⟨u,pu,read⟩ := BinaryIndex.run_time (m := m) (ask := ask) (T := T)
    n (PTS.const true) arg call time short
  let result := fun x => BinaryIndex.run (fun w => ask (x,w)) (m x) true (index x)
  have pm : PolyIn m csize := n.2.mono fun _ => by simp
  have ps : PolyIn (fun x => csize (order x,result x)) csize := by
    refine ((get.2.add (((PolyIn.const 9).mul pm).add (PolyIn.const 6))).add
      (PolyIn.const 1)).mono fun x => ?_
    rw [csize_prod]
    have bound : csize (result x) ≤ 9*m x+6 :=
      BinaryIndex.cursor_size (m := m x) (ask := fun w => ask (x,w))
        (short x) true (index x) (List.range (m x))
        List.length_range.le
    exact Nat.add_le_add_right (Nat.add_le_add_left bound _) _
  exact finish_time (u := u) (result := result) (m := m) (T := T) get pu read ps

/-- The input type carries the presentation and binary index in the
caller's encoding. Only extraction of the matrix and index is assumed
polynomial. T includes the entire reply, including the choice of j if
it has to be computed. -/
theorem indexed_time {A : Type} [Code A] {M : CostModel}
    {order : A → PosetCode} (term : (x : A) → Term (Fin (order x).N) K)
    (j : A → ℕ) {index : A → Word} {τ : A × Word → ℕ} {T : A → ℕ}
    (get : PTS M order) (arg : PTS M index)
    (call : M.Runs (fun q : A × Word => reply (term q.1) (j q.1) q.2) τ)
    (time : ∀ x (w : Word), w.length ≤ 2*(order x).N → τ (x,w) ≤ T x) :
    ∃ overhead, PolyIn overhead csize ∧
      M.Runs (fun x => indexedVertices (order x) (term x) (j x) (index x))
        (fun x => overhead x + 2*(order x).N * T x) := by
  exact service_time (m := fun x => 2*(order x).N)
    (ask := fun q => reply (term q.1) (j q.1) q.2) (T := T)
    get ((PTS.const 2).mul (get.comp pts_N)) arg call time
    (fun x w _ => (reply_length (term x) (j x) w).le)

end HasseJump.Clique.Slots.Machine
