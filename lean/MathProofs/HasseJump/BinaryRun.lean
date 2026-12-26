import MathProofs.HasseJump.BinaryTable
import MathProofs.HasseJump.Recovery

/-! # Running the weighted schedule with binary tables -/
namespace HasseJump.Binary
open HasseTreedepth Param Finset

variable {V : Type} [DecidableEq V] (w : V × V → Word) (U : ℕ → List State)
  (cov : V → V → Bool) (v : V) (S : Schedule V)

def arcs (u : List State) (B : List V) (T : Rows) : Rows :=
  (List.range (B.length - 1)).foldl (fun t k =>
    bif cov v (B.getD k v) then introduce (w (v, B.getD k v)) u (B.length - 1) k t
    else bif cov (B.getD k v) v then introduce (w (B.getD k v, v)) u k (B.length - 1) t
    else t) T

def node (a : List V) (children : List Rows) : Rows :=
  let u := U (a.length + 1)
  arcs w cov v u (a ++ [v]) (children.foldl (fun t c => combine u t (shrink c)) (start u))

def tables : List Rows :=
  (List.range S.length).foldl (fun st i =>
    let p := S.getD i (v, [])
    let kids := (List.range i).filter fun j => isChild v S j i
    st ++ [node w U cov p.1 p.2 (kids.map fun j => st.getD j [])]) []

def compute : Word :=
  let st := tables w U cov v S
  let roots := (List.range S.length).filter fun i => (S.getD i (v, [])).2.length == 0
  (roots.map fun i => best ((st.getD i []).map Prod.snd)).foldl add []

private theorem transport {A B C D : Type} (f : A → B) (g : C → D)
    (p : A → C → A) (q : B → D → B)
    (h : ∀ a c, f (p a c) = q (f a) (g c)) (a : A) (l : List C) :
    f (l.foldl p a) = (l.map g).foldl q (f a) := by
  induction l generalizing a with
  | nil => rfl
  | cons c l ih => simp only [List.foldl_cons, List.map_cons, ih, h]

omit [DecidableEq V] in
theorem decode_arcs (u : List State) (B : List V) (T : Rows) :
    decode (arcs w cov v u B T) =
      weightedArcsFold (value ∘ w) u cov B v (decode T) := by
  unfold arcs weightedArcsFold
  conv_rhs => rhs; rw [← List.map_id (List.range (B.length - 1))]
  apply transport
  intro t k
  simp only [id_eq]
  cases cov v (B.getD k v) <;> cases cov (B.getD k v) v <;> simp [decode_introduce]

omit [DecidableEq V] in
theorem decode_node (a : List V) (children : List Rows) :
    decode (node w U cov v a children) =
      weightedNodeTab (value ∘ w) U cov a v (children.map decode) := by
  unfold node weightedNodeTab
  rw [decode_arcs, ← decode_start]
  congr 1
  apply transport
  intro t c
  rw [decode_combine, decode_shrink]

private theorem lookup (st : List Rows) (j : ℕ) :
    (st.map decode).getD j [] = decode (st.getD j []) := by
  simp only [List.getD, List.getElem?_map]
  cases st[j]? <;> rfl

theorem decode_tables :
    (tables w U cov v S).map decode = weightedStore (value ∘ w) U cov v S := by
  unfold tables weightedStore
  conv_rhs => rhs; rw [← List.map_id (List.range S.length)]
  change List.map decode _ = List.foldl _ (List.map decode []) _
  apply transport
  intro st i
  simp only [List.map_append, List.map_cons, List.map_nil, decode_node, List.map_map,
    Function.comp_def, id_eq, lookup]

private theorem sum_words (l : List Word) (a : Word) :
    value (l.foldl add a) = value a + (l.map value).sum := by
  induction l generalizing a with
  | nil => simp
  | cons b l ih => simp [ih, value_add, Nat.add_assoc]

theorem value_compute :
    value (compute w U cov v S) = weightedRun (value ∘ w) U cov v S := by
  unfold compute weightedRun
  rw [← decode_tables]
  simp only [sum_words, value, zero_add, List.map_map, Function.comp_def, value_best, lookup,
    decode]

end HasseJump.Binary
