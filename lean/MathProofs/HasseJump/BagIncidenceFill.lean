import MathProofs.HasseJump.BagIncidenceValue
import MathProofs.HasseJump.BagCompletionReport

/-! # Scanning missing pairs with numerical height-two decisions

The mutable part of the graph is a list of successful insertions.
Neither failures nor copies of the original Hasse edges enter it.
-/

namespace HasseJump.Frontier.Exact.Incidence.Coded
open HasseTreedepth Param Completion

abbrev Saved := List (ℕ × ℕ)

def pending (P : Poset) : Saved :=
  (List.range P.code.N ×ˢ List.range P.code.N).filter fun p =>
    decide (p.1 < p.2) && !Pairs.edge P p.1 p.2

def jobs (q : Poset × ℕ) : Saved :=
  bif decide (2 ≤ q.2) then pending q.1 else []

def matchesPair (x y : ℕ) (p : ℕ × ℕ) :=
  (decide (x = p.1) && decide (y = p.2)) || (decide (x = p.2) && decide (y = p.1))

def edge (P : Poset) (s : Saved) (x y : ℕ) :=
  (decide (x = y) || Pairs.edge P x y) || s.any (matchesPair x y)

def current (P : Poset) (s : Saved) := relation (edge P s) P.code.N

def attempt (q : Poset × ℕ) (s : Saved) (p : ℕ × ℕ) : Question :=
  (q.2, lower (edge q.1 (p :: s)) q.1.code.N)

def insertIf (d : Question → Bool) (q : Poset × ℕ) (s : Saved) (p : ℕ × ℕ) :=
  if d (attempt q s p) then p :: s else s

def complete (d : Question → Bool) (q : Poset × ℕ) :=
  (jobs q).foldl (insertIf d q) []

def result (d : Question → Bool) (P : Poset) :=
  (value d P,complete d (P,value d P))

variable {d : Question → Bool} (P : Poset)

theorem pending_eq : pending P = (missing P).map (Prod.map Fin.val Fin.val) := by
  classical
  rw [pending,missing,← List.map_coe_finRange_eq_range,HasseTreedepth.List.map_product,
    List.filter_map]
  refine congrArg (List.map (Prod.map Fin.val Fin.val))
    (List.filter_congr fun p _ => Bool.eq_iff_iff.mpr ?_)
  change (decide (p.1.val < p.2.val) && !Pairs.edge P p.1.val p.2.val) = true ↔ _
  simp only [Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',Bool.eq_false_iff,ne_eq,
    Pairs.edge_iff,decide_eq_true_eq] <;> exact Iff.rfl

theorem current_nil : current P [] = Completion.base P := by
  funext x y
  apply propext
  simp only [current,relation,edge,Bool.or_eq_true,Pairs.edge_iff,decide_eq_true_eq,
    Fin.val_inj,List.any_nil,Bool.false_eq_true,or_false,Completion.base]

theorem current_cons (s : Saved) (p : Fin P.code.N × Fin P.code.N) :
    current P (Prod.map Fin.val Fin.val p :: s) = joinPair (current P s) p := by
  rcases p with ⟨i,j⟩
  funext x y
  apply propext
  simp only [current,relation,edge,List.any_cons,matchesPair,Prod.map,
    Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,Fin.val_inj,joinPair]
  tauto

theorem simulate (ok : Correct d) {k : ℕ} (room : 2 ≤ k)
    {ask : (Fin P.code.N → Fin P.code.N → Prop) → Bool} (dec : Decides ask k)
    (ps : List (Fin P.code.N × Fin P.code.N)) (s : Saved) :
    current P ((ps.map (Prod.map Fin.val Fin.val)).foldl (insertIf d (P,k)) s) =
      fill ask (current P s) ps := by
  induction ps generalizing s with
  | nil => rfl
  | cons p ps ih =>
    let a := Prod.map Fin.val Fin.val p
    have eq : d (attempt (P,k) s a) = ask (joinPair (current P s) p) := by
      apply Bool.eq_iff_iff.mpr
      change d (k,lower (edge P (a :: s)) P.code.N) = true ↔ _
      rw [ok k room _,lower_iff _ _ room,dec (joinPair (current P s) p)]
      change TreewidthLE (current P (Prod.map Fin.val Fin.val p :: s)) k ↔ _
      rw [current_cons]
    rw [List.map_cons,List.foldl_cons,ih,fill]
    rw [insertIf,eq]
    by_cases yes : ask (joinPair (current P s) p) = true
    · simp only [ite_eq_left yes,current_cons]
    · simp only [ite_eq_right yes]

theorem complete_spec (ok : Correct d) (room : 2 ≤ treewidth (HasseAdj P.code.rel)) :
    let H := current P (result d P).2
    let w := treewidth (HasseAdj P.code.rel)
    Inside (HasseAdj P.code.rel) H ∧ TreewidthLE H w ∧ Sealed H w := by
  classical
  let w := treewidth (HasseAdj P.code.rel)
  let ask := fun J : Fin P.code.N → Fin P.code.N → Prop => decide (TreewidthLE J w)
  have dec : Decides ask w := fun _ => decide_eq_true_iff
  have same : current P (result d P).2 = fill ask (Completion.base P) (missing P) := by
    change current P (complete d (P,value d P)) = _
    rw [value_eq ok]
    change current P ((bif decide (2 ≤ w) then pending P else []).foldl
      (insertIf d (P,w)) []) = _
    rw [decide_eq_true room,Bool.cond_true,pending_eq,simulate P ok room dec,current_nil]
  dsimp only
  rw [same]
  obtain ⟨inc,fit,closed⟩ := fill_spec dec (base_width P) (missing P) (covers P)
  exact ⟨fun x y e => inc x y (.inr e),fit,closed⟩

theorem tape_spec (ok : Correct d) (room : 2 ≤ treewidth (HasseAdj P.code.rel)) :
    let T := Completion.tree P (current P (result d P).2) (P.code.N+1) Finset.univ ∅
    BagTree.Valid (HasseAdj P.code.rel) T (result d P).1 ∧
      (BagTree.write Fin.val T).length = 2*P.code.N+1 := by
  obtain ⟨inc,fit,closed⟩ := complete_spec P ok room
  have eq : (result d P).1 = treewidth (HasseAdj P.code.rel) := value_eq ok P
  dsimp only
  rw [eq]
  exact extract (P := P) inc fit closed

end HasseJump.Frontier.Exact.Incidence.Coded
