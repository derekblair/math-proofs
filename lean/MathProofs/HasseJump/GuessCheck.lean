import MathProofs.HasseJump.TraversalCost

/-! # Testing one width guess on a stack of region and interface lists

There are no join jobs, routed matrices or weighted tables here. A bad
split clears the stack and returns false. A pending region with m interior
vertices requires at most 2m+1 steps, including when the test fails.
-/
namespace HasseJump.Frontier.Transfer.Traversal.Probe
open Binary (Graph)
open Transport Finset

abbrev Work := List (List ℕ × List ℕ)
abbrev Store := Bool × Work

def boundary (xs : List ℕ) (k : ℕ) (a : List ℕ) :=
  (listing xs a.toFinset).take (4*k)

def expand (xs : List ℕ) (g : Graph) (k : ℕ) (d a : List ℕ) (tail : Work) : Store :=
  let b := boundary xs k a
  let q := forkSplit xs g k d b
  let r := regions xs k d.toFinset b.toFinset q
  if checkSplit g k d (markList xs k d b) q.1 q.2 then
    (true,(r.2.1,r.2.2.1) :: (r.2.2.2.1,r.2.2.2.2) :: tail)
  else (false,[])

def advance (xs : List ℕ) (g : Graph) (k : ℕ) (s : Store) : Store :=
  let p := s.2.getD 0 ([],[])
  if s.2.length = 0 then s else
  if p.1.length ≤ 5*k+1 then (true,s.2.tail) else expand xs g k p.1 p.2 s.2.tail

def start (xs : List ℕ) : Store := (true,[(xs,[])])

def test (xs : List ℕ) (g : Graph) (t : ℕ) :=
  ((List.range (2*xs.length+1)).foldl (fun s _ => advance xs g (t+1) s) (start xs)).1

private theorem clean_first (l : List (Pattern ℕ))
    (h : ∀ p ∈ l, p.1.Nodup ∧ p.2.Nodup) :
    (l.getD 0 ([],[])).1.Nodup ∧ (l.getD 0 ([],[])).2.Nodup := by
  cases l with
  | nil => exact ⟨List.nodup_nil,List.nodup_nil⟩
  | cons p _ => exact h p List.mem_cons_self

private theorem clean_split (xs : List ℕ) (g : Graph) (k : ℕ) (d b : List ℕ)
    (nd : d.Nodup) :
    (forkSplit xs g k d b).1.Nodup ∧ (forkSplit xs g k d b).2.Nodup := by
  unfold forkSplit chooseSplit
  apply clean_first
  intro p hp
  obtain ⟨q,_,rfl⟩ := List.mem_map.mp (List.mem_filter.mp hp).1
  exact ⟨nd.filter _,nd.filter _⟩

variable {V : Type} [DecidableEq V] (f : V ↪ ℕ) (xs : List V)
  (tot : ∀ x, x ∈ xs) (nd : xs.Nodup) (G : V → V → Prop) [DecidableRel G]
  (g : Graph) (rel : ∀ x y, entry g (f x) (f y) ↔ G x y)

def names (D : Finset V) := listing (xs.map f) (D.map f)

include tot in
private theorem restore (D : Finset V) : (names f xs D).toFinset = D.map f := by
  rw [names,listed_map,toSet,show (listing xs D).toFinset = D by ext; simp [listed xs tot]]

include tot nd in
private theorem length_names (D : Finset V) : (names f xs D).length = D.card := by
  rw [names,listed_map,List.length_map,list_size xs tot nd]

include tot nd rel in
private theorem checked (k : ℕ) (D B : Finset V) :
    let d := names f xs D
    let b := names f xs B
    let q := forkSplit (xs.map f) g k d b
    let W := marks xs k D B
    checkSplit g k d (markList (xs.map f) k d b) q.1 q.2 =
      good G k D W (terminalCut xs G k D W) := by
  have clean (A : Finset V) : (names f xs A).Nodup := (nd.map f.injective).filter _
  let d := names f xs D
  let b := names f xs B
  let q := forkSplit (xs.map f) g k d b
  let w := markList (xs.map f) k d b
  have hw : w.Nodup := (nd.map f.injective).filter _
  obtain ⟨hz,ha⟩ := clean_split (xs.map f) g k d b (clean D)
  dsimp only
  rw [checkSplit_spec g k d w q.1 q.2 (clean D) hw hz ha]
  dsimp only [w,q,d,b]
  rw [markList_eq _ _ _ _ (clean B),restore f xs tot D,restore f xs tot B,marks_map]
  let W := marks xs k D B
  change good (fun x y => entry g x y) k (D.map f) (names f xs W).toFinset
    (decodePair (forkSplit (xs.map f) g k (names f xs D) (names f xs B))) = _
  rw [restore f xs tot W]
  unfold names
  rw [split_eq f xs tot nd G g rel]
  exact valid f G (fun x y => entry g x y) rel k D W _

include tot nd rel in
theorem expand_eq (k : ℕ) (D B : Finset V) (small : B.card ≤ 4*k) (tail : Work) :
    let W := marks xs k D B
    let q := terminalCut xs G k D W
    let T := D ∩ q.1
    let X := W ∪ T
    let L := q.2 ∪ T
    let R := ((D \ q.1) \ q.2) ∪ T
    expand (xs.map f) g k (names f xs D) (names f xs B) tail =
      if good G k D W q then
        (true,(names f xs L,names f xs (L ∩ X)) ::
          (names f xs R,names f xs (R ∩ X)) :: tail)
      else (false,[]) := by
  have cap : boundary (xs.map f) k (names f xs B) = names f xs B := by
    rw [boundary,restore f xs tot]
    exact List.take_of_length_le ((length_names f xs tot nd B).le.trans small)
  have eq := split_eq f xs tot nd G g rel k D B
  have left := congrArg Prod.fst eq
  have right := congrArg Prod.snd eq
  simp only [decodePair,sets] at left right
  simp only [expand,cap,checked f xs tot nd G g rel,regions,restore f xs tot]
  simp only [names,left,right,marks_map,← map_inter,← map_union,← map_sdiff]

private theorem idle (l : List ℕ) (c : Graph) (k i : ℕ) (b : Bool) :
    (advance l c k)^[i] (b,[]) = (b,[]) := by
  induction i with
  | zero => rfl
  | succ i ih => simp only [Function.iterate_succ_apply',ih,advance,List.length_nil,if_pos rfl]

private theorem cons_step (l : List ℕ) (c : Graph) (k : ℕ) (d a : List ℕ) (tail : Work) :
    advance l c k (true,(d,a) :: tail) =
      if d.length ≤ 5*k+1 then (true,tail) else expand l c k d a tail := by
  simp [advance]

include tot nd rel in
/-- A tail whose eventual answer is v can be left pending while testing
the head. A failed check discards that tail, even inside the left child. -/
theorem visit (t h : ℕ) (D B : Finset V) (bd : B ⊆ D) (small : B.card ≤ 4*(t+1))
    (fuel : (D \ B).card ≤ h) (tail : Work) (v : Bool) (m : ℕ)
    (rest : ∀ i ≥ m, ((advance (xs.map f) g (t+1))^[i] (true,tail)).1 = v) :
    ∀ i ≥ 2*(D \ B).card+1+m,
      ((advance (xs.map f) g (t+1))^[i]
        (true,(names f xs D,names f xs B) :: tail)).1 =
        (passes xs G (terminalCut xs G) (t+1) h D B && v) := by
  induction h generalizing D B tail v m with
  | zero =>
    rw [card_sdiff_of_subset bd] at fuel
    intro i hi
    cases i
    · omega
    rename_i i
    have leaf : D.card ≤ 5*(t+1)+1 := by omega
    rw [Function.iterate_succ_apply,cons_step,length_names f xs tot nd,if_pos leaf,
      rest i (by omega),passes,Bool.true_and]
  | succ h ih =>
    intro i hi
    cases i
    · omega
    rename_i i
    rw [Function.iterate_succ_apply,cons_step,length_names f xs tot nd,passes]
    by_cases leaf : D.card ≤ 5*(t+1)+1
    · simp only [if_pos leaf,rest i (by omega),Bool.true_and]
    simp only [if_neg leaf,expand_eq f xs tot nd G g rel (t+1) D B small tail]
    let W := marks xs (t+1) D B
    let q := terminalCut xs G (t+1) D W
    by_cases ok : good G (t+1) D W q = true
    · rw [if_pos ok,ok,Bool.true_and,Bool.and_assoc]
      obtain ⟨bw,wd,w⟩ := marks_spec xs tot nd (t+1) D B bd small (by omega)
      have cut := ok
      simp only [good,decide_eq_true_eq] at cut
      obtain ⟨sz,ad,cl,sa,sb⟩ := cut
      let T := D ∩ q.1
      let X := W ∪ T
      let L := q.2 ∪ T
      let R := ((D \ q.1) \ q.2) ∪ T
      obtain ⟨_,_,_,_,_,_,left,right,total⟩ :=
        split_bounds G bd small bw wd w sz ad cl sa sb
      change (L \ (L ∩ X)).card + (R \ (R ∩ X)).card < (D \ B).card at total
      have r := ih R (R ∩ X) inter_subset_left right (by omega) tail v m rest
      exact ih L (L ∩ X) inter_subset_left left (by omega)
        ((names f xs R,names f xs (R ∩ X)) :: tail) _ _ r i (by omega)
    · rw [if_neg ok,idle]
      simp only [Bool.eq_false_iff.mpr ok,Bool.false_and]

include tot nd rel in
theorem test_eq (t : ℕ) : test (xs.map f) g t = accepts xs G t := by
  have full : names f xs xs.toFinset = xs.map f := by
    rw [names,listed_map]
    have eq : listing xs xs.toFinset = xs := by
      apply List.filter_eq_self.mpr
      exact fun _ hx => decide_eq_true (List.mem_toFinset.mpr hx)
    rw [eq]
  have empty : names f xs ∅ = [] := by simp [names,listing]
  have card : (xs.toFinset \ (∅ : Finset V)).card = xs.length := by
    rw [sdiff_empty,List.toFinset_card_of_nodup nd]
  have ans := visit f xs tot nd G g rel t xs.length xs.toFinset ∅ (empty_subset _)
    (by simp) card.le [] true 0 (fun i _ => by rw [idle])
    (2*xs.length+1) (by omega)
  rw [full,empty,Bool.and_true] at ans
  rw [test,fold_ticks,List.length_range,List.length_map]
  exact ans

open HasseTreedepth Param

theorem test_cover (p : PosetCode) (t : ℕ) :
    test (List.range p.N) (coverRows p) t =
      accepts (List.finRange p.N) (Covers p.rel) t := by
  let i : Fin p.N ↪ ℕ := ⟨Fin.val,Fin.val_injective⟩
  have hi : (List.finRange p.N).map i = List.range p.N := by
    apply List.ext_getElem <;> simp [i]
  rw [← hi]
  apply test_eq i (List.finRange p.N) (by simp) (List.nodup_finRange _)
  intro x y
  change entry (coverRows p) x.val y.val ↔ _
  simp [entry_coverRows,coversB]

end HasseJump.Frontier.Transfer.Traversal.Probe
