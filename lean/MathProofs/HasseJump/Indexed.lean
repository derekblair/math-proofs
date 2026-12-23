import MathProofs.HasseJump.Transport
import MathProofs.HasseJump.VertexOrder

/-! # Recursive schedules on numerical names and their weighted tables -/
namespace HasseJump.Frontier.Transport
open Finset Schedule
variable {V : Type} [DecidableEq V] (f : V ↪ ℕ)

def indexed (xs : List ℕ) (g : List (List Bool)) (k : ℕ) :
    ℕ → Finset ℕ → Finset ℕ → Schedule ℕ
  | 0,D,_ => tip (listing xs D)
  | n+1,D,B =>
    if D.card ≤ 5*k+1 then tip (listing xs D) else
    let q := decodePair (forkSplit xs g k (listing xs D) (listing xs B))
    let T := D ∩ q.1
    let X := marks xs k D B ∪ T
    let L := q.2 ∪ T
    let R := ((D \ q.1) \ q.2) ∪ T
    fork (listing xs X) (listing xs L)
      (indexed xs g k n L (L ∩ X)) (indexed xs g k n R (R ∩ X))

def rename : Schedule V → Schedule ℕ
  | tip b => tip (b.map f)
  | fork b l s t => fork (b.map f) (l.map f) (rename s) (rename t)

variable (xs : List V) (tot : ∀ x, x ∈ xs) (nd : xs.Nodup)
  (G : V → V → Prop) [DecidableRel G] (g : List (List Bool))
  (rel : ∀ x y, entry g (f x) (f y) ↔ G x y)

include tot nd rel in
theorem split_eq (k : ℕ) (D B : Finset V) :
    decodePair (forkSplit (xs.map f) g k (listing (xs.map f) (D.map f))
      (listing (xs.map f) (B.map f))) =
      sets f (terminalCut xs G k D (marks xs k D B)) := by
  have nd' := nd.map f.injective
  have eq (A : Finset V) : (listing (xs.map f) (A.map f)).toFinset = A.map f := by
    rw [listed_map,toSet,show (listing xs A).toFinset = A by ext; simp [listed xs tot]]
  rw [forkSplit_eq (xs.map f) g k (listing (xs.map f) (D.map f)) (listing (xs.map f) (B.map f)) nd' (nd'.filter _) (nd'.filter _) (fun _ h => (List.mem_filter.mp h).1),
    eq,eq,marks_map]
  exact terminal f xs G (fun x y => entry g x y) rel k D _

include tot nd rel in
theorem indexed_eq (k n : ℕ) (D B : Finset V) :
    indexed (xs.map f) g k n (D.map f) (B.map f) =
      rename f (buildWith xs (terminalCut xs G) k n D B) := by
  induction n generalizing D B with
  | zero => simp [indexed,buildWith,rename,listed_map]
  | succ n ih =>
    rw [indexed,buildWith,card_map]
    split
    · simp [rename,listed_map]
    simp only [split_eq f xs tot nd G g rel]
    simp only [sets,marks_map,← map_inter,← map_union,
      ← map_sdiff,listed_map,ih,rename]

theorem idx (b : List V) (x : V) : (b.map f).idxOf (f x) = b.idxOf x := by
  induction b with
  | nil => rfl
  | cons a b ih => by_cases h : a = x <;> simp [h,ih]

theorem project_map (b a : List V) (s : State) :
    project (b.map f) (a.map f) s = project b a s := by
  simp [project,codeL,List.map_map,Function.comp_def,List.filter_map,idx]

theorem expand_map (a b : List V) (s : State) (c : List ℕ) :
    expand (a.map f) (b.map f) s c = expand a b s c := by
  simp [expand,List.map_map,Function.comp_def,idx]

theorem absorb_map (b c : List V) (p t : Table) :
    absorb (b.map f) (c.map f) p t = absorb b c p t := by
  simp [absorb,List.filter_map,Function.comp_def,extendTable,restrictTable,project_map,expand_map]


omit [DecidableEq V] in
theorem pairs (b : List V) :
    b.map f ×ˢ b.map f = (b ×ˢ b).map (edge f) := by
  generalize b = a at *
  suffices ∀ l : List V, l.map f ×ˢ a.map f = (l ×ˢ a).map (edge f) from this a
  intro l
  induction l with
  | nil => rfl
  | cons x l ih => simp [List.product_cons,ih,List.map_map,Function.comp_def,edge]

omit [DecidableEq V] in
theorem root_map (s : Schedule V) : (rename f s).root = s.root.map f := by
  cases s <;> rfl

theorem eval_map (s : Schedule V) (w : ℕ × ℕ → ℕ) (v : V × V → ℕ)
    (hw : ∀ e, w (edge f e) = v e) (E : ℕ → ℕ → Bool) (F : V → V → Bool)
    (he : ∀ x y, E (f x) (f y) = F x y) :
    (rename f s).eval w E = s.eval v F := by
  induction s generalizing E F with
  | tip b =>
    have test : (fun e : ℕ × ℕ => E e.1 e.2) ∘ edge f = fun e => F e.1 e.2 := by
      funext e; exact he _ _
    simp only [rename,eval,pairs,List.filter_map,test,localTable,List.length_map,List.foldr_map]
    simp only [hw]
    simp [edge,idx]
  | fork b l s t ih jh =>
    simp only [rename,eval,root_map,List.length_map,absorb_map]
    rw [ih _ (fun x y => F x y && route l x y) (by simp [route,he]),
      jh _ (fun x y => F x y && !route l x y) (by simp [route,he])]


open Refinement HasseTreedepth
theorem refine_map (w : ℕ × ℕ → ℕ) (l : List (V × V)) (e : V × V) :
    refineWeights w (l.map (edge f)) (edge f e) =
      refineWeights (w ∘ edge f) l e := by
  have inj : Function.Injective (edge f) := Function.Injective.prodMap f.injective f.injective
  induction l with
  | nil => rfl
  | cons a l ih => simp [refineWeights,inj.eq_iff,ih]

theorem read_map (l : List (V × V)) (n : ℕ) (e : V × V) :
    readDecision (l.map (edge f)) n (edge f e) = readDecision l n e := by
  have inj : Function.Injective (edge f) := Function.Injective.prodMap f.injective f.injective
  induction l generalizing n with
  | nil => rfl
  | cons a l ih => simp [readDecision,inj.eq_iff,ih]


def plan (l : List ℕ) (c : List (List Bool)) (t : ℕ) :=
  indexed l c (t+1) l.length l.toFinset ∅

def solve (l : List ℕ) (o c : List (List Bool)) (t : ℕ) (w : ℕ × ℕ → ℕ) :=
  let es := l ×ˢ l
  let n := score ((plan l c t).eval (refineWeights w es) (entry c))
  realize l (entry o) (entry c) (fun x y => readDecision es n (x,y))

variable [Fintype V] (lt : V → V → Prop) [DecidableRel lt]

include tot nd in
theorem plan_eq (hc : ∀ x y, entry g (f x) (f y) = coversB lt x y) (t : ℕ) :
    plan (xs.map f) g t = rename f (terminalSchedule xs (Covers lt) t) := by
  have h (x y) : entry g (f x) (f y) ↔ Covers lt x y := by simp [hc,coversB]
  unfold plan terminalSchedule
  rw [List.length_map,toSet]
  simpa only [map_empty] using indexed_eq f xs tot nd (Covers lt) g h (t+1) xs.length xs.toFinset ∅

include tot nd in
theorem solve_eq (o : List (List Bool))
    (ho : ∀ x y, entry o (f x) (f y) = decide (lt x y))
    (hc : ∀ x y, entry g (f x) (f y) = coversB lt x y) (t : ℕ) (w : ℕ × ℕ → ℕ) :
    solve (xs.map f) o g t w =
      (recover lt (terminalSchedule xs (Covers lt) t) xs (w ∘ edge f)).map f := by
  simp only [solve,recover,plan_eq f xs tot nd g lt hc,pairs]
  rw [eval_map f _ _ _ (refine_map f w _) _ _ hc]
  rw [Binary.map_realize f f.injective]
  simp only [ho,hc]
  have read (n : ℕ) (x y : V) := read_map f (xs ×ˢ xs) n (x,y)
  simp only [show ∀ n x y, readDecision ((xs ×ˢ xs).map (edge f)) n (f x,f y) =
    readDecision (xs ×ˢ xs) n (x,y) from read]
  rfl


open Param

def optimize (P : PosetCode) (t : ℕ) (r : Binary.Matrix) :=
  solve (List.range P.N) (rowsOf P.lt) (coverRows P) t
    (fun e => Binary.value (Binary.weight r e))

omit [Fintype V] [DecidableEq V] in
theorem fits_map (s : Schedule V) (b n : ℕ) :
    (rename f s).Fits b n ↔ s.Fits b n := by
  induction s generalizing n with
  | tip => simp [rename,Fits]
  | fork _ _ _ _ ih jh => simp [rename,Fits,ih,jh]

theorem optimize_correct (p : Poset) (t : ℕ) (r : Binary.Matrix)
    (hw : TreewidthLE (Covers p.code.rel) t) :
    let P := p.code
    (∃ n ≤ P.N, (plan (List.range P.N) (coverRows P) t).Fits (5*(t+1)+1) n) ∧
    ∃ u ∈ exts P.rel univ, optimize P t r = u.map Fin.val ∧
      ∀ v ∈ exts P.rel univ,
        bumpWeight P.rel (Binary.scores P.N r) v ≤ bumpWeight P.rel (Binary.scores P.N r) u := by
  let P := p.code
  let i : Fin P.N ↪ ℕ := ⟨Fin.val,Fin.val_injective⟩
  let l := List.finRange P.N
  have hi : l.map i = List.range P.N := by
    apply List.ext_getElem <;> simp [l,i]
  have all : ∀ x, x ∈ l := by simp [l]
  have ndl := List.nodup_finRange P.N
  have ord (x y : Fin P.N) : entry (rowsOf P.lt) (i x) (i y) = decide (P.rel x y) := by
    change entry (rowsOf P.lt) x.val y.val = _
    rw [entry_rowsOf P x.isLt y.isLt]
    exact Bool.eq_iff_iff.mpr decide_eq_true_iff.symm
  have : IsStrictOrder _ P.rel := p.isPoset
  obtain ⟨⟨n,hn,fit⟩,best⟩ := terminalSchedule_recovery l all ndl P.rel hw
  obtain ⟨mem,le⟩ := best (Binary.scores P.N r)
  refine ⟨⟨n,by simpa [l] using hn,?_⟩,_,mem,?_,le⟩
  · rw [← hi,plan_eq i l all ndl _ P.rel (entry_coverRows P),fits_map]
    exact fit
  · unfold optimize
    rw [← hi,solve_eq i l all ndl _ P.rel _ ord (entry_coverRows P)]
    rfl

end HasseJump.Frontier.Transport

