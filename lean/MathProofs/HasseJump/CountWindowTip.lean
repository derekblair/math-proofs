import MathProofs.HasseJump.CountWindowCatalog
import MathProofs.HasseJump.CountTip

/-! # Tip instructions for every state and signed score

A full sheet contains rows with no witness. Read the candidate order
from the code, test every routed inequality and reject collisions among
the ties. The same list of ties supplies the two degree vectors, the
sign exponent and both binary totals.
-/

namespace HasseJump.CountProgram.Window.Catalog
open Sheets Builder Guarded SignedBags
open Binary (Edge Word pairs indices)
open Targets (Weights number signed probes classCount productTerm)
open Scores (Pair)

namespace Tip

abbrev Probe := Edge × Bool

def levelAt (b g : List ℕ) (i : ℕ) := g.getD (b.idxOf i) 0

def forward (b g : List ℕ) (u : Probe) :=
  !u.2 || decide (levelAt b g u.1.1 ≤ levelAt b g u.1.2)

def chosen (b g : List ℕ) (u : Probe) :=
  u.2 && decide (levelAt b g u.1.1 = levelAt b g u.1.2)

def permissions (b g : List ℕ) (u : Probe) :=
  let t := chosen b g u
  (!t,!u.2 || t)

def hits (b g : List ℕ) (us : List Probe) := (us.filter (chosen b g)).map Prod.fst

def consistent (x y : Edge) :=
  bif decide (x.1 = y.1) then decide (x.2 = y.2) else !decide (x.2 = y.2)

def matching (xs : List Edge) := xs.all fun x => xs.all (consistent x)

def bits (b g : List ℕ) (xs : List Edge) : State :=
  ⟨g,b.map fun i => xs.any fun e => decide (e.2 = i),
    b.map fun i => xs.any fun e => decide (e.1 = i)⟩

def combine (ys : List Pair) : Pair :=
  ((ys.map Prod.fst).foldl Binary.add [],(ys.map Prod.snd).foldl Binary.add [])

def totalWeight (w : Weights) (xs : List Edge) :=
  combine (xs.map fun e => Scores.readWeight w e.1 e.2)

def line (w : Weights) (b g : List ℕ) (us : List Probe) (x : Key) : RowLine :=
  let xs := hits b g us
  bif us.all (forward b g) && matching xs then
    Guarded.mark (us.map (permissions b g))
      (bif same (bits b g xs,totalWeight w xs) x then
        productTerm (1,0) (1,0) (classCount g + xs.length) else [])
  else []

private theorem combine_eq (ys : List Pair) :
    Scores.decode (combine ys) = (ys.map Scores.decode).sum := by
  unfold combine
  change (Binary.value ((ys.map Prod.fst).foldl Binary.add []) : ℤ) -
    Binary.value ((ys.map Prod.snd).foldl Binary.add []) = _
  simp only [Binary.sum_words,Binary.value,zero_add]
  induction ys with
  | nil => simp
  | cons y ys ih =>
    simp only [List.map_cons,List.sum_cons,Nat.cast_add]
    rw [← ih,Scores.decode]
    ring

variable {n : ℕ}

def edges (S : Arcs (Fin n)) := (pairs n).filter fun e => S e.1 e.2

private theorem mem_edges (S : Arcs (Fin n)) (e : Fin n × Fin n) :
    e ∈ edges S ↔ S e.1 e.2 = true := by
  rcases e with ⟨i,j⟩
  have h : (i,j) ∈ pairs n := List.mem_product.mpr ⟨by simp,by simp⟩
  rw [edges,List.mem_filter,and_iff_right h]

private theorem edges_set (S : Arcs (Fin n)) : (edges S).toFinset = arcsOf S := by
  ext ⟨i,j⟩
  rw [List.mem_toFinset,mem_edges,mem_arcsOf]

private theorem edges_nodup (S : Arcs (Fin n)) : (edges S).Nodup :=
  ((List.nodup_finRange n).product (List.nodup_finRange n)).filter _

private theorem edges_length (S : Arcs (Fin n)) :
    ((edges S).map indices).length = cardRel S := by
  rw [List.length_map,← List.toFinset_card_of_nodup (edges_nodup S),edges_set,cardRel]

theorem totalWeight_eq (w : Weights) (S : Arcs (Fin n)) :
    Scores.decode (totalWeight w ((edges S).map indices)) =
      SignedDecisions.score (signed n w) S := by
  have read : (fun e : Fin n × Fin n =>
      Scores.decode (Scores.readWeight w (indices e).1 (indices e).2)) = signed n w :=
    funext fun e => Scores.decode_read w e.1 e.2
  rw [totalWeight,combine_eq,List.map_map,List.map_map]
  change ((edges S).map (fun e =>
    Scores.decode (Scores.readWeight w (indices e).1 (indices e).2))).sum = _
  rw [read,← List.sum_toFinset _ (edges_nodup S),edges_set,SignedDecisions.score]

private theorem consistent_iff (x y : Edge) :
    consistent x y = true ↔ (x.1 = y.1 ↔ x.2 = y.2) := by
  by_cases a : x.1 = y.1 <;> by_cases b : x.2 = y.2 <;> simp [consistent,a,b]

theorem matching_iff (S : Arcs (Fin n)) :
    matching ((edges S).map indices) = true ↔ OutOk S ∧ InOk S := by
  simp only [matching,List.all_eq_true,List.forall_mem_map,consistent_iff,
    mem_edges,Binary.indices,Fin.val_inj]
  constructor
  · intro h
    exact ⟨fun x y z p q => (h (x,y) p (x,z) q).mp rfl,
      fun x y z p q => (h (y,x) p (z,x) q).mpr rfl⟩
  · rintro ⟨ho,hi⟩ ⟨x,y⟩ p ⟨z,t⟩ q
    change x = z ↔ y = t
    constructor
    · intro h
      subst z
      exact ho x y t p q
    · intro h
      subst t
      exact hi y x z p q

private theorem bits_eq (S : Arcs (Fin n)) (b : List (Fin n)) (f : Fin n → ℕ) :
    bits (b.map (number n)) (codeL b f) ((edges S).map indices) = stateOf S b f := by
  have head (x : Fin n) :
      (((edges S).map indices).any fun e => decide (e.2 = number n x)) = true ↔
        ∃ y, S y x = true := by
    simp only [List.any_eq_true,decide_eq_true_eq]
    constructor
    · rintro ⟨u,m,h⟩
      obtain ⟨⟨i,j⟩,a,rfl⟩ := List.mem_map.mp m
      have eq : j = x := Fin.ext h
      subst j
      exact ⟨i,(mem_edges S _).mp a⟩
    · rintro ⟨i,h⟩
      exact ⟨indices (i,x),List.mem_map_of_mem ((mem_edges S (i,x)).mpr h),rfl⟩
  have tail (x : Fin n) :
      (((edges S).map indices).any fun e => decide (e.1 = number n x)) = true ↔
        ∃ y, S x y = true := by
    simp only [List.any_eq_true,decide_eq_true_eq]
    constructor
    · rintro ⟨u,m,h⟩
      obtain ⟨⟨i,j⟩,a,rfl⟩ := List.mem_map.mp m
      have eq : i = x := Fin.ext h
      subst i
      exact ⟨j,(mem_edges S _).mp a⟩
    · rintro ⟨j,h⟩
      exact ⟨indices (x,j),List.mem_map_of_mem ((mem_edges S (x,j)).mpr h),rfl⟩
  rw [bits,stateOf,State.mk.injEq]
  refine ⟨rfl,?_,?_⟩
  · rw [inBits,List.map_map]
    apply List.map_congr_left
    intro x _
    apply Bool.eq_iff_iff.mpr
    simpa only [Function.comp_apply,decide_eq_true_eq] using head x
  · rw [outBits,List.map_map]
    apply List.map_congr_left
    intro x _
    apply Bool.eq_iff_iff.mpr
    simpa only [Function.comp_apply,decide_eq_true_eq] using tail x

variable (E : Arcs (Fin n)) (b : List (Fin n)) (nd : b.Nodup)
  (sub : endsOf E ⊆ b.toFinset) (f : Fin n → ℕ)

private def routed (E : Arcs (Fin n)) :=
  (pairs n).map fun e => (indices e,E e.1 e.2)

include nd sub in
private theorem chosen_eq (e : Fin n × Fin n) :
    chosen (b.map (number n)) (codeL b f) (indices e,E e.1 e.2) = tied E f e.1 e.2 := by
  change (E e.1 e.2 && decide
    ((codeL b f).getD ((b.map (number n)).idxOf (number n e.1)) 0 =
     (codeL b f).getD ((b.map (number n)).idxOf (number n e.2)) 0)) = _
  rw [Frontier.Transport.idx,Frontier.Transport.idx,tied]
  cases h : E e.1 e.2 with
  | false => rfl
  | true =>
    obtain ⟨l,r⟩ := arcsOf_true h
    rw [Bool.true_and,Bool.true_and,decide_eq_decide]
    exact (codeL_mono b f nd (List.mem_toFinset.mp (sub l)) (List.mem_toFinset.mp (sub r))).2

include nd sub in
private theorem hits_eq :
    hits (b.map (number n)) (codeL b f) (routed E) = (edges (tied E f)).map indices := by
  simp only [hits,routed,List.filter_map,List.map_map,Function.comp_def,
    chosen_eq E b nd sub f,edges]

include nd sub in
private theorem forward_iff :
    (routed E).all (forward (b.map (number n)) (codeL b f)) = true ↔
      Checks (fun _ _ => True) E f := by
  have ok (e : Fin n × Fin n) :
      forward (b.map (number n)) (codeL b f) (indices e,E e.1 e.2) = true ↔
        (E e.1 e.2 = true → f e.1 ≤ f e.2) := by
    change (!E e.1 e.2 || decide
      ((codeL b f).getD ((b.map (number n)).idxOf (number n e.1)) 0 ≤
       (codeL b f).getD ((b.map (number n)).idxOf (number n e.2)) 0)) = true ↔ _
    rw [Frontier.Transport.idx,Frontier.Transport.idx]
    cases h : E e.1 e.2 with
    | false => simp
    | true =>
      obtain ⟨l,r⟩ := arcsOf_true h
      simpa using
        (codeL_mono b f nd (List.mem_toFinset.mp (sub l)) (List.mem_toFinset.mp (sub r))).1
  simp only [routed,List.all_eq_true,List.forall_mem_map,ok,Checks,and_true]
  exact ⟨fun h x y => h (x,y) (List.mem_product.mpr ⟨by simp,by simp⟩),
    fun h e _ => h e.1 e.2⟩

include nd sub in
private theorem permissions_eq :
    (routed E).map (permissions (b.map (number n)) (codeL b f)) = localMask (pairs n) E f := by
  have ok (p t : Bool) :
      (!(p && t),!p || (p && t)) =
        (decide (p = true → (p && t) = false),decide (p = true → (p && t) = true)) := by
    cases p <;> cases t <;> decide
  simp only [routed,List.map_map,Function.comp_def,permissions,chosen_eq E b nd sub f,
    localMask,mask,tied,ok]
  rfl

open scoped Classical in
include nd sub in
private theorem line_eq (w : Weights) (x : Key) :
    line w (b.map (number n)) (codeL b f) (routed E) x =
      if Legal (fun _ _ => True) E f then
        Guarded.mark (localMask (pairs n) E f)
          (selectTerm (1,0) (1,0) (decode x)
            (stateOf (tied E f) b f,SignedDecisions.score (signed n w) (tied E f))
            (polarity (classCount (codeL b f)) * polarity (cardRel (tied E f))))
      else [] := by
  simp only [line,hits_eq E b nd sub f,Bool.cond_eq_ite,selectTerm]
  refine if_congr ?_ ?_ rfl
  · rw [Bool.and_eq_true,forward_iff E b nd sub f,matching_iff,Legal]
  · rw [permissions_eq E b nd sub f]
    apply congrArg (Guarded.mark _)
    refine if_congr ?_ ?_ rfl
    · rw [same_iff]
      simp only [decode,bits_eq,totalWeight_eq]
    · rw [Targets.productTerm_eq,edges_length,polarity_add]

end Tip

def leafLine (n : ℕ) (w : Weights) (us : Word) (b : List ℕ) (x : Key) : RowLine :=
  Tip.line w b x.1.g (probes n us) x

theorem leafLine_eq {n : ℕ} (w : Weights) (E : Arcs (Fin n)) (b : List (Fin n))
    (nd : b.Nodup) (sub : endsOf E ⊆ b.toFinset) (x : Key) {g : Fin n → ℕ}
    (code : x.1.g = codeL b g) :
    leafLine n w ((pairs n).map fun e => E e.1 e.2) (b.map (number n)) x =
      tip (pairs n) (signed n w) b E (decode x) := by
  have h : (decode x).1.g = codeL b g := code
  obtain ⟨c,sg⟩ := Targets.seed_code nd h
  change codeL b (rank (readOrder b (decode x))) = x.1.g at c
  change charge (readOrder b (decode x)) = polarity (classCount x.1.g) at sg
  rw [leafLine,Targets.probes_eq,← c,tip_single b (decode x) (signed n w) nd,tipAt,sg]
  rw [← c]
  exact Tip.line_eq E b nd sub (rank (readOrder b (decode x))) w x

end HasseJump.CountProgram.Window.Catalog
