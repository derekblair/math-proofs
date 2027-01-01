import MathProofs.HasseJump.Residual

/-! # Reducing balanced splits to terminal cuts -/
namespace HasseJump.Frontier
open Finset Residual
variable {V : Type} [DecidableEq V] (xs : List V)
  (G : V → V → Prop) [DecidableRel G]

def links (D : Finset V) : Network (V × Bool) :=
  (((xs ×ˢ xs).filter fun e => decide (e.1 ∈ D ∧ e.2 ∈ D ∧
    (G e.1 e.2 ∨ G e.2 e.1))).map fun e => ((e.1,true),(e.2,false)))

def network (k : ℕ) (D : Finset V) :=
  (listing xs D).map (fun x => ((x,false),(x,true))) ++
    (List.replicate (k+1) (links xs G D)).flatten

def deleted (D : Finset V) (C : Finset (V × Bool)) :=
  D.filter fun x => (x,false) ∈ C ∧ (x,true) ∉ C

def kept (D : Finset V) (C : Finset (V × Bool)) :=
  D.filter fun x => (x,false) ∈ C ∧ (x,true) ∈ C

variable (tot : ∀ x, x ∈ xs) (nd : xs.Nodup)
include tot nd in
theorem capacity (k : ℕ) (D : Finset V) (C : Finset (V × Bool)) :
    cap (network xs G k D) C =
      (deleted D C).card + (k+1) * cap (links xs G D) C := by
  have rep (n : ℕ) : cap (List.replicate n (links xs G D)).flatten C =
      n * cap (links xs G D) C := by
    induction n with
    | zero => simp [cap]
    | succ n ih =>
      simp only [cap,List.replicate_succ,List.flatten_cons,List.filter_append,
        List.length_append,Nat.succ_mul] at *
      omega
  rw [network,cap,List.filter_append,List.length_append,← cap,← cap,rep]
  congr 1
  rw [cap,List.filter_map,List.length_map,← list_size xs tot nd]
  simp [listing,deleted,List.filter_filter,crosses,Function.comp_def,Bool.and_comm]

include tot in
theorem no_link (D : Finset V) (C : Finset (V × Bool)) :
    cap (links xs G D) C = 0 ↔
      ∀ x ∈ D, ∀ y ∈ D, G x y ∨ G y x → (x,true) ∈ C → (y,false) ∈ C := by
  simp [cap,List.filter_eq_nil_iff,links,crosses,List.mem_product,tot]
  grind

def terminals (P : Finset V) := (listing xs P).map fun x => (x,false)
def sinks (Q : Finset V) := Q.image fun x => (x,true)

include tot in
theorem separates_iff (P Q : Finset V) (C : Finset (V × Bool)) :
    Separates (terminals xs P) (sinks Q) C ↔
      (∀ x ∈ P, (x,false) ∈ C) ∧ ∀ x ∈ Q, (x,true) ∉ C := by
  simp [Separates,terminals,sinks,listed xs tot,disjoint_left]
  grind

def terminalTrial (k : ℕ) (D W : Finset V) (q : List V × List V) :=
  let C := cut (terminals xs (W \ q.2.toFinset)) (sinks (W \ q.1.toFinset))
    (k+1) (network xs G k D)
  (deleted D C,kept D C)

include tot nd in
theorem terminalTrial_good (k : ℕ) (D W Z A : Finset V) (wd : W ⊆ D)
    (sz : Z.card ≤ k) (_au : A ⊆ D \ Z) (cl : ClosedIn G (D \ Z) A)
    (sa : 4*(A ∩ W).card ≤ 3*W.card) (sb : 4*(((D \ Z) \ A) ∩ W).card ≤ 3*W.card) :
    good G k D W (terminalTrial xs G k D W
      (listing xs (A ∩ W), listing xs (((D \ Z) \ A) ∩ W))) = true := by
  let B := (D \ Z) \ A
  let P := W \ (B ∩ W)
  let Q := W \ (A ∩ W)
  let H := ((D \ B).image fun x => (x,false)) ∪ (A.image fun x => (x,true))
  have hin (x : V) : (x,false) ∈ H ↔ x ∈ D ∧ x ∉ B := by simp [H]
  have hout (x : V) : (x,true) ∈ H ↔ x ∈ A := by simp [H]
  have sep : Separates (terminals xs P) (sinks Q) H := by
    rw [separates_iff xs tot]
    simp only [hin,hout,P,Q,mem_sdiff,mem_inter]
    grind
  have zero : cap (links xs G D) H = 0 := by
    rw [no_link xs G tot]
    intro x _ y hy e hx
    rw [hin]
    exact ⟨hy,fun b => (mem_sdiff.mp b).2 (cl x ((hout x).mp hx) y (mem_sdiff.mp b).1 e)⟩
  have sub : deleted D H ⊆ Z := by
    simp only [deleted,subset_iff,mem_filter,hin,hout,B,mem_sdiff]
    grind
  have bound : cap (network xs G k D) H ≤ k := by
    rw [capacity xs G tot nd,zero,mul_zero,add_zero]
    exact (card_le_card sub).trans sz
  let C := cut (terminals xs P) (sinks Q) (k+1) (network xs G k D)
  obtain ⟨sc,le⟩ := cut_spec _ _ (k+1) _ _ sep (Nat.lt_succ_of_le bound)
  have cost : cap (network xs G k D) C ≤ k := le.trans bound
  rw [capacity xs G tot nd] at cost
  have z : cap (links xs G D) C = 0 := by
    by_contra! hn
    have := Nat.le_mul_of_pos_right (k+1) (Nat.pos_of_ne_zero hn)
    omega
  have edge := (no_link xs G tot D C).mp z
  have src := (separates_iff xs tot P Q C).mp sc
  have eq (U : Finset V) : (listing xs U).toFinset = U := by ext x; simp [listed xs tot]
  simp only [terminalTrial,eq,good,decide_eq_true_eq]
  change (deleted D C).card ≤ k ∧ kept D C ⊆ D \ deleted D C ∧
    ClosedIn G (D \ deleted D C) (kept D C) ∧
    4*(kept D C ∩ W).card ≤ _ ∧ 4*(((D \ deleted D C) \ kept D C) ∩ W).card ≤ _
  refine ⟨by omega,?_,?_,(Nat.mul_le_mul_left 4 (card_le_card ?_)).trans sa,
    (Nat.mul_le_mul_left 4 (card_le_card ?_)).trans sb⟩
  · simp only [kept,deleted,subset_iff,mem_filter,mem_sdiff]
    grind
  · intro x hx y hy e
    simp only [kept,deleted,mem_filter,mem_sdiff] at hx hy ⊢
    have := edge x hx.1 y hy.1 e hx.2.2
    grind
  · simp only [kept,subset_iff,mem_filter,mem_inter,Q,mem_sdiff] at src ⊢
    grind
  · simp only [kept,deleted,subset_iff,mem_filter,mem_inter,P,B,mem_sdiff] at src ⊢
    grind

/-- Assign each mark to the left, the right or the separator. -/
def assignments : List V → List (List V × List V)
  | [] => [([],[])]
  | x :: l =>
    let ps := assignments l
    ps.map (fun p => (x :: p.1,p.2)) ++ ps.map (fun p => (p.1,x :: p.2)) ++ ps

omit [DecidableEq V] in
theorem assignments_length (l : List V) : (assignments l).length = 3^l.length := by
  induction l with
  | nil => simp [assignments]
  | cons x l ih =>
    simp only [assignments,List.length_append,List.length_map,ih,List.length_cons,pow_succ]
    omega

theorem assignments_mem (l : List V) (A B : Finset V) (d : Disjoint A B) :
    (listing l A,listing l B) ∈ assignments l := by
  induction l with
  | nil => simp [assignments,listing]
  | cons x l ih =>
    rw [assignments]
    simp only [List.mem_append]
    by_cases a : x ∈ A
    · have b := disjoint_left.mp d a
      exact .inl (.inl (List.mem_map.mpr ⟨_,ih,by simp [listing,a,b]⟩))
    by_cases b : x ∈ B
    · exact .inl (.inr (List.mem_map.mpr ⟨_,ih,by simp [listing,a,b]⟩))
    exact .inr (by simpa [listing,a,b] using ih)

def patterns (W : Finset V) := assignments (listing xs W)

include tot nd in
theorem patterns_length (W : Finset V) :
    (patterns xs W).length = 3^W.card := by
  rw [patterns,assignments_length,list_size xs tot nd]

def tryPattern (k : ℕ) (D W : Finset V) (p : List V × List V) :=
  if 4*p.1.length ≤ 3*W.card ∧ 4*p.2.length ≤ 3*W.card then
    let q := terminalTrial xs G k D W p
    if good G k D W q then some q else none
  else none

def terminalCut (k : ℕ) (D W : Finset V) :=
  ((patterns xs W).findSome? (tryPattern xs G k D W)).getD (∅,∅)

include tot nd in
theorem terminalCut_good [Fintype V] {r : V → V → Bool} {t : ℕ}
    (h : Valid G r t) (D W : Finset V) (wd : W ⊆ D) :
    good G (t+1) D W (terminalCut xs G (t+1) D W) = true := by
  unfold terminalCut
  cases e : List.findSome? _ _ with
  | some q =>
    obtain ⟨p,_,hp⟩ := List.exists_of_findSome?_eq_some e
    simp only [tryPattern] at hp
    split at hp <;> try contradiction
    split at hp <;> try contradiction
    cases hp
    assumption
  | none =>
    obtain ⟨Z,sz,bal,_⟩ := balanced_bag G r h W
    obtain ⟨A,au,cl,sa,sb⟩ := group_components G W Z (D \ Z) bal sdiff_disjoint
    have eq (T : Finset V) : listing (listing xs W) T = listing xs (T ∩ W) := by
      simp [listing,List.filter_filter]
    have m := assignments_mem (listing xs W) A ((D \ Z) \ A) sdiff_disjoint.symm
    rw [eq,eq] at m
    have bad := List.findSome?_eq_none_iff.mp e _ m
    simp [tryPattern,list_size xs tot nd,sa,sb,
      terminalTrial_good xs G tot nd _ D W Z A wd sz au cl sa sb] at bad

theorem network_length (k : ℕ) (D : Finset V) :
    (network xs G k D).length ≤ xs.length + (k+1) * (xs.length * xs.length) := by
  have rep (n : ℕ) : (List.replicate n (links xs G D)).flatten.length =
      n * (links xs G D).length := by
    induction n with
    | zero => simp
    | succ n ih => simp [List.replicate_succ,ih,Nat.succ_mul,Nat.add_comm]
  rw [network,List.length_append,List.length_map,rep]
  refine Nat.add_le_add (List.length_filter_le _ _) ?_
  apply Nat.mul_le_mul_left
  rw [links,List.length_map,← List.length_product]
  exact List.length_filter_le _ _

open HasseTreedepth Schedule
variable [Fintype V] {t : ℕ}


/-- Only the width bound and listing are supplied alongside the graph. -/
def terminalSchedule (t : ℕ) := buildWith xs (terminalCut xs G) (t+1) xs.length xs.toFinset ∅

/-- Success certifies the actual recursive splits, even for an underestimate. -/
def accepts (t : ℕ) :=
  passes xs G (terminalCut xs G) (t+1) xs.length xs.toFinset ∅

include tot nd in
theorem accepts_of_width (hw : TreewidthLE G t) : accepts xs G t = true := by
  obtain ⟨D⟩ := hw
  obtain ⟨r,h⟩ := complete G t D
  exact passes_of_good xs tot G (terminalCut xs G) (t+1)
    (fun D W wd _ => terminalCut_good xs G tot nd h D W wd)
    xs.length xs.toFinset ∅ (empty_subset _)

include tot nd in
theorem terminalSchedule_checked (lt : V → V → Prop) [DecidableRel lt] [IsStrictOrder V lt]
    (passed : accepts xs (Covers lt) t = true) :
    let s := terminalSchedule xs (Covers lt) t
    (∃ n ≤ xs.length, s.Fits (5*(t+1)+1) n) ∧
    ∀ wt, ∃ u ∈ exts lt univ,
      score (s.eval wt (coversB lt)) = selectionWeight wt (selOf lt (posUnder u)) ∧
      ∀ v ∈ exts lt univ, selectionWeight wt (selOf lt (posUnder v)) ≤
        score (s.eval wt (coversB lt)) := by
  have eq : xs.toFinset = univ := by ext x; simp [tot]
  unfold terminalSchedule
  unfold accepts at passed
  rw [eq] at passed ⊢
  have size : (univ \ (∅ : Finset V)).card = xs.length := by
    rw [sdiff_empty,← eq,List.toFinset_card_of_nodup nd]
  obtain ⟨n,hn,fit,_,_,ok⟩ := buildWith_checked xs tot nd (Covers lt)
    (t := t) (terminalCut xs (Covers lt)) xs.length univ ∅
    (empty_subset _) (by simp) size.le passed
  exact ⟨⟨n,hn.trans size.le,fit⟩,optimal_of_correct ok⟩

include tot nd in
theorem terminalSchedule_optimal (lt : V → V → Prop) [DecidableRel lt] [IsStrictOrder V lt]
    (hw : TreewidthLE (Covers lt) t) :
    let s := terminalSchedule xs (Covers lt) t
    (∃ n ≤ xs.length, s.Fits (5*(t+1)+1) n) ∧
    ∀ wt, ∃ u ∈ exts lt univ,
      score (s.eval wt (coversB lt)) = selectionWeight wt (selOf lt (posUnder u)) ∧
      ∀ v ∈ exts lt univ, selectionWeight wt (selOf lt (posUnder v)) ≤
        score (s.eval wt (coversB lt)) := by
  exact terminalSchedule_checked xs tot nd lt (accepts_of_width xs (Covers lt) tot nd hw)

include tot nd in
theorem terminalSchedule_recovery (lt : V → V → Prop) [DecidableRel lt] [IsStrictOrder V lt]
    (hw : TreewidthLE (Covers lt) t) :
    let s := terminalSchedule xs (Covers lt) t
    (∃ n ≤ xs.length, s.Fits (5*(t+1)+1) n) ∧
    ∀ w, recover lt s xs w ∈ exts lt univ ∧
      ∀ v ∈ exts lt univ, bumpWeight lt w v ≤ bumpWeight lt w (recover lt s xs w) := by
  obtain ⟨fit,opt⟩ := terminalSchedule_optimal xs tot nd lt hw
  exact ⟨fit,recover_of_optimal lt opt xs nd tot⟩

end HasseJump.Frontier
