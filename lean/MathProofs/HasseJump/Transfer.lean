import MathProofs.HasseJump.Indexed
import MathProofs.HasseJump.CertificateCost

/-! # Binary evaluation on a branching schedule -/
namespace HasseJump.Frontier.Transfer
open Binary HasseTreedepth Param Certificate
variable {α : Type} [Code α] {M : CostModel}

def liftRows (a b : List ℕ) (codes : List (List ℕ)) (t : Rows) : Rows :=
  t.flatMap fun e => codes.flatMap fun g =>
    let s := expand a b e.1 g
    if project b a s = e.1 then [(s,e.2)] else []

def transfer (b c : List ℕ) (codes : List (List ℕ)) (u : List State) (p t : Rows) :=
  let a := b.filter (· ∈ c)
  combine u p (liftRows a b codes (t.map fun e => (project c a e.1,e.2)))

theorem decode_transfer (b c : List ℕ) (p t : Rows) :
    decode (transfer b c (allCodes b.length) (allStates b.length) p t) =
      absorb b c (decode p) (decode t) := by
  simp only [transfer,absorb,decode_combine]
  simp [liftRows,decode,extendTable,restrictTable,List.map_flatMap,List.flatMap_map,
    Function.comp_def,apply_ite]

def table (w : ℕ × ℕ → Word) : Schedule ℕ → (ℕ → ℕ → Bool) → Rows
  | .tip b,E =>
    let u := allStates b.length
    ((b ×ˢ b).filter fun e => E e.1 e.2).foldr
      (fun e => introduce (w e) u (b.idxOf e.1) (b.idxOf e.2)) (start u)
  | .fork b l s t,E =>
    let u := allStates b.length
    let g := allCodes b.length
    let p := transfer b s.root g u (start u) (table w s (fun x y => E x y && Schedule.route l x y))
    transfer b t.root g u p (table w t (fun x y => E x y && !Schedule.route l x y))

theorem decode_table (w : ℕ × ℕ → Word) (s : Schedule ℕ) (E : ℕ → ℕ → Bool) :
    decode (table w s E) = s.eval (value ∘ w) E := by
  induction s generalizing E with
  | tip b =>
    simp only [table,Schedule.eval,Schedule.localTable]
    generalize List.filter _ _ = l
    induction l with
    | nil => exact decode_start _
    | cons e l ih => rw [List.foldr_cons,List.foldr_cons,decode_introduce,ih]; rfl
  | fork b l s t ih jh =>
    simp only [table,Schedule.eval,decode_transfer,decode_start,ih,jh]

def top (t : Rows) := best (t.map Prod.snd)

theorem value_top (t : Rows) : value (top t) = score (decode t) := by
  rw [top,value_best,score,decode,List.map_map,List.map_map]
  apply le_antisymm
  · apply maxList_le
    intro a h
    exact Finset.le_sup (f := id) (List.mem_toFinset.mpr h)
  · apply Finset.sup_le
    exact fun _ h => le_maxList_of_mem (List.mem_toFinset.mp h)

variable {A B : α → List ℕ} {S : α → State}

theorem pts_project (b : PTS M B) (a : PTS M A) (s : PTS M S) :
    PTS M fun i => project (B i) (A i) (S i) := by
  have g : PTS M fun q : α × ℕ => (S q.1).g.getD ((B q.1).idxOf q.2) 0 :=
    PTS.getD' (pts_up (pts_g s)) (pts_idx (pts_up b) PTS.snd) 0
  have cmp : PTS M fun q : (α × ℕ) × ℕ =>
      decide ((S q.1.1).g.getD ((B q.1.1).idxOf q.2) 0 ≤
        (S q.1.1).g.getD ((B q.1.1).idxOf q.1.2) 0) :=
    PTS.le' ((PTS.fst.fst'.pair PTS.snd).comp g) (pts_up g)
  exact pts_mk (PTS.map₂ a (PTS.length' (PTS.filter₂ (pts_up a) cmp)))
    (PTS.map₂ a (PTS.getD' (pts_up (pts_ib s)) (pts_idx (pts_up b) PTS.snd) false))
    (PTS.map₂ a (PTS.getD' (pts_up (pts_ob s)) (pts_idx (pts_up b) PTS.snd) false))


theorem pts_member {X : α → ℕ} (a : PTS M A) (x : PTS M X) :
    PTS M fun i => decide (X i ∈ A i) :=
  (pts_inList a x).of_eq fun _ => by simp

theorem pts_expand {G : α → List ℕ} (a : PTS M A) (b : PTS M B)
    (s : PTS M S) (g : PTS M G) : PTS M fun i => expand (A i) (B i) (S i) (G i) := by
  have bit {L : α → List Bool} (l : PTS M L) : PTS M fun i =>
      (B i).map fun x => if x ∈ A i then (L i).getD ((A i).idxOf x) false else false :=
    PTS.map₂ b (PTS.ite (pts_member (pts_up a) PTS.snd).1
      (PTS.getD' (pts_up l) (pts_idx (pts_up a) PTS.snd) false) (PTS.const false))
  exact pts_mk g (bit (pts_ib s)) (bit (pts_ob s))

theorem pts_lift {G : α → List (List ℕ)} {T : α → Rows}
    (a : PTS M A) (b : PTS M B) (g : PTS M G) (t : PTS M T) :
    PTS M fun i => liftRows (A i) (B i) (G i) (T i) := by
  have s : PTS M fun q : (α × (State × Word)) × List ℕ =>
      expand (A q.1.1) (B q.1.1) q.1.2.1 q.2 :=
    pts_expand (pts_up (pts_up a)) (pts_up (pts_up b)) PTS.fst.snd'.fst' PTS.snd
  have eq := pts_stateEq (pts_project (pts_up (pts_up b)) (pts_up (pts_up a)) s)
    PTS.fst.snd'.fst'
  have test : PTS M fun q : (α × (State × Word)) × List ℕ =>
      decide (project (B q.1.1) (A q.1.1) (expand (A q.1.1) (B q.1.1) q.1.2.1 q.2) =
        q.1.2.1) := eq.of_eq fun _ => Bool.eq_iff_iff.mpr (by simp [stateEq_iff])
  exact PTS.flatMap₂ t (PTS.flatMap₂ (pts_up g) (PTS.ite test.1
    (PTS.cons' (s.pair PTS.fst.snd'.snd') (PTS.const [])) (PTS.const [])))

theorem pts_transfer {C : α → List ℕ} {P T : α → Rows} {N : α → ℕ}
    (b : PTS M B) (c : PTS M C) (p : PTS M P) (t : PTS M T)
    (n : PTS M N) (h : ∀ i, Q (B i).length ≤ N i) :
    PTS M fun i => transfer (B i) (C i) (allCodes (B i).length)
      (allStates (B i).length) (P i) (T i) := by
  have l := PTS.length' b
  have st : PTS M fun i => (⟨((B i).length,N i),h i⟩ : StIn) :=
    (l.pair n).recode fun _ => rfl
  have v : PTS M fun i => (⟨(((B i).length+1,(B i).length),N i),
      (vecBound_le_Q _).1.trans (h i)⟩ : VecIn) :=
    (((l.add (PTS.const 1)).pair l).pair n).recode fun _ => rfl
  have codes : PTS M fun i => allCodes (B i).length :=
    PTS.filter₂ (v.comp pts_vecsP) (pts_selfCons (pts_up l) PTS.snd)
  have a : PTS M fun i => (B i).filter (· ∈ C i) :=
    PTS.filter₂ b (pts_member (pts_up c) PTS.snd)
  exact pts_combine (st.comp pts_statesP) p (pts_lift a b codes
    (PTS.map₂ t ((pts_project (pts_up c) (pts_up a) PTS.snd.fst').pair PTS.snd.snd')))

theorem pts_top {T : α → Rows} (t : PTS M T) : PTS M fun i => top (T i) :=
  (PTS.map₂ t PTS.snd.snd').comp pts_best

open Transport Refinement Finset

def output (P : PosetCode) (t : Rows) :=
  finish P (takeB (decisions P.N).length (top t))

theorem pts_output {P : α → PosetCode} {T : α → Rows} (p : PTS M P) (t : PTS M T) :
    PTS M fun i => output (P i) (T i) := by
  have n := p.comp pts_N
  have len : PTS M fun i => (decisions (P i).N).length :=
    (n.mul n).of_eq fun i => by
      change (List.range (P i).N ×ˢ List.range (P i).N).length = _
      simp [List.length_product]
  exact (p.pair (pts_takeB len (pts_top t))).comp pts_finish

def run (P : PosetCode) (k : ℕ) (r : Matrix) :=
  let g := coverRows P
  output P (table (weight (tagged P.N r)) (plan (List.range P.N) g k) (entry g))

theorem run_checked (p : Poset) (k : ℕ) (r : Matrix)
    (passed : accepts (List.finRange p.code.N) (Covers p.code.rel) k = true) :
    let P := p.code
    ∃ u ∈ exts P.rel univ, run P k r = u.map Fin.val ∧
      ∀ v ∈ exts P.rel univ, bumpWeight P.rel (scores P.N r) v ≤ bumpWeight P.rel (scores P.N r) u := by
  let P := p.code
  let i : Fin P.N ↪ ℕ := ⟨Fin.val,Fin.val_injective⟩
  let l := List.finRange P.N
  have hi : l.map i = List.range P.N := by apply List.ext_getElem <;> simp [l,i]
  have all : ∀ x, x ∈ l := by simp [l]
  have nd := List.nodup_finRange P.N
  have : IsStrictOrder _ P.rel := p.isPoset
  obtain ⟨_,best⟩ := terminalSchedule_checked l all nd P.rel passed
  obtain ⟨u,hu,eq,opt⟩ := best (refineWeights (scores P.N r) (Binary.pairs P.N))
  unfold run output
  apply finish_correct p r
  refine ⟨u,hu,?_,fun z hz => weight_priority _ _ _ _ ((opt z hz).trans_eq eq)⟩
  have len : (decisions P.N).length = (Binary.pairs P.N).length := by
    change (List.range P.N ×ˢ List.range P.N).length = (List.finRange P.N ×ˢ List.finRange P.N).length
    simp [List.length_product]
  rw [len]
  apply extract (scores P.N r)
  rw [value_top,decode_table,← hi,plan_eq i l all nd _ P.rel (entry_coverRows P)]
  rw [eval_map i _ _ (refineWeights (scores P.N r) (Binary.pairs P.N))
    (fun e => read_cell r e.1 e.2) _ _ (entry_coverRows P)]
  exact eq

theorem run_correct (p : Poset) (k : ℕ) (r : Matrix)
    (hw : TreewidthLE (Covers p.code.rel) k) :
    let P := p.code
    ∃ u ∈ exts P.rel univ, run P k r = u.map Fin.val ∧
      ∀ v ∈ exts P.rel univ, bumpWeight P.rel (scores P.N r) v ≤ bumpWeight P.rel (scores P.N r) u := by
  exact run_checked p k r
    (accepts_of_width (List.finRange p.code.N) _ (by simp) (List.nodup_finRange _) hw)

end HasseJump.Frontier.Transfer
