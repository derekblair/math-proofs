import TraceActualPositions
import PumpedWindowPositions
import SelectedWindowNotAll

namespace BufferedTraceIntegration
open WeightedBlockWords PumpedWindowPositions ObservedSeamPositions
open TraceActualPositions PositiveTraceRun ExtractedWindowPieces
open LiteralWordRuns LiteralRunCrossings LiteralPathTransport GlobalGapWords WeightedBlockPathTransport
open scoped BigOperators
variable {A Q : Type*}

def blocks (b : List A) (xs : List ℕ) (i : Fin xs.length) := block b (xs.get i)

def gaps (v r : List A) (n : ℕ) (i : Fin n) :=
  if i.val+1=n then r else v

def canonical (l b v r : List A) (xs : List ℕ) :=
  pieces xs.length l (blocks b xs) (gaps v r xs.length)

theorem canonical_nil (l b v r : List A) : canonical l b v r [] = [l] := rfl

theorem canonical_single (l b v r : List A) (x : ℕ) :
    canonical l b v r [x] = [l,block b x,r] := rfl

theorem canonical_cons_cons (l b v r : List A) (x y : ℕ) (ys : List ℕ) :
    canonical l b v r (x::y::ys) = l :: block b x :: canonical v b v r (y::ys) := by
  unfold canonical
  have h0 : gaps v r ((y::ys).length+1) 0=v := by
    simp [gaps]
  have hG : (fun i : Fin (y::ys).length => gaps v r ((y::ys).length+1) i.succ)
      = gaps v r (y::ys).length := by
    funext i
    simp [gaps]
  change l :: block b x :: PositiveTraceRun.pieces (y::ys).length (gaps v r ((y::ys).length+1) 0)
    (blocks b (y::ys)) (fun i => gaps v r ((y::ys).length+1) i.succ) = _
  rw [h0,hG]

private theorem back_nonempty (b v : List A) (x : ℕ) (xs : List ℕ) :
    back b v (x::xs)=v++chain b v (x::xs) := by
  simp [back,chain,List.append_assoc]

theorem canonical_flatten (l b v r : List A) (x : ℕ) (xs : List ℕ) :
    (canonical l b v r (x::xs)).flatten=buffered l b v r (x::xs) := by
  induction xs generalizing l x with
  | nil => simp [canonical_single,buffered,chain,back]
  | cons y ys ih =>
    simp only [canonical_cons_cons,List.flatten_cons,ih,buffered,chain,back_nonempty,List.append_assoc]

/-- Physical entrance/exit positions of every matrix block agree with the
profile-index intervals used for arbitrary marked pumping choices. -/
theorem physical_cuts (l b v r : List A) (xs : List ℕ) (i : Fin xs.length) :
    ((seamPos (canonical l b v r xs) (2*i.val)).val,
      (seamPos (canonical l b v r xs) (2*i.val+1)).val) = blockCut b v l.length xs i := by
  induction xs generalizing l with
  | nil => exact Fin.elim0 i
  | cons x xs ih =>
    cases xs with
    | nil =>
      have hi : i=0 := by apply Fin.ext; change i.val=0; have h : i.val<1 := i.isLt; omega
      subst i
      simp [canonical_single,seamPos,blockCut,front]
    | cons y ys =>
      cases i using Fin.cases with
      | zero =>
        simp [canonical_cons_cons,seamPos,blockCut,front]
      | succ i =>
        have hN : 2*(i.val+1)=(2*i.val+1)+1 := by omega
        have hi := ih v i
        have hget : (x::y::ys).get i.succ=(y::ys).get i := rfl
        simp only [canonical_cons_cons,seamPos,List.take_succ_cons,List.flatten_cons,
          List.length_append,blockCut,Fin.val_succ] at ⊢
        rw [hget,hN]
        simp only [List.take_succ_cons,List.flatten_cons,List.length_append]
        have hf : (front b v (x::((y::ys).take i.val))).length =
            (block b x).length+v.length+(front b v ((y::ys).take i.val)).length := by
          simp [front,Nat.add_assoc]
        rw [hf]
        simp only [seamPos,blockCut,Prod.mk.injEq] at hi
        exact Prod.ext (by omega) (by omega)

theorem stateNat_rewrite {w v : List A} (δ : A → Matrix Q Q ℕ) (s t : Q)
    (e : w=v) (p : ValidStates δ w s t) (i : Fin (w.length+1)) :
    stateNat δ s t (rewriteRun δ s t e p) i.val = p.val i := by
  subst v
  have h : i.val ≤ w.length := by omega
  simp only [stateNat,rewriteRun,Nat.min_eq_left h]

variable [Fintype Q] [DecidableEq Q]

abbrev backward (δ : A → Matrix Q Q ℕ) (p q : Q) : Prop :=
  Relation.ReflTransGen (anyLabel δ) q p

noncomputable instance backwardDecidable (δ : A → Matrix Q Q ℕ) : DecidableRel (backward δ) :=
  Classical.decRel _

open SelectedWindowNotAll AcceptingCrossingCharge in
/-- The concrete no-cross selection forces every trace with too many actual
backward-unreachable block pairs to have weight zero. The exponents are
stored as x+1, and vectors and matrices are formed from the actual words. -/
theorem buffered_crossing_zero (δ : A → Matrix Q Q ℕ) (hBool : ∀ a s t, δ a s t ≤ 1)
    (I F : Finset Q) (w : List A) {k h d : ℕ} (hd : d+1 ≤ h)
    (marks : Fin k → BufferedWindows.Mark (supportTag δ) w)
    (selected : Fin h ↪o Fin k) (pool : Finset (Fin k))
    (hpool : ∀ i, selected i ∈ pool)
    (hgood : ∀ p : Accepted δ I F w, ((Finset.univ.map selected.toEmbedding) ∩
      crossed pool (cutLeft δ ∘ marks) (cutRight δ ∘ marks) p).card < d+1)
    (b v r : List A)
    (hpair : ∀ i j, i<j → HGap (supportTag δ v)
      (firstD δ hd marks selected i) (firstD δ hd marks selected j))
    (hlocal : ∀ i, (firstD δ hd marks selected i).color=supportTag δ b ∧
      supportTag δ (w.drop (firstD δ hd marks selected i).stop)=supportTag δ r)
    (hee : supportTag δ b*supportTag δ b=supportTag δ b)
    (hvv : supportTag δ v*supportTag δ v=supportTag δ v)
    (hev : supportTag δ b*supportTag δ v=supportTag δ v)
    (hve : supportTag δ v*supportTag δ b=supportTag δ v)
    (hlv : supportTag δ (w.take (firstD δ hd marks selected 0).start)*supportTag δ v=
       supportTag δ (w.take (firstD δ hd marks selected 0).start))
    (hvr : supportTag δ v*supportTag δ r=supportTag δ r)
    (x : ℕ) (xs : List ℕ) (tr : TraceMatrix.Trace Q (x::xs).length)
    (htr : d+1 ≤ (TraceMatrix.crossingSet (backward δ) tr).card) :
    let l := w.take (firstD δ hd marks selected 0).start
    TraceMatrix.fixedWeight (x::xs).length (initialVec δ I l)
      (fun i => word δ (gaps v r (x::xs).length i)) (finalVec F) tr *
      ∏ i, word δ (blocks b (x::xs) i) (tr i).1 (tr i).2 = 0 := by
  classical
  let l := w.take (firstD δ hd marks selected 0).start
  change TraceMatrix.fixedWeight (x::xs).length (initialVec δ I l)
    (fun i => word δ (gaps v r (x::xs).length i)) (finalVec F) tr *
    ∏ i, word δ (blocks b (x::xs) i) (tr i).1 (tr i).2 = 0
  by_contra hn
  obtain ⟨S,hS,hCard⟩ := Finset.exists_subset_card_eq htr
  let flag : Fin (x::xs).length → Bool := fun i => decide (i∈S)
  have ex : ∃ i, flag i=true := by
    obtain ⟨i,hi⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    exact ⟨i,by simp [flag,hi]⟩
  obtain ⟨m,hprof,hnum,hmem⟩ := marking_for_indices b v l.length (x::xs) flag ex
  have hfiltered : (Finset.univ.filter fun i => flag i=true) = S := by ext i; simp [flag]
  have hm : m.rest.length=d := by rw [hfiltered,hCard] at hnum; omega
  obtain ⟨s,hs,t,ht,p,hp⟩ := positive_summand_positions δ hBool I F xs.length l
    (blocks b (x::xs)) (gaps v r (x::xs).length) tr (Nat.pos_of_ne_zero hn)
  have he : (canonical l b v r (x::xs)).flatten=(m.pieces l b v r).flatten := by
    rw [canonical_flatten,Marking.flatten_pieces,hprof]
  let p' := rewriteRun δ s t he p
  have hAll : allCross (Relation.ReflTransGen (anyLabel δ))
      (observedSeams (m.pieces l b v r) p'.val) := by
    apply (pumped_cross_run _ δ l b v r m s t p').mpr
    intro z hz
    obtain ⟨i,hi,rfl⟩ := (hmem z).mp hz
    have hi' : i∈S := by simpa [flag] using hi
    have hcross : ¬backward δ (tr i).1 (tr i).2 :=
      (TraceMatrix.mem_crossingSet (backward δ) tr i).mp (hS hi')
    let j := seamPos (canonical l b v r (x::xs)) (2*i.val)
    let k := seamPos (canonical l b v r (x::xs)) (2*i.val+1)
    have c := physical_cuts l b v r (x::xs) i
    have c₁ : j.val = (blockCut b v l.length (x::xs) i).1 := congrArg Prod.fst c
    have c₂ : k.val = (blockCut b v l.length (x::xs) i).2 := congrArg Prod.snd c
    rw [← c₁,← c₂]
    change ¬ Relation.ReflTransGen (anyLabel δ)
      (stateNat δ s t (rewriteRun δ s t he p) k.val)
      (stateNat δ s t (rewriteRun δ s t he p) j.val)
    have hj' := stateNat_rewrite δ s t he p j
    have hk' := stateNat_rewrite δ s t he p k
    have hb := hp i
    change p.val j = (tr i).1 ∧ p.val k = (tr i).2 at hb
    rw [hj',hk',hb.1,hb.2]
    exact hcross
  exact (no_cross_from_selection δ hBool I F hd marks selected pool hpool hgood b v r
    hpair hlocal m hm hee hvv hev hve hlv hvr ⟨s,hs⟩ ⟨t,ht⟩ p') hAll

#print axioms buffered_crossing_zero
#print axioms canonical_flatten
#print axioms physical_cuts
end BufferedTraceIntegration
