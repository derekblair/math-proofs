import BufferedWindows
import LiteralPathTransport
import WeightedBlockPathTransport
import LiteralRunCrossings

namespace ExtractedWindowPieces
open LiteralPathTransport LiteralWordRuns WeightedBlockWords WeightedBlockPathTransport
variable {Alphabet Q : Type*}

/-- Ordered disjoint windows with explicit cut bounds. -/
inductive Ordered (N : ℕ) : ℕ → List (ℕ × ℕ) → Prop
  | nil {a} : a ≤ N → Ordered N a []
  | cons {a b c L} : a ≤ b → b ≤ c → Ordered N c L → Ordered N a ((b,c)::L)

theorem Ordered.base_le {N a : ℕ} {L : List (ℕ×ℕ)} (h : Ordered N a L) : a ≤ N := by
  induction h with
  | nil h => exact h
  | cons h₁ h₂ _ ih => exact h₁.trans (h₂.trans ih)

def pieces (w : List Alphabet) (a : ℕ) : List (ℕ×ℕ) → List (List Alphabet)
  | [] => [w.drop a]
  | (b,c)::L => BufferedWindows.slice w a b :: BufferedWindows.slice w b c :: pieces w c L

theorem pieces_flatten (w : List Alphabet) (a : ℕ) (L : List (ℕ×ℕ))
    (h : Ordered w.length a L) : (pieces w a L).flatten = w.drop a := by
  induction h with
  | nil => simp [pieces]
  | @cons a b c L hab hbc _ ih =>
    simp only [pieces,List.flatten_cons,ih]
    rw [← BufferedWindows.suffix_split w hbc,← BufferedWindows.suffix_split w hab]

def literalEnds (run : ℕ → Q) (N : ℕ) : List (ℕ×ℕ) → List Q
  | [] => [run N]
  | (b,c)::L => run b :: run c :: literalEnds run N L

theorem seams_cut_positions (w : List Alphabet) (a : ℕ) (L : List (ℕ×ℕ))
    (h : Ordered w.length a L) (run : ℕ → Q) :
    observedSeams (pieces w a L) (fun i => run (a+i.val)) =
      literalEnds run w.length L := by
  induction h with
  | @nil a h =>
    simp only [pieces,observedSeams,splitState,leftPos,Fin.val_last,literalEnds,List.length_drop]
    rw [show a+(w.length-a)=w.length by omega]
  | @cons a b c L hab hbc hTail ih =>
    simp only [pieces,observedSeams,literalEnds,splitState,Function.comp_apply,leftPos,
      rightPos,Fin.val_last]
    have hbl := BufferedWindows.slice_length w hab (hbc.trans hTail.base_le)
    have hcl := BufferedWindows.slice_length w hbc hTail.base_le
    simp only [hbl,hcl]
    have e1 : a+(b-a)=b := by omega
    have e2 : a+(b-a+(c-b))=c := by omega
    rw [e1,e2]
    have e3 :
        ((fun i : Fin ((pieces w a ((b,c)::L)).flatten.length+1) => run (a+i.val)) ∘
           rightPos (BufferedWindows.slice w a b) (BufferedWindows.slice w b c :: pieces w c L).flatten) ∘
           rightPos (BufferedWindows.slice w b c) (pieces w c L).flatten =
         (fun i => run (c+i.val)) := by
      funext i
      change run (a+((BufferedWindows.slice w a b).length+
        ((BufferedWindows.slice w b c).length+i.val))) = run (c+i.val)
      rw [hbl,hcl]
      congr 1
      omega
    exact congrArg (fun t => run b :: run c :: t)
      ((congrArg (observedSeams (pieces w c L)) e3).trans ih)

inductive TailTags {M : Type*} (tag : List Alphabet → M) (w : List Alphabet) (e V R : M) :
    ℕ → List (ℕ×ℕ) → Prop
  | nil {a} : tag (w.drop a)=R → TailTags tag w e V R a []
  | cons {a b c L} : tag (BufferedWindows.slice w a b)=V →
      tag (BufferedWindows.slice w b c)=e → TailTags tag w e V R c L →
      TailTags tag w e V R a ((b,c)::L)

theorem tail_tags {M : Type*} (tag : List Alphabet → M) (w : List Alphabet)
    (a : ℕ) (cuts : List (ℕ×ℕ)) (e V R : M) (h : TailTags tag w e V R a cuts) :
    (pieces w a cuts).map tag = (List.replicate cuts.length [V,e]).flatten ++ [R] := by
  induction h with
  | nil hr => simp [pieces,hr]
  | @cons a b c L hg he _ ih =>
    simp [pieces,hg,he,ih,List.replicate_succ]

theorem pieces_tag_general {M : Type*} (tag : List Alphabet → M)
    (w : List Alphabet) (a b c : ℕ) (cuts : List (ℕ×ℕ)) (L e V R : M)
    (hp : tag (BufferedWindows.slice w a b)=L)
    (he : tag (BufferedWindows.slice w b c)=e)
    (h : TailTags tag w e V R c cuts) :
    (pieces w a ((b,c)::cuts)).map tag = L :: e :: ((List.replicate cuts.length [V,e]).flatten ++ [R]) := by
  simp [pieces,hp,he,tail_tags tag w c cuts e V R h]

private theorem constant_flatmap {X Y : Type*} (k : List Y) (l : List X) :
    l.flatMap (fun _ => k) = (List.replicate l.length k).flatten := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [List.flatMap_cons,ih,List.replicate_succ]

private theorem sameSupport_of_tag_map {Q : Type*} [Fintype Q] [DecidableEq Q]
    (A : Alphabet → Matrix Q Q ℕ) (x y : List (List Alphabet))
    (h : x.map (supportTag A)=y.map (supportTag A)) :
    List.Forall₂ (SameSupport A) x y := by
  induction x generalizing y with
  | nil => cases y with
    | nil => exact .nil
    | cons => simp at h
  | cons p ps ih =>
    cases y with
    | nil => simp at h
    | cons q qs =>
      simp only [List.map_cons,List.cons.injEq] at h
      refine .cons (fun i j => ?_) (ih qs h.2)
      exact GlobalGapShortening.Support.same_ofMatrix
        ((supportTag_eq A p).symm.trans (h.1.trans (supportTag_eq A q))) i j

def rewriteRun {w v : List Alphabet} (A : Alphabet → Matrix Q Q ℕ)
    (s t : Q) (e : w=v) (p : ValidStates A w s t) : ValidStates A v s t :=
  e ▸ p

theorem rewriteRun_val {w v : List Alphabet} (A : Alphabet → Matrix Q Q ℕ)
    (s t : Q) (e : w=v) (p : ValidStates A w s t) (i : Fin (v.length+1)) :
    (rewriteRun A s t e p).val i =
      p.val (Fin.cast (congrArg (fun z : List Alphabet => z.length+1) e.symm) i) := by
  cases e
  rfl

def stateNat {w : List Alphabet} (A : Alphabet → Matrix Q Q ℕ)
    (s t : Q) (p : ValidStates A w s t) (i : ℕ) : Q :=
  p.val ⟨min i w.length,by omega⟩

def allCross (R : Q → Q → Prop) : List Q → Prop
  | x::y::more => ¬R y x ∧ allCross R more
  | _ => True

theorem allCross_literal (R : Q → Q → Prop) (run : ℕ → Q) (N : ℕ)
    (L : List (ℕ×ℕ)) :
    allCross R (literalEnds run N L) ↔ ∀ p ∈ L, ¬R (run p.2) (run p.1) := by
  induction L with
  | nil => simp [allCross,literalEnds]
  | cons p ps ih =>
    rcases p with ⟨a,b⟩
    simp [allCross,literalEnds,ih]

/-- Starting from a literal accepting amplified run crossing all its marked
blocks, produce an accepting path across exactly the corresponding original
window cuts. Original gaps and middle words need only have their prescribed
support tags. A no-cross assertion on the chosen original windows therefore
contradicts the existence of this amplified run. -/
theorem transport_back {Q : Type*} [Fintype Q] [DecidableEq Q]
    (A : Alphabet → Matrix Q Q ℕ) (hBool : ∀ a u v, A a u v ≤ 1)
    (w l b v r : List Alphabet) (p q : ℕ) (cuts : List (ℕ×ℕ))
    (ho : Ordered w.length 0 ((p,q)::cuts))
    (hle : supportTag A (BufferedWindows.slice w 0 p)=supportTag A l)
    (hbe : supportTag A (BufferedWindows.slice w p q)=supportTag A b)
    (hmore : TailTags (supportTag A) w (supportTag A b) (supportTag A v)
      (supportTag A r) q cuts)
    (m : Marking) (hn : m.rest.length=cuts.length)
    (hee : supportTag A b*supportTag A b=supportTag A b)
    (hvv : supportTag A v*supportTag A v=supportTag A v)
    (hev : supportTag A b*supportTag A v=supportTag A v)
    (hve : supportTag A v*supportTag A b=supportTag A v)
    (hlv : supportTag A l*supportTag A v=supportTag A l)
    (hvr : supportTag A v*supportTag A r=supportTag A r)
    (s t : Q) (run : ValidStates A (m.pieces l b v r).flatten s t)
    (hc : allCross (Relation.ReflTransGen (LiteralRunCrossings.anyLabel A))
      (observedSeams (m.pieces l b v r) run.val)) :
    ∃ old : ValidStates A w s t, ∀ z ∈ ((p,q)::cuts),
      ¬Relation.ReflTransGen (LiteralRunCrossings.anyLabel A)
        (stateNat A s t old z.2) (stateNat A s t old z.1) := by
  let ys := pieces w 0 ((p,q)::cuts)
  have hy : ys.flatten=w := by simpa [ys] using pieces_flatten w 0 _ ho
  have hp : ys.map (supportTag A) =
      supportTag A l :: supportTag A b ::
      ((List.replicate cuts.length [supportTag A v,supportTag A b]).flatten ++ [supportTag A r]) :=
    pieces_tag_general (supportTag A) w 0 p q cuts _ _ _ _ hle hbe hmore
  have hm := Marking.pieces_tags m (fun a => GlobalGapShortening.Support.ofMatrix (A a))
    l b v r hee hvv hev hve hlv hvr
  change (m.pieces l b v r).map (supportTag A) =
    m.tagPattern (supportTag A l) (supportTag A b) (supportTag A v) (supportTag A r) at hm
  rw [Marking.tagPattern,constant_flatmap _ _,hn,← hp] at hm
  obtain ⟨old,hOld⟩ := transport_observed A hBool s t run (sameSupport_of_tag_map A _ _ hm)
  let old' := rewriteRun A s t hy old
  let g := stateNat A s t old'
  have hg : (fun i : Fin (ys.flatten.length+1) => g (0+i.val)) = old.val := by
    funext i
    have hi : i.val ≤ w.length := by have := i.isLt; have := congrArg List.length hy; omega
    simp only [g,stateNat,Nat.zero_add,Nat.min_eq_left hi,old',rewriteRun_val]
    rfl
  have hseams := seams_cut_positions w 0 ((p,q)::cuts) ho g
  change observedSeams ys (fun i => g (0+i.val)) = _ at hseams
  rw [hg,hOld] at hseams
  have hcr := hc
  rw [hseams] at hcr
  exact ⟨old',(allCross_literal _ g w.length _).mp hcr⟩

section Extraction
variable {M : Type*} [Monoid M] {tag : List Alphabet → M} {w : List Alphabet}

def cutsFrom (S : List (BufferedWindows.Mark tag w)) : List (ℕ×ℕ) :=
  S.map fun x => (x.start,x.stop)

def HGap (V : M) (x y : BufferedWindows.Mark tag w) : Prop :=
  x.right ≤ y.left ∧ tag (BufferedWindows.slice w x.stop y.start)=V

/-- Generate both literal-cut order and local support facts directly from
the selected monochromatic original marks. -/
theorem tail_from_marks (e V R : M) (x : BufferedWindows.Mark tag w)
    (S : List (BufferedWindows.Mark tag w))
    (hpair : List.Pairwise (HGap V) S)
    (hx : ∀ y ∈ S, HGap V x y)
    (hlocal : ∀ y ∈ x::S, y.color=e ∧ tag (w.drop y.stop)=R) :
    Ordered w.length x.stop (cutsFrom S) ∧ TailTags tag w e V R x.stop (cutsFrom S) := by
  induction S generalizing x with
  | nil =>
    exact ⟨.nil (x.right_lt.le.trans x.end_le), .nil (hlocal x (by simp)).2⟩
  | cons y S ih =>
    obtain ⟨hyS,hSS⟩ := List.pairwise_cons.mp hpair
    obtain ⟨ho,ht⟩ := ih y hSS hyS (fun z hz => hlocal z (List.mem_cons_of_mem _ hz))
    obtain ⟨hxy,hGap⟩ := hx y (by simp)
    have hmid := y.middleTag.trans (hlocal y (by simp)).1
    exact ⟨.cons (x.right_lt.le.trans (hxy.trans y.left_lt.le)) y.nonempty.le ho,
      .cons hGap hmid ht⟩

theorem from_marks (e V R : M) (x : BufferedWindows.Mark tag w)
    (S : List (BufferedWindows.Mark tag w))
    (hpair : List.Pairwise (HGap V) (x::S))
    (hlocal : ∀ y ∈ x::S, y.color=e ∧ tag (w.drop y.stop)=R) :
    Ordered w.length 0 (cutsFrom (x::S)) ∧
      tag (BufferedWindows.slice w 0 x.start)=tag (w.take x.start) ∧
      tag (BufferedWindows.slice w x.start x.stop)=e ∧
      TailTags tag w e V R x.stop (cutsFrom S) := by
  obtain ⟨hx,hs⟩ := List.pairwise_cons.mp hpair
  obtain ⟨ho,ht⟩ := tail_from_marks e V R x S hs hx hlocal
  refine ⟨.cons (Nat.zero_le _) x.nonempty.le ho, ?_, x.middleTag.trans (hlocal x (by simp)).1, ht⟩
  simp [BufferedWindows.slice]

theorem from_indexed_marks (e V R : M) (d : ℕ)
    (S : Fin (d+1) → BufferedWindows.Mark tag w)
    (hpair : ∀ i j, i < j → HGap V (S i) (S j))
    (hlocal : ∀ i, (S i).color=e ∧ tag (w.drop (S i).stop)=R) :
    Ordered w.length 0 (cutsFrom (List.ofFn S)) ∧
      tag (BufferedWindows.slice w 0 (S 0).start)=tag (w.take (S 0).start) ∧
      tag (BufferedWindows.slice w (S 0).start (S 0).stop)=e ∧
      TailTags tag w e V R (S 0).stop (cutsFrom (List.ofFn (fun i : Fin d => S i.succ))) := by
  have ph : (List.ofFn S).Pairwise (HGap V) := List.pairwise_ofFn.mpr (fun i j h => hpair i j h)
  have hl : ∀ x ∈ List.ofFn S, x.color=e ∧ tag (w.drop x.stop)=R := by
    intro x hx
    obtain ⟨i,rfl⟩ := ((List.mem_ofFn' S x).1 hx)
    exact hlocal i
  have he : List.ofFn S = S 0 :: List.ofFn (fun i : Fin d => S i.succ) := by rw [List.ofFn_succ]
  have hk := from_marks e V R (S 0) (List.ofFn (fun i : Fin d => S i.succ)) (he ▸ ph) (he ▸ hl)
  exact ⟨he.symm ▸ hk.1,hk.2⟩

/-- The actual cut words from three homogeneous marks supply the required
six support absorptions, with no additional algebraic assumptions. -/
theorem identities_from_three
    (append : ∀ u v, tag (u++v)=tag u*tag v)
    (x y z : BufferedWindows.Mark tag w) (V : M)
    (hxy : HGap V x y) (hxz : HGap V x z) (hyz : HGap V y z)
    (hc : x.color=y.color)
    (hp : tag (w.take x.start)=tag (w.take y.start))
    (hr : tag (w.drop x.stop)=tag (w.drop y.stop)) :
    let L := tag (w.take x.start)
    let e := tag (BufferedWindows.slice w x.start x.stop)
    let R := tag (w.drop x.stop)
    e*e=e ∧ V*V=V ∧ e*V=V ∧ V*e=V ∧ L*V=L ∧ V*R=R := by
  dsimp
  rw [x.middleTag]
  have h := BufferedWindows.gap_stabilizes tag append w x y hxy.1 hc hp hr
  dsimp at h
  rw [hxy.2] at h
  have hv := BufferedWindows.homogeneous_gap_idem tag append w x y z
    (x.right_lt.le.trans (hxy.1.trans y.left_lt.le))
    (y.right_lt.le.trans (hyz.1.trans z.left_lt.le))
    (hxy.2.trans hxz.2.symm) (hyz.2.trans hxz.2.symm) (by
      rw [hxz.2,← hc]
      exact h.2.1)
  rw [hxz.2] at hv
  exact ⟨x.idem,hv,h⟩

end Extraction

/-- Direct no-cross consequence for the chosen nonempty ordered mark family. -/
theorem no_pumped_crossing {Q : Type*} [Fintype Q] [DecidableEq Q]
    (A : Alphabet → Matrix Q Q ℕ) (hBool : ∀ a u v, A a u v ≤ 1)
    (w b v r : List Alphabet) (d : ℕ)
    (S : Fin (d+1) → BufferedWindows.Mark (supportTag A) w)
    (hpair : ∀ i j, i < j → HGap (supportTag A v) (S i) (S j))
    (hlocal : ∀ i, (S i).color=supportTag A b ∧ supportTag A (w.drop (S i).stop)=supportTag A r)
    (m : Marking) (hn : m.rest.length=d)
    (hee : supportTag A b*supportTag A b=supportTag A b)
    (hvv : supportTag A v*supportTag A v=supportTag A v)
    (hev : supportTag A b*supportTag A v=supportTag A v)
    (hve : supportTag A v*supportTag A b=supportTag A v)
    (hlv : supportTag A (w.take (S 0).start)*supportTag A v=supportTag A (w.take (S 0).start))
    (hvr : supportTag A v*supportTag A r=supportTag A r)
    (s t : Q)
    (hgood : ∀ old : ValidStates A w s t, ∃ i,
      Relation.ReflTransGen (LiteralRunCrossings.anyLabel A)
        (stateNat A s t old (S i).stop) (stateNat A s t old (S i).start))
    (run : ValidStates A (m.pieces (w.take (S 0).start) b v r).flatten s t) :
    ¬ allCross (Relation.ReflTransGen (LiteralRunCrossings.anyLabel A))
      (observedSeams (m.pieces (w.take (S 0).start) b v r) run.val) := by
  intro hc
  obtain ⟨ho,hle,hbe,ht⟩ := from_indexed_marks _ _ _ d S hpair hlocal
  have he : cutsFrom (List.ofFn S) =
      ((S 0).start,(S 0).stop)::cutsFrom (List.ofFn (fun i : Fin d => S i.succ)) := by
    rw [List.ofFn_succ]
    rfl
  have hm : m.rest.length=(cutsFrom (List.ofFn (fun i : Fin d => S i.succ))).length := by
    simpa [cutsFrom] using hn
  obtain ⟨old,hOld⟩ := transport_back A hBool w (w.take (S 0).start) b v r
    (S 0).start (S 0).stop _ (he ▸ ho) hle hbe ht m hm hee hvv hev hve hlv hvr s t run hc
  obtain ⟨i,hi⟩ := hgood old
  have hz : ((S i).start,(S i).stop) ∈ cutsFrom (List.ofFn S) :=
    List.mem_map.mpr ⟨S i, (List.mem_ofFn' S (S i)).2 ⟨i,rfl⟩,rfl⟩
  rw [he] at hz
  exact hOld _ hz hi

#print axioms identities_from_three
#print axioms no_pumped_crossing
#print axioms from_indexed_marks
#print axioms from_marks
#print axioms transport_back
#print axioms pieces_flatten
#print axioms seams_cut_positions
#print axioms pieces_tag_general
end ExtractedWindowPieces
