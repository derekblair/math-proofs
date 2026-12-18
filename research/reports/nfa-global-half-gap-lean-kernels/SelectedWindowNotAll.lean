import ExtractedWindowPieces
import AcceptingCrossingCharge

namespace SelectedWindowNotAll
open ExtractedWindowPieces LiteralWordRuns LiteralRunCrossings
open AcceptingCrossingCharge WeightedBlockPathTransport WeightedBlockWords LiteralPathTransport

variable {Alphabet Q : Type*} [Fintype Q] [DecidableEq Q]

def cutLeft {w : List Alphabet} (A : Alphabet → Matrix Q Q ℕ)
    (x : BufferedWindows.Mark (supportTag A) w) : Fin (w.length+1) :=
  ⟨x.start,Nat.lt_succ_of_le ((x.nonempty.le.trans x.right_lt.le).trans x.end_le)⟩

def cutRight {w : List Alphabet} (A : Alphabet → Matrix Q Q ℕ)
    (x : BufferedWindows.Mark (supportTag A) w) : Fin (w.length+1) :=
  ⟨x.stop,Nat.lt_succ_of_le (x.right_lt.le.trans x.end_le)⟩

/-- The first d members of the selected image cannot all be crossed if the
original accepting run hits fewer than d members of the entire image. -/
theorem not_all_first {w : List Alphabet} (A : Alphabet → Matrix Q Q ℕ)
    (I F : Finset Q) {k h d : ℕ} (hd : d ≤ h)
    (marks : Fin k → BufferedWindows.Mark (supportTag A) w)
    (selected : Fin h ↪o Fin k) (pool : Finset (Fin k))
    (hpool : ∀ i, selected i ∈ pool) (p : Accepted A I F w)
    (hgood : ((Finset.univ.map selected.toEmbedding) ∩
      crossed pool (cutLeft A ∘ marks) (cutRight A ∘ marks) p).card < d) :
    ∃ i : Fin d,
      Relation.ReflTransGen (anyLabel A)
        (stateNat A p.1 p.2.1 p.2.2 (marks (selected (Fin.castLE hd i))).stop)
        (stateNat A p.1 p.2.1 p.2.2 (marks (selected (Fin.castLE hd i))).start) := by
  classical
  by_contra! hn
  let f : Fin d ↪ Fin k := ⟨fun i => selected (Fin.castLE hd i),fun i j hij =>
    Fin.ext (congrArg (fun x : Fin h => x.val) (selected.injective hij))⟩
  have hs : (Finset.univ.map f) ⊆ (Finset.univ.map selected.toEmbedding) ∩
      crossed pool (cutLeft A ∘ marks) (cutRight A ∘ marks) p := by
    intro j hj
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hj
    apply Finset.mem_inter.mpr
    refine ⟨Finset.mem_map.mpr ⟨Fin.castLE hd i,Finset.mem_univ _,rfl⟩,?_⟩
    apply Finset.mem_filter.mpr
    refine ⟨hpool (Fin.castLE hd i),?_⟩
    let x := marks (selected (Fin.castLE hd i))
    have h1 : x.start ≤ w.length := (x.nonempty.le.trans x.right_lt.le).trans x.end_le
    have h2 : x.stop ≤ w.length := x.right_lt.le.trans x.end_le
    have hn' := hn i
    change ¬Relation.ReflTransGen (anyLabel A)
      (p.2.2.val ⟨min x.stop w.length,_⟩) (p.2.2.val ⟨min x.start w.length,_⟩) at hn'
    change ¬Relation.ReflTransGen (anyLabel A) (p.2.2.val (cutRight A x)) (p.2.2.val (cutLeft A x))
    simpa only [Nat.min_eq_left h1,Nat.min_eq_left h2,cutLeft,cutRight] using hn'
  have hc := Finset.card_le_card hs
  rw [Finset.card_map,Finset.card_univ,Fintype.card_fin] at hc
  omega

def firstD {w : List Alphabet} (A : Alphabet → Matrix Q Q ℕ)
    {k h d : ℕ} (hd : d ≤ h) (marks : Fin k → BufferedWindows.Mark (supportTag A) w)
    (selected : Fin h ↪o Fin k) : Fin d → BufferedWindows.Mark (supportTag A) w :=
  fun i => marks (selected (Fin.castLE hd i))

/-- The GoodHomogeneousWindows conclusion and buffer identities explicitly
rule out a pumped accepting run across all first d selected blocks. -/
theorem no_cross_from_selection {w : List Alphabet} (A : Alphabet → Matrix Q Q ℕ)
    (hBool : ∀ a u v, A a u v ≤ 1) (I F : Finset Q) {k h d : ℕ} (hd : d+1 ≤ h)
    (marks : Fin k → BufferedWindows.Mark (supportTag A) w)
    (selected : Fin h ↪o Fin k) (pool : Finset (Fin k))
    (hpool : ∀ i, selected i ∈ pool)
    (hgood : ∀ p : Accepted A I F w, ((Finset.univ.map selected.toEmbedding) ∩
      crossed pool (cutLeft A ∘ marks) (cutRight A ∘ marks) p).card < d+1)
    (b v r : List Alphabet)
    (hpair : ∀ i j, i<j → HGap (supportTag A v)
      (firstD A hd marks selected i) (firstD A hd marks selected j))
    (hlocal : ∀ i, (firstD A hd marks selected i).color=supportTag A b ∧
      supportTag A (w.drop (firstD A hd marks selected i).stop)=supportTag A r)
    (m : Marking) (hn : m.rest.length=d)
    (hee : supportTag A b*supportTag A b=supportTag A b)
    (hvv : supportTag A v*supportTag A v=supportTag A v)
    (hev : supportTag A b*supportTag A v=supportTag A v)
    (hve : supportTag A v*supportTag A b=supportTag A v)
    (hlv : supportTag A (w.take (firstD A hd marks selected 0).start)*supportTag A v=
       supportTag A (w.take (firstD A hd marks selected 0).start))
    (hvr : supportTag A v*supportTag A r=supportTag A r)
    (s : I) (t : F)
    (run : ValidStates A (m.pieces (w.take (firstD A hd marks selected 0).start) b v r).flatten s t) :
    ¬ allCross (Relation.ReflTransGen (anyLabel A))
      (observedSeams (m.pieces (w.take (firstD A hd marks selected 0).start) b v r) run.val) := by
  apply no_pumped_crossing A hBool w b v r d (firstD A hd marks selected) hpair hlocal
    m hn hee hvv hev hve hlv hvr s t ?_ run
  intro old
  let p : Accepted A I F w := ⟨s,t,old⟩
  exact not_all_first A I F hd marks selected pool hpool p (hgood p)

#print axioms no_cross_from_selection
#print axioms not_all_first
end SelectedWindowNotAll
