import MathProofs.Sheehan.EightCutCensus.Parallel.Range

/-!
# Ruling out entire intervals

At the lower word we can test for excessive degree or an improving
symmetry. At the upper word we test for insufficient size. Once all
required edges have been selected, the lower word is the only possible
completion. In this case the symmetry test can also use the sharper upper
bound, or we can exhibit a closed component or a parity obstruction.
-/

namespace Sheehan.EightCutCensus.Parallel

open Finset Multigraph EightCutShort

def inc (x : Nat) (e : Edge) := x == e.1 || x == e.2

variable {n o i : Nat} {T F : List Edge} {a b : Edge → Nat} {d : Nat → Nat}

lemma simple_select (hs : simple n T = true) (i : Nat) (a : Edge → Nat) :
    simple n (select i T a) = true :=
  simple_of_subset hs (fun _ h => (mem_select.mp h).1)
    ((of_decide_eq_true (Bool.and_eq_true_iff.mp hs).2).filter _)

lemma incident (x : Nat) :
    (select i (T.filter (inc x)) a).length = degree (select i T a) x := by
  simp only [degree, List.countP_eq_length_filter, select, List.filter_filter, inc, Bool.and_comm]

def excess (n o : Nat) (a : Edge → Nat) :=
  someBit (List.range n) fun x => threshold o a ((keys n).filter (inc x)) 3

def cycle (n o : Nat) (a : Edge → Nat) (d : Nat → Nat) :=
  someBit (List.range n) d &&&
  (everyBit o (List.range n) fun x =>
    inv o (d x) ||| threshold o a ((keys n).filter (inc x)) 2) &&&
  (everyBit o (keys n) fun e => inv o (a e) ||| same o (d e.1) (d e.2))

lemma cycle_sound (ho : Reads i o) (hs : simple n (keys n) = true)
    (h : Reads i (cycle n o a d)) : sealedOff n (select i (keys n) a)
      (select i (List.range n) d) = true := by
  simp only [cycle, reads_and, reads_or, reads_some, reads_every ho, reads_inv ho,
    reads_threshold ho, incident, reads_same ho, List.mem_range] at h
  obtain ⟨⟨⟨x,hx,hx'⟩,h₁⟩,h₂⟩ := h
  simp only [sealedOff, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
    List.all_eq_true, decide_eq_true_eq, beq_iff_eq, mem_select, List.mem_range]
  refine ⟨⟨?_,fun y hy => ⟨hy.1,(h₁ y hy.1).resolve_left (not_not.mpr hy.2)⟩⟩,?_⟩
  · exact List.ne_nil_of_mem (mem_select.mpr ⟨List.mem_range.mpr hx,hx'⟩)
  · intro e he
    obtain ⟨hlt,hb⟩ := of_decide_eq_true (List.all_eq_true.mp (Bool.and_eq_true_iff.mp hs).1 e he.1)
    have heq := (h₂ e he.1).resolve_left (not_not.mpr he.2)
    apply Bool.eq_iff_iff.mpr
    simp only [List.contains_iff_mem,mem_select,List.mem_range,hlt.trans hb,hb,true_and,heq]

def enough (n o : Nat) (a : Edge → Nat) := threshold o a (keys n) (n-4)

def upper (n o : Nat) (a b : Edge → Nat) (e : Edge) :=
  a e ||| (inv o (enough n o a) &&& b e)

def better (n o : Nat) (a b : Edge → Nat) :=
  someBit (List.range (2*n)) fun k =>
    less o (upper n o a b) (fun e => a (pull n k e)) (keys n)

def invariant (n : Nat) : Bool :=
  (List.range (2*n)).all fun k => (keys n).all fun e => (keys n).contains (pull n k e)

def checkRow (n o : Nat) (a b : Edge → Nat) (d : Nat → Nat) (ok : Nat) :=
  blockRange o a b (keys n) &&&
    (inv o (enough n o b) ||| excess n o a ||| better n o a b |||
      (enough n o a &&& (cycle n o a d ||| ok)))

lemma toFinset_mono {A B : List Edge} (h : A ⊆ B) : A.toFinset ⊆ B.toFinset :=
  fun _ he => List.mem_toFinset.mpr (h (List.mem_toFinset.mp he))

lemma length_le {A B : List Edge} (h : A ⊆ B) (ha : A.Nodup) : A.length ≤ B.length := by
  rw [← List.toFinset_card_of_nodup ha]
  exact (card_le_card (toFinset_mono h)).trans (List.toFinset_card_le B)

lemma degree_le {A B : List Edge} (h : A ⊆ B) (ha : A.Nodup) (x : Nat) :
    degree A x ≤ degree B x := by
  simp only [degree,List.countP_eq_length_filter]
  exact length_le (fun _ he => List.mem_filter.mpr
    ⟨h (List.mem_filter.mp he).1,(List.mem_filter.mp he).2⟩) (ha.filter _)

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {s : Shore V E} {ok : Nat}

theorem row_sound (ho : Reads i o) (hs : simple n (keys n) = true)
    (hi : invariant n = true) (h : Reads i (checkRow n o a b d ok))
    (hok : Reads i ok → Excludes s n (select i (keys n) a))
    (hF : F ⊆ keys n) (hd : F.Nodup) (hl : F.length = n-4) (hm : Maximal n F)
    (ha : code (readAt i a) (keys n) ≤ value n F)
    (hb : value n F ≤ code (readAt i b) (keys n)) : Excludes s n F := by
  intro v hv ht
  rw [checkRow, reads_and] at h
  have hbound := between ho h.1 ha hb
  let A := select i (keys n) a
  have hsub : A ⊆ F := by
    intro e he
    obtain ⟨he,hr⟩ := mem_select.mp he
    exact List.contains_iff_mem.mp ((hbound e he).1 hr)
  have hsa : simple n A = true := simple_select hs i a
  have hda : A.Nodup := of_decide_eq_true (Bool.and_eq_true_iff.mp hsa).2
  have full (he : Reads i (enough n o a)) : F ⊆ A := by
    have hc := (reads_threshold ho).mp he
    have heq : A.toFinset = F.toFinset := eq_of_subset_of_card_le
      (toFinset_mono hsub) (by
        rw [List.toFinset_card_of_nodup hd,List.toFinset_card_of_nodup hda,hl]
        exact hc)
    intro e hf
    exact List.mem_toFinset.mp (heq.symm ▸ List.mem_toFinset.mpr hf : e ∈ A.toFinset)
  have h' := h.2
  rw [reads_or, reads_or, reads_or, reads_inv ho, reads_and, reads_or] at h'
  rcases h' with ((h | h) | h) | ⟨he,h⟩
  · apply h
    apply (reads_threshold ho).mpr
    rw [← hl]
    apply length_le _ hd
    exact fun e he => mem_select.mpr
      ⟨hF he,(hbound e (hF he)).2 (List.contains_iff_mem.mpr he)⟩
  · obtain ⟨x,hx,hx'⟩ := reads_some.mp h
    have hh := (reads_threshold ho).mp hx'
    rw [incident] at hh
    have hh' := hh.trans (degree_le hsub hda x)
    have hg := s.red.1 (v x)
    rw [hv.degree_eq s.inj ht (simple_of_subset hs hF hd) (List.mem_range.mp hx)] at hg
    omega
  · obtain ⟨k,hk,hk'⟩ := reads_some.mp h
    have hr := (reads_less ho).mp hk'
    apply (not_le.mpr hr)
    refine le_trans (b := code (fun e => F.contains (pull n k e)) (keys n)) ?_
      ((hm k (List.mem_range.mp hk)).trans ?_)
    · apply code_mono
      intro e he hx
      have hp := List.contains_iff_mem.mp (List.all_eq_true.mp (List.all_eq_true.mp hi k hk) e he)
      exact List.contains_iff_mem.mpr (hsub (mem_select.mpr ⟨hp,hx⟩))
    · apply code_mono
      intro e he hx
      change Reads i (upper n o a b e)
      rw [upper,reads_or,reads_and,reads_inv ho]
      by_cases hfull : Reads i (enough n o a)
      · exact Or.inl (mem_select.mp (full hfull (List.contains_iff_mem.mp hx))).2
      · exact Or.inr ⟨hfull,(hbound e he).2 hx⟩
  · have hz : Excludes s n A := h.elim
      (fun hcy => sealed_sound s hsa (cycle_sound ho hs hcy)) hok
    apply hz v hv
    unfold Represents at ht ⊢
    rw [← ht]
    ext e
    simp only [List.mem_toFinset, List.mem_map]
    exact ⟨fun ⟨x,hx,hx'⟩ => ⟨x,hsub hx,hx'⟩, fun ⟨x,hx,hx'⟩ => ⟨x,full he hx,hx'⟩⟩

/-- Only the successful rows require a separate graph argument. -/
theorem batch {w l u : Nat} (hs : simple n (keys n) = true) (hi : invariant n = true)
    (hw : 0 < w) (hl : code (readAt 0 a) (keys n) = l)
    (hu : code (readAt (w-1) b) (keys n) + 1 = u)
    (hstep : mask (w-1) &&&
      successor (mask w) b (fun e => a e >>> 1) (keys n) = mask (w-1))
    (hrows : mask w &&& checkRow n (mask w) a b d ok = mask w)
    (hok : ∀ i < w, Reads i ok → Excludes s n (select i (keys n) a)) :
    SafeRange s n l u := by
  intro F hf hd hlen hm ha hb
  obtain ⟨i,hiw,ha',hb'⟩ := locate hw hstep (hl.symm ▸ ha : code (readAt 0 a) (keys n) ≤ value n F)
    (by omega)
  have ho := reads_mask.mpr hiw
  exact row_sound ho hs hi (reads_full hrows ho) (hok i hiw) hf hd hlen hm ha' hb'

end Sheehan.EightCutCensus.Parallel
