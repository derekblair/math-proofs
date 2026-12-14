import MathProofs.Sheehan.EightCutCensus.Parallel.Block

/-!
# One check for a half-open range

The input supplies columns, not a claimed list of representatives. The
checker reconstructs coverage using the first word, the final word and
all adjacent pairs. Exceptional rows can use the original walk verifier,
including its explicit partitions for singleton support.
-/

namespace Sheehan.EightCutCensus.Parallel

open EightCutShort

structure Columns where
  lo : Edge → Nat
  hi : Edge → Nat
  closed : Nat → Nat
  ports : Fin 8 → Word
  pool : List Witness

abbrev Extra := List (List Edge × Proof)

def rare (n o : Nat) (a : Edge → Nat) (xs : Extra) :=
  someBit xs fun u => equal o a (fun e => flag o (u.1.contains e)) (keys n)

def target (n w : Nat) (t : Columns) (xs : Extra) :=
  refuted n (mask w) t.lo t.ports t.pool ||| rare n (mask w) t.lo xs

def check (n w l u : Nat) (t : Columns) (xs : Extra) : Bool :=
  decide (0 < w) && code (readAt 0 t.lo) (keys n) == l &&
    code (readAt (w-1) t.hi) (keys n) + 1 == u &&
    (mask (w-1) &&& successor (mask w) t.hi (fun e => t.lo e >>> 1) (keys n)) == mask (w-1) &&
    (mask w &&& checkRow n (mask w) t.lo t.hi t.closed (target n w t xs)) == mask w &&
    xs.all fun u => u.1.all (keys n).contains && verify n u.1 u.2

def setup (n : Nat) := simple n (keys n) && simple n (edges n) && invariant n

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {n w l u : Nat}

theorem checked (s : Shore V E) (t : Columns) (xs : Extra) (hs : setup n = true)
    (h : check n w l u t xs = true) : SafeRange s n l u := by
  simp only [setup,Bool.and_eq_true] at hs
  simp only [check,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,List.all_eq_true,
    List.contains_iff_mem] at h
  obtain ⟨⟨⟨⟨⟨hw,hl⟩,hu⟩,hp⟩,hr⟩,hx⟩ := h
  refine batch hs.1.1 hs.2 hw hl hu hp hr ?_
  intro i hi ht
  have ho := reads_mask.mpr hi
  rcases reads_or.mp ht with h | h
  · exact refuted_sound s hs.1.1 hs.1.2 ho h
  obtain ⟨⟨F,c⟩,hf,he⟩ := reads_some.mp h
  obtain ⟨hsub,hv⟩ := hx _ hf
  have eq (e : Edge) : e ∈ select i (keys n) t.lo ↔ e ∈ F := by
    rw [mem_select]
    have ha (hmem : e ∈ keys n) : Reads i (t.lo e) ↔ e ∈ F := by
      have he' := (reads_every ho).mp he e hmem
      rw [reads_same ho, reads_flag ho, List.contains_iff_mem] at he'
      exact he'
    exact ⟨fun ⟨he₁,he₂⟩ => (ha he₁).mp he₂,fun he' =>
      ⟨hsub e he',(ha (hsub e he')).mpr he'⟩⟩
  intro v hframe ht
  apply verify_sound s hv v hframe
  unfold Represents at ht ⊢
  rw [← ht]
  ext e
  simp only [List.mem_toFinset,List.mem_map,eq]

end Sheehan.EightCutCensus.Parallel
