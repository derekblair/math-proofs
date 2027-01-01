import MathProofs.HasseJump.BagEnlarge
import MathProofs.HasseJump.BagShort

/-! # All attainable measured widths, with and without the report limits -/

namespace HasseJump.Frontier
open HasseTreedepth Param Finset

namespace BagTree

variable {n k : ℕ} {G : Fin n → Fin n → Prop} {T : BagTree (Fin n)}

/-- For a nonempty vertex set a largest row has exactly k+1 entries,
including at k = 0 where the measured width alone cannot show this. -/
theorem longest (h : Valid G T k) (measured : width (write Fin.val T) = k)
    (pos : 0 < n) : ∃ p, (T.look p).length = k+1 := by
  by_contra! no
  have shorter (p : Path) : (T.look p).length ≤ k := by
    have := h.small p
    have := no p
    omega
  by_cases zero : k = 0
  · obtain ⟨p,hp⟩ := h.full.home ⟨0,pos⟩ (mem_univ _)
    have := shorter p
    have := List.length_pos_of_mem hp.here
    omega
  have lt : width (write Fin.val T) ≤ k-1 := by
    rw [width_le]
    intro p
    have := shorter p
    omega
  omega

theorem raise_width (h : Valid G T k) (measured : width (write Fin.val T) = k)
    (room : k+1 < n) :
    ∃ U : BagTree (Fin n), Valid G U (k+1) ∧ width (write Fin.val U) = k+1 ∧
      (write Fin.val U).length = (write Fin.val T).length := by
  obtain ⟨p,full⟩ := longest h measured (by omega)
  have missing : ∃ x, x ∉ T.look p := by
    by_contra! all
    have sub : univ ⊆ (T.look p).toFinset := fun x _ => List.mem_toFinset.mpr (all x)
    have big := card_le_card sub
    rw [card_univ,Fintype.card_fin,List.toFinset_card_of_nodup (h.full.distinct p),full] at big
    omega
  obtain ⟨x,hx⟩ := missing
  exact ⟨enlarge x T,enlarge_valid x h,enlarge_exact x h p full hx Fin.val,
    enlarge_length x Fin.val T⟩

end BagTree

namespace Transfer.Traversal

variable (P : Poset)

theorem bagsBit_upper {b : ℕ} {w : BagTree.Tape} (ok : bagsBit P b w = true) :
    b ≤ P.code.N - 1 := by
  obtain ⟨eq,T,rfl,h⟩ := (bagsBit_iff P b w).mp ok
  rw [← eq,BagTree.width_le]
  intro p
  exact (h.row_bound p).trans (by omega)

/-- Every width in the interval occurs on a tree with precisely n forks. -/
theorem bagsBit_exists (b : ℕ) (lo : treewidth (HasseAdj P.code.rel) ≤ b)
    (hi : b ≤ P.code.N - 1) :
    ∃ w : BagTree.Tape, w.length = 2*P.code.N+1 ∧ bagsBit P b w = true := by
  induction b with
  | zero =>
    obtain ⟨w,len,ok⟩ := BagTree.attained P
    rw [Nat.eq_zero_of_le_zero lo,BagTree.inspectWidth_eq] at ok
    exact ⟨w,len,ok⟩
  | succ b ih =>
    by_cases eq : treewidth (HasseAdj P.code.rel) = b+1
    · obtain ⟨w,len,ok⟩ := BagTree.attained P
      rw [eq,BagTree.inspectWidth_eq] at ok
      exact ⟨w,len,ok⟩
    obtain ⟨w,len,ok⟩ := ih (by omega) (by omega)
    obtain ⟨eq,T,rfl,h⟩ := (bagsBit_iff P b w).mp ok
    obtain ⟨U,valid,width,size⟩ := BagTree.raise_width h eq (by omega)
    exact ⟨_,size.trans len,(bagsBit_iff P _ _).mpr ⟨width,U,rfl,valid⟩⟩

theorem report_widths (t b : ℕ) :
    (∃ w, reportBit P (t,b,w) = true) ↔ t = guess P.code ∧
      treewidth (HasseAdj P.code.rel) ≤ b ∧ b ≤ P.code.N - 1 ∧ b ≤ 5*(t+1) := by
  constructor
  · rintro ⟨w,ok⟩
    have lo := (reportBit_bounds P ok).2
    rw [reportBit,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,firstBit_iff] at ok
    exact ⟨ok.2.2,lo,bagsBit_upper P ok.1,ok.2.1.2.1⟩
  · rintro ⟨rfl,lo,hi,cap⟩
    obtain ⟨w,len,ok⟩ := bagsBit_exists P b lo hi
    refine ⟨w,?_⟩
    rw [reportBit,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,firstBit_iff]
    exact ⟨ok,⟨(guess_spec P).1.trans lo,cap,len.le⟩,rfl⟩

end Transfer.Traversal
end HasseJump.Frontier
