import MathProofs.HasseJump.BagTape

/-! # Increasing the measured width without changing the tree

Insert a vertex into every bag that lacks it. The vertex now occurs
everywhere and the occurrence positions of other vertices are unchanged.
-/

namespace HasseJump.Frontier.BagTree

variable {V : Type} [DecidableEq V] (x : V)

private def addTo (b : List V) := if x ∈ b then b else x :: b

def enlarge : BagTree V → BagTree V
  | .tip b => .tip (addTo x b)
  | .fork b l r => .fork (addTo x b) (enlarge l) (enlarge r)

theorem enlarge_length (f : V → ℕ) (T : BagTree V) :
    (write f (enlarge x T)).length = (write f T).length := by
  induction T with
  | tip b => rfl
  | fork b l r il ir => simp only [enlarge,write,List.length_append,il,ir,List.length_singleton]

private theorem enlarge_rows (T : BagTree V) (p : Path) :
    (T.look p = [] ∧ (enlarge x T).look p = []) ∨
    (enlarge x T).look p = addTo x (T.look p) := by
  induction T generalizing p with
  | tip b =>
    cases p
    · exact .inr rfl
    · exact .inl ⟨rfl,rfl⟩
  | fork b l r il ir =>
    cases p with
    | nil => exact .inr rfl
    | cons a p =>
      cases a
      · exact il p
      · exact ir p

private theorem at_top (T : BagTree V) : Home (enlarge x T) x [] := by
  have here (b : List V) : x ∈ addTo x b := by
    unfold addTo
    split
    · assumption
    · exact List.mem_cons_self
  induction T with
  | tip b => exact home_tip (here b)
  | fork b l r il ir => exact home_join (here b) (fun _ _ => il) (fun _ _ => ir)

private theorem enlarge_mem {T : BagTree V} {y : V} {p : Path} (m : y ∈ T.look p) :
    y ∈ (enlarge x T).look p := by
  rcases enlarge_rows x T p with ⟨empty,_⟩ | eq
  · rw [empty] at m
    exact (List.not_mem_nil m).elim
  rw [eq,addTo]
  split
  · exact m
  · exact List.mem_cons_of_mem _ m

private theorem enlarge_other {T : BagTree V} {y : V} {p : Path}
    (ne : y ≠ x) (m : y ∈ (enlarge x T).look p) : y ∈ T.look p := by
  rcases enlarge_rows x T p with ⟨_,empty⟩ | eq
  · rw [empty] at m
    exact (List.not_mem_nil m).elim
  rw [eq,addTo] at m
  split at m
  · exact m
  · exact (List.mem_cons.mp m).resolve_left ne

theorem enlarge_valid [Fintype V] {G : V → V → Prop} {T : BagTree V} {k : ℕ}
    (h : Valid G T k) : Valid G (enlarge x T) (k+1) := by
  refine ⟨⟨?_,fun y _ _ => Finset.mem_univ y,?_,?_⟩,?_⟩
  · intro p
    rcases enlarge_rows x T p with ⟨_,empty⟩ | eq
    · rw [empty]; exact List.nodup_nil
    rw [eq,addTo]
    split
    · exact h.full.distinct p
    · exact List.nodup_cons.mpr ⟨by assumption,h.full.distinct p⟩
  · intro y hy
    by_cases e : y = x
    · subst y
      exact ⟨[],at_top x T⟩
    obtain ⟨p,hp⟩ := h.full.home y hy
    exact ⟨p,enlarge_mem x hp.here,
      fun q m => hp.above q (enlarge_other x e m),
      fun q m r a b => enlarge_mem x (hp.between q (enlarge_other x e m) r a b)⟩
  · intro u hu v hv edge
    obtain ⟨p,a,b⟩ := h.full.edge u hu v hv edge
    exact ⟨p,enlarge_mem x a,enlarge_mem x b⟩
  · intro p
    rcases enlarge_rows x T p with ⟨_,empty⟩ | eq
    · rw [empty]; exact Nat.zero_le _
    rw [eq,addTo]
    split
    · exact (h.small p).trans (Nat.le_succ _)
    · exact Nat.succ_le_succ (h.small p)

theorem enlarge_exact [Fintype V] {G : V → V → Prop} {T : BagTree V} {k : ℕ}
    (h : Valid G T k) (p : Path) (full : (T.look p).length = k+1) (missing : x ∉ T.look p)
    (f : V → ℕ) : width (write f (enlarge x T)) = k+1 := by
  refine le_antisymm ((width_le f (enlarge x T) (k+1)).mpr (enlarge_valid x h).small) ?_
  by_contra! lt
  have small := (width_le f (enlarge x T) k).mp (by omega) p
  rcases enlarge_rows x T p with ⟨empty,_⟩ | eq
  · rw [empty,List.length_nil] at full
    omega
  rw [eq,addTo,if_neg missing,List.length_cons,full] at small
  omega

end HasseJump.Frontier.BagTree
