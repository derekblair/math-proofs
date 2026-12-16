import MathProofs.CompressedJump.Signatures
import MathProofs.CompressedJump.Ranks

/-! # Constructing sequential lex priorities on finite posets -/
namespace CompressedJump.Priority

theorem lex_of_gain {u v : List Nat} (su : u.Pairwise (· > ·)) (sv : v.Pairwise (· > ·))
    (gain : ∀ i ∈ u, i ∉ v → ∃ j ∈ v, j ∉ u ∧ i < j) :
    u = v ∨ List.Lex (· < ·) u v := by
  induction u generalizing v with
  | nil => cases v with
    | nil => exact .inl rfl
    | cons => exact .inr .nil
  | cons x u ih =>
    cases v with
    | nil =>
      obtain ⟨_,h,_⟩ := gain x (by simp) (by simp)
      simp at h
    | cons y v =>
      obtain ⟨hu,su⟩ := List.pairwise_cons.mp su
      obtain ⟨hv,_⟩ := List.pairwise_cons.mp sv
      rcases lt_trichotomy x y with lt | rfl | gt
      · exact .inr (.rel lt)
      · have tail (i) (hi : i ∈ u) (out : i ∉ v) : ∃ j ∈ v, j ∉ u ∧ i < j := by
          have ne : i ≠ x := (show i < x from hu i hi).ne
          obtain ⟨j,hj,nj,ij⟩ := gain i (by simp [hi]) (by simp [ne,out])
          simp only [List.mem_cons,not_or] at hj nj
          exact ⟨j,hj.resolve_left nj.1,nj.2,ij⟩
        rcases ih (v := v) su (List.pairwise_cons.mp sv).2 tail with eq | lex
        · rw [eq]; exact .inl rfl
        · exact .inr (.cons lex)
      · have small (j) (hj : j ∈ y :: v) : j < x := by
          rcases List.mem_cons.mp hj with rfl | hj
          · exact gt
          · exact Nat.lt_trans (hv j hj) gt
        obtain ⟨j,hj,_,lt⟩ := gain x (by simp) (fun hx => (small x hx).false)
        exact (lt.asymm (small _ hj)).elim

theorem descending (xs : List Nat) :
    ∃ s : List Nat, s.Pairwise (· > ·) ∧ ∀ i, i ∈ s ↔ i ∈ xs := by
  let cmp := fun a b : Nat => decide (b ≤ a)
  let s := xs.dedup.mergeSort cmp
  have e : s.Perm xs.dedup := List.mergeSort_perm _ _
  have h : s.Pairwise (fun a b => cmp a b = true) :=
    List.pairwise_mergeSort (le := cmp)
      (by simp only [cmp, decide_eq_true_eq]; intros; omega)
      (by simp only [cmp, Bool.or_eq_true, decide_eq_true_eq]; intros; omega) _
  simp only [cmp,decide_eq_true_eq] at h
  have ne : s.Pairwise (· ≠ ·) := e.nodup_iff.mpr (List.nodup_dedup _)
  exact ⟨s,List.Pairwise.imp (fun {_ _} p => lt_of_le_of_ne p.1 (Ne.symm p.2))
    (List.pairwise_and_iff.mpr ⟨h,ne⟩),fun i => e.mem_iff.trans List.mem_dedup⟩

variable {α : Type*} [PartialOrder α] {r : α → Nat} {w : List α}

theorem Ranking.cover_gain (s : Ranking r w)
    (inj : ∀ a ∈ w, ∀ b ∈ w, r a = r b → a = b)
    {a b z : α} (ha : a ∈ w) (hb : b ∈ w) (rank : r b ≤ r a)
    (hz : Covers w b z) (out : ¬ Covers w a z) :
    ∃ y, Covers w a y ∧ ¬ Covers w b y ∧ r z < r y := by
  classical
  have higher : ∃ x ∈ w, a < x ∧ ¬ b < x ∧ r z < r x := by
    by_cases az : a ≤ z
    · have lt : a < z := lt_of_le_of_ne az (fun eq =>
        (s.reverse b hb z hz.1 hz.2.1).not_ge (eq ▸ rank))
      have fail : ¬ ∀ x ∈ w, a < x → ¬ x < z := fun ok => out ⟨hz.1,lt,ok⟩
      push Not at fail
      obtain ⟨x,hx,ax,xz⟩ := fail
      exact ⟨x,hx,ax,fun bx => hz.2.2 x hx bx xz,s.reverse x hx z hz.1 xz⟩
    have ab : ¬ a ≤ b := fun le => az (le.trans hz.2.1.le)
    have ba : ¬ b ≤ a := fun le =>
      (s.reverse _ hb _ ha (lt_of_le_of_ne le (fun e => ab e.ge))).not_ge rank
    obtain ⟨x,hx,ax,bx,zx⟩ := s.exchange _ ha _ hb _ hz.1 ab ba rank hz.2.1 az
    exact ⟨x,hx,ax,fun lt => bx lt.le,lt_of_le_of_ne zx
      (fun e => az ((inj _ hz.1 _ hx e).symm ▸ ax.le))⟩
  obtain ⟨x,hx,ax,bx,zx⟩ := higher
  obtain ⟨y,⟨hy,ay,by'⟩,xy,top⟩ := highest w r (fun u => u ∈ w ∧ a < u ∧ ¬ b < u)
    x ⟨hx,ax,bx⟩
  refine ⟨y,⟨hy,ay,?_⟩,fun h => by' h.2.1,zx.trans_le xy⟩
  intro u hu au uy
  exact (s.reverse u hu y hy uy).not_ge (top u hu ⟨hu,au,fun bu => by' (bu.trans uy)⟩)

theorem Ranking.sequential (s : Ranking r w)
    (inj : ∀ a ∈ w, ∀ b ∈ w, r a = r b → a = b) : ∃ sig, Sequential r w sig := by
  classical
  have exists_sig (a : α) : ∃ l : List Nat, l.Pairwise (· > ·) ∧
      ∀ i, i ∈ l ↔ ∃ z, Covers w a z ∧ r z = i := by
    obtain ⟨l,sorted,mem⟩ := descending ((w.filter fun z => decide (Covers w a z)).map r)
    refine ⟨l,sorted,fun i => ?_⟩
    rw [mem,List.mem_map]
    simp only [List.mem_filter,decide_eq_true_eq]
    exact ⟨fun ⟨z,h,eq⟩ => ⟨z,h.2,eq⟩, fun ⟨z,h,eq⟩ => ⟨z,⟨h.1,h⟩,eq⟩⟩
  choose sig sorted mem using exists_sig
  refine ⟨sig,inj,s.reverse,fun a _ => sorted a,fun a _ => mem a,?_⟩
  intro a ha b hb rank
  apply lex_of_gain (sorted b) (sorted a)
  intro i hi out
  obtain ⟨z,hz,rfl⟩ := (mem b _).mp hi
  obtain ⟨y,hy,ny,lt⟩ := s.cover_gain inj ha hb rank hz
    (fun h => out ((mem a _).mpr ⟨_,h,rfl⟩))
  refine ⟨_,(mem a _).mpr ⟨y,hy,rfl⟩,?_,lt⟩
  intro h
  obtain ⟨v,hv,eq⟩ := (mem b _).mp h
  exact ny (inj v hv.1 y hy.1 eq ▸ hv)

theorem exists_sequential (w : List α) (ok : Legal w) : ∃ r sig, Sequential r w sig := by
  classical
  obtain ⟨r,s,inj⟩ := exists_injective w ok
  exact ⟨r,s.sequential inj⟩

end CompressedJump.Priority
