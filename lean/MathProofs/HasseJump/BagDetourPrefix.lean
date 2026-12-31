import MathProofs.HasseJump.BagDetourCandidate

/-! # Four cases for one vertex of an induced prefix

If the bag stops being a candidate after deleting a vertex outside it,
the lost link gives a representation using one separator from each
prefix. The old separator is needed only through its union with the
new one. Both sizes are strictly smaller than the bag.
-/

namespace HasseJump.Frontier.Detour
open Finset

variable {n : ℕ} {G : Fin n → Fin n → Bool} {U B : Area n} {v : Fin n}

/-- Each old row has just one possible continuation. -/
def heir (G : Fin n → Fin n → Bool) (U : Area n) (v : Fin n) (B : Area n) :=
  if ∀ x ∈ B, linkBit G (U \ B) v x = true then insert v B else B

theorem heir_add (hit : ∀ x ∈ B, Link G (U \ B) v x) : heir G U v B = insert v B := by
  unfold heir
  exact if_pos fun x hx => linkBit_iff.mpr (hit x hx)

theorem heir_keep (miss : ¬ ∀ x ∈ B, Link G (U \ B) v x) : heir G U v B = B := by
  unfold heir
  exact if_neg fun hit => miss fun x hx => linkBit_iff.mp (hit x hx)

/-- If v belongs to the new bag then all old links survive. Only
the condition on full components can fail in the preceding graph. -/
theorem Candidate.inside (fresh : v ∉ U)
    (c : Candidate G (insert v U) B) (mv : v ∈ B) :
    (Candidate G U (B.erase v) ∧ heir G U v (B.erase v) = B) ∨
      Minimal G (insert v U) (B.erase v) := by
  classical
  let A := B.erase v
  have sub : A ⊆ U := by
    intro x hx
    obtain ⟨diff,m⟩ := mem_erase.mp hx
    exact (mem_insert.mp (c.sub m)).resolve_left diff
  have eq : insert v U \ B = U \ A := by
    ext x
    simp only [A,mem_sdiff,mem_insert,mem_erase]
    by_cases e : x = v
    · subst x
      simp [mv,fresh]
    simp [e]
  have hit : ∀ x ∈ A, Link G (U \ A) v x := by
    intro x hx
    rw [← eq]
    obtain ⟨diff,m⟩ := mem_erase.mp hx
    exact c.pair v mv x m (Ne.symm diff)
  by_cases shy : ∀ x ∈ U \ A, ¬ ∀ y ∈ A, Link G (U \ A) x y
  · refine .inl ⟨⟨sub,?_,shy⟩,(heir_add hit).trans (insert_erase mv)⟩
    intro x hx y hy ne
    change Link G (U \ A) x y
    rw [← eq]
    exact c.pair x (mem_of_mem_erase hx) y (mem_of_mem_erase hy) ne
  push Not at shy
  obtain ⟨a,ma,full⟩ := shy
  have inc : U \ A ⊆ insert v U \ A := by
    intro x hx
    exact mem_sdiff.mpr ⟨mem_insert_of_mem (mem_sdiff.mp hx).1,(mem_sdiff.mp hx).2⟩
  have ne : a ≠ v := fun e => fresh (e ▸ (mem_sdiff.mp ma).1)
  refine .inr ⟨fun _ m => mem_insert_of_mem (sub m),a,inc ma,
    v,mem_sdiff.mpr ⟨mem_insert_self _ _,notMem_erase _ _⟩,ne,?_,
    fun x hx => ⟨(full x hx).mono inc,(hit x hx).mono inc⟩⟩
  intro path
  have widen : insert v U \ A ⊆ insert v (U \ A) := by
    intro x hx
    obtain ⟨m,out⟩ := mem_sdiff.mp hx
    exact mem_insert.mpr ((mem_insert.mp m).imp_right fun y => mem_sdiff.mpr ⟨y,out⟩)
  have av : Link G (U \ A) a v := (path.mono widen).insert_cases.elim id And.left
  refine c.shy a (eq.symm ▸ ma) ?_
  intro y my
  rw [eq]
  by_cases same : y = v
  · exact same.symm ▸ av
  exact full y (mem_erase.mpr ⟨same,my⟩)

/-- A lost link x,y must traverse v. Every bag vertex outside the
new shore still links to both x and y without v. -/
theorem Candidate.outside (sym : ∀ x y, G x y = G y x)
    (c : Candidate G (insert v U) B) (out : v ∉ B) :
    (Candidate G U B ∧ heir G U v B = B) ∨
      ∃ S : Area n, S ⊂ B ∧ ∃ T : Area n, T ⊂ B ∧
        Minimal G (insert v U) S ∧ Minimal G U T ∧ S ∪ T = B := by
  classical
  have sub : B ⊆ U := by
    intro x hx
    exact (mem_insert.mp (c.sub hx)).resolve_left fun e => out (e ▸ hx)
  have eq : insert v U \ B = insert v (U \ B) := by
    ext x
    by_cases e : x = v
    · subst x
      simp [out]
    simp [e]
  have inc : U \ B ⊆ insert v U \ B := by rw [eq]; exact subset_insert _ _
  have mv : v ∈ insert v U \ B := mem_sdiff.mpr ⟨mem_insert_self _ _,out⟩
  by_cases pairs : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → Link G (U \ B) x y
  · refine .inl ⟨⟨sub,pairs,?_⟩,heir_keep fun h => c.shy v mv fun x hx => (h x hx).mono inc⟩
    exact fun a ma h => c.shy a (inc ma) fun x hx => (h x hx).mono inc
  push Not at pairs
  obtain ⟨x,mx,y,my,ne,miss⟩ := pairs
  let S := shore G (insert v U) B v
  let F := (B.erase x).erase y
  have small : F ⊂ B :=
    ⟨(erase_subset _ _).trans (erase_subset _ _),
      fun h => (mem_erase.mp (mem_of_mem_erase (h mx))).1 rfl⟩
  have rest : U \ F ⊆ insert x (insert y (U \ B)) := by
    intro a ma
    obtain ⟨ua,na⟩ := mem_sdiff.mp ma
    by_cases ex : a = x
    · exact mem_insert.mpr (.inl ex)
    by_cases ey : a = y
    · exact mem_insert_of_mem (mem_insert.mpr (.inl ey))
    exact mem_insert_of_mem (mem_insert_of_mem (mem_sdiff.mpr
      ⟨ua,fun h => na (mem_erase.mpr ⟨ey,mem_erase.mpr ⟨ex,h⟩⟩)⟩))
  have blocked : ¬ Link G (U \ F) x y := by
    intro p
    have q : Link G (insert y (U \ B)) x y := (p.mono rest).insert_cases.elim id And.right
    exact miss (q.insert_cases.elim id And.left)
  have ax : x ∈ U \ F := mem_sdiff.mpr ⟨sub mx,
    fun p => (mem_erase.mp (mem_of_mem_erase p)).1 rfl⟩
  have ay : y ∈ U \ F := mem_sdiff.mpr ⟨sub my,notMem_erase _ _⟩
  obtain ⟨T,tf,minT,no⟩ := shrink sym (small.1.trans sub) ax ay ne blocked
  have tb : T ⊆ B := tf.trans small.1
  have old : U \ B ⊆ U \ T := by
    intro u hu
    exact mem_sdiff.mpr ⟨(mem_sdiff.mp hu).1,fun p => (mem_sdiff.mp hu).2 (tb p)⟩
  refine .inr ⟨S,c.proper mv,T,⟨tb,fun h => small.2 (h.trans tf)⟩,c.minimal mv,minT,
    Subset.antisymm (union_subset (c.proper mv).1 tb) ?_⟩
  intro z mz
  refine mem_union.mpr (or_iff_not_imp_left.mpr fun nz => ?_)
  have through := c.pair x mx y my ne
  rw [eq] at through
  obtain ⟨xv,vy⟩ := through.split miss
  have avoid : ¬ Link G (U \ B) v z := fun p => nz (mem_shore.mpr ⟨mz,p.mono inc⟩)
  have keep (a) (ma : a ∈ B) (va : Link G (U \ B) v a) : Link G (U \ B) a z := by
    have diff : a ≠ z := fun e => avoid (e ▸ va)
    have p := c.pair a ma z mz diff
    rw [eq] at p
    exact p.insert_cases.resolve_right fun q => avoid q.2
  by_contra outside
  exact no (((keep x mx (xv.flip sym)).mono old).trans
    (((keep y my vy).flip sym).mono old) (mem_sdiff.mpr ⟨sub mz,outside⟩))

end HasseJump.Frontier.Detour
