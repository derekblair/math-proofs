import MathProofs.Sheehan.EightCutCensus.Parallel.Pool

/-!
# Applying the odd completion obstruction to a batch

The four representatives are checked for pairwise separation. For each
of their three splits we can use a two-cover on either block. A split
with two supported singletons on one side already contradicts oddness.
-/

namespace Sheehan.EightCutCensus.Parallel

open Finset Multigraph EightCutParity EightCutShort EightCutCert

def solo (n : Nat) (p : Ports) (M : PerfMatch 8) (a : Fin 8) :=
  if P_canon8.mate a = M.mate a then 0 else
    someBit (List.range n) fun x => p a x &&&
      someBit ((List.range n).filter (rim n x)) (p (M.mate a))

def obstruction (n o : Nat) (p : Ports) (pool : List Witness)
    (M : PerfMatch 8) (a b c d : Fin 8) :=
  let f := found o pool M
  let s := solo n p M
  let z := fun a b c d => f a b ||| f c d
  let singles := fun a b c d => (s a &&& s b) ||| (s c &&& s d)
  let x := z a b c d
  let y := z a c b d
  let w := z a d b c
  if separate M a b && separate M a c && separate M a d &&
      separate M b c && separate M b d && separate M c d then
    (x &&& y &&& w) ||| (x &&& singles a b c d) |||
      (y &&& singles a c b d) ||| (w &&& singles a d b c)
  else 0

def blocked (n o : Nat) (p : Ports) (pool : List Witness)
    (M : PerfMatch 8) :=
  match (List.finRange 8).filter (fun a => decide (a < M.mate a)) with
  | [a,b,c,d] => obstruction n o p pool M a b c d
  | _ => 0

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {s : Shore V E} {n o i : Nat} {A : Edge → Nat} {v : Nat → V} {σ : Relabelling}
  {p : Ports} {q : Fin 8 → Nat} {pool : List Witness} {M : PerfMatch 8}
  {a b c d : Fin 8}

lemma Aligned.single (z : Aligned s n o i A p v q σ pool)
    (h : Reads i (solo n p M a)) :
    s.m.sY (M.permute σ) (pair σ M a) = false := by
  unfold solo at h
  split at h
  · exact (reads_zero h).elim
  rename_i hne
  simp only [reads_some, reads_and, List.mem_range, List.mem_filter] at h
  obtain ⟨x,hx,h₁,y,⟨hy,hr⟩,h₂⟩ := h
  have hs : P_canon8.mate (σ a) = σ (P_canon8.mate a) := by
    have hh := congrArg (fun N : PerfMatch 8 => N.mate (σ a)) z.perm
    simpa only [PerfMatch.permute, Equiv.symm_apply_apply] using hh.symm
  have hn : P_canon8.mate (σ a) ≠ σ (M.mate a) := hs ▸ σ.injective.ne hne
  have ha : (s.G.toSimpleGraph s.Sᶜ).Adj (s.p (σ a)) (s.p (σ (M.mate a))) := by
    rw [z.link,z.link,(z.loc _ _ hx).mp h₁,(z.loc _ _ hy).mp h₂]
    exact z.frame.blue hx hy hr
  have hsup := s.singles _ _ (singleton_of_blue s.blue s.red
    (σ.injective.ne (M.ne_self a).symm) hn ha)
  cases he : s.m.sY (M.permute σ) (pair σ M a)
  · rfl
  · exact (disjoint_left.mp s.m.hsup_disj hsup (s.m.hsY_imp _ _ he)).elim

lemma Aligned.zero (z : Aligned s n o i A p v q σ pool)
    (hab : separate M a b = true) (hac : separate M a c = true) (had : separate M a d = true)
    (hbc : separate M b c = true) (hbd : separate M b d = true) (hcd : separate M c d = true)
    (h : Reads i (found o pool M a b) ∨ Reads i (found o pool M c d)) :
    s.m.yY (M.permute σ) (pair σ M a) (pair σ M b) = false ∧
    s.m.yY (M.permute σ) (pair σ M c) (pair σ M d) = false := by
  have he := s.m.hyY_compl _ (pair_mem σ M a) (pair_mem σ M b) (pair_mem σ M c) (pair_mem σ M d)
    (separate_ne σ hab) (separate_ne σ hac) (separate_ne σ had) (separate_ne σ hbc)
    (separate_ne σ hbd) (separate_ne σ hcd)
  exact h.elim (fun h₁ => ⟨z.doubled hab h₁,he.symm.trans (z.doubled hab h₁)⟩)
    fun h₂ => ⟨he.trans (z.doubled hcd h₂),z.doubled hcd h₂⟩

lemma Aligned.gap (z : Aligned s n o i A p v q σ pool) (ho : oddY s.m (M.permute σ) = true)
    (hab : separate M a b = true)
    (h : s.m.yY (M.permute σ) (pair σ M a) (pair σ M b) = false)
    (hs : Reads i (solo n p M a) ∧ Reads i (solo n p M b)) : False := by
  have hp := s.m.hsplitY_pair _ (pair_mem σ M a) (pair_mem σ M b) (separate_ne σ hab)
  unfold oddY at ho
  rw [ho,z.single hs.1,z.single hs.2,h] at hp
  contradiction

lemma Aligned.block (z : Aligned s n o i A p v q σ pool) (ho : oddY s.m (M.permute σ) = true)
    (h : Reads i (blocked n o p pool M)) : False := by
  unfold blocked at h
  split at h
  · rename_i a b c d _
    unfold obstruction at h
    dsimp only at h
    split at h
    · rename_i hs
      simp only [Bool.and_eq_true] at hs
      obtain ⟨⟨⟨⟨⟨hab,hac⟩,had⟩,hbc⟩,hbd⟩,hcd⟩ := hs
      have x := z.zero (pool := pool) hab hac had hbc hbd hcd
      have y := z.zero (pool := pool) hac hab had (separate_symm hbc) hcd hbd
      have w := z.zero (pool := pool) had hab hac (separate_symm hbd) (separate_symm hcd) hbc
      simp only [reads_and,reads_or] at h
      rcases h with ((⟨⟨h₁,h₂⟩,h₃⟩ | ⟨hx,hx'⟩) | ⟨hy,hy'⟩) | ⟨hw,hw'⟩
      · exact three_splits s.m ho (pair_mem σ M a) (pair_mem σ M b) (pair_mem σ M c) (pair_mem σ M d)
          (separate_ne σ hab) (separate_ne σ hac) (separate_ne σ had) (separate_ne σ hbc)
          (separate_ne σ hbd) (separate_ne σ hcd) (x h₁).1 (y h₂).1 (w h₃).1
      · exact hx'.elim (z.gap ho hab (x hx).1) (z.gap ho hcd (x hx).2)
      · exact hy'.elim (z.gap ho hac (y hy).1) (z.gap ho hbd (y hy).2)
      · exact hw'.elim (z.gap ho had (w hw).1) (z.gap ho hbc (w hw).2)
    · exact reads_zero h
  · exact reads_zero h

def positions (o : Nat) (r : Fin 8 → Word) : Ports := fun j => isDigit 4 o (r j)

def refuted (n o : Nat) (A : Edge → Nat) (r : Fin 8 → Word) (pool : List Witness) :=
  let p := positions o r
  cover n o (keys n) A p P_canon8 &&&
    (someBit (List.finRange 5) fun t => everyBit o (rows t) fun j =>
      blocked n o p pool (match105 j))

theorem refuted_sound (s : Shore V E) (hk : simple n (keys n) = true)
    (he : simple n (edges n) = true) (ho : Reads i o) {r : Fin 8 → Word}
    (hpool : Confirmed i n o A (positions o r) pool)
    (h : Reads i (refuted n o A r pool)) : Excludes s n (select i (keys n) A) := by
  intro v hv ht
  let q := fun j => digit 4 i (r j)
  obtain ⟨hc,hb⟩ := reads_and.mp h
  have hp : Locates i n (positions o r) q := by
    intro j x _
    refine ⟨digit_spec ho,fun hx => ?_⟩
    have hmem := (reads_every ho).mp (reads_and.mp hc).1 j (List.mem_finRange _)
    obtain ⟨y,_,hy⟩ := reads_some.mp hmem
    have hxy := hx.symm.trans (digit_spec ho (reads_and.mp hy).1)
    exact hxy.symm ▸ (reads_and.mp hy).1
  obtain ⟨hcov,hq⟩ := cover_sound (m := 4) hv s.inj ht hk ho hp hc
  obtain ⟨σ,hq',hσ⟩ := align s.red hcov
  have z : Aligned s n o i A (positions o r) v q σ pool := ⟨hpool,ho,he,hv,ht,hp,hq,hq',hσ⟩
  obtain ⟨t,_,ht'⟩ := reads_some.mp hb
  obtain ⟨j,hj,hodd⟩ := odd_row s.m σ hσ t
  exact z.block hodd ((reads_every ho).mp ht' j hj)

end Sheehan.EightCutCensus.Parallel
