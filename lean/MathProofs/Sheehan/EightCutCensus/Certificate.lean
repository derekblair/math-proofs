import MathProofs.Sheehan.EightCutCensus.Literal
import MathProofs.Sheehan.EightCutCensus.Closure

/-!
# Checking a short-shore certificate

A witness for a zero split may use either complementary block. An odd
completion is ruled out by two supported singletons on one such split
or by three zero splits. No matching restriction is built into the input.
-/

namespace Sheehan.EightCutCensus

open Finset Multigraph EightCutParity EightCutCert FourCut
open scoped Classical

open EightCutShort (Shore)

structure Split where
  other : Bool
  paths : List (Leg 4)

inductive Reason where
  | single (ab : Split)
  | triple (ab ac ad : Split)
  | explicitPaths (ab : Split) (left right : Partition)

structure Row where
  a : Fin 8
  b : Fin 8
  c : Fin 8
  d : Fin 8
  why : Reason

structure Proof where
  p : Fin 8 → Nat
  red : List (Leg 8)
  template : Fin 5
  blocked : List (Fin 105 × Row)

def splitTest (n : Nat) (F : List Edge) (p : Fin 8 → Nat) (M : PerfMatch 8)
    (a b c d : Fin 8) (u : Split) : Bool :=
  if u.other then two n F (p ∘ slots M c d) u.paths
  else two n F (p ∘ slots M a b) u.paths

def singleTest (n : Nat) (p : Fin 8 → Nat) (M : PerfMatch 8) (a : Fin 8) : Bool :=
  P_canon8.mate a != M.mate a && rim n (p a) (p (M.mate a))

def rowTest (n : Nat) (F : List Edge) (p : Fin 8 → Nat) (M : PerfMatch 8) (r : Row) : Bool :=
  let ⟨a,b,c,d,w⟩ := r
  separate M a b && separate M a c && separate M a d &&
    separate M b c && separate M b d && separate M c d &&
    match w with
    | .single u => singleTest n p M a && singleTest n p M b && splitTest n F p M a b c d u
    | .explicitPaths u l r => partitionTest n F p a (M.mate a) l &&
        partitionTest n F p b (M.mate b) r && splitTest n F p M a b c d u
    | .triple u v w => splitTest n F p M a b c d u && splitTest n F p M a c b d v &&
      splitTest n F p M a d b c w

def verify (n : Nat) (F : List Edge) (cert : Proof) : Bool :=
  simple n F && walks n F cert.p P_canon8 cert.red &&
    (rows cert.template).all fun j =>
      cert.blocked.any fun w => w.1 == j && rowTest n F cert.p (match105 j) w.2

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

def Excludes (s : Shore V E) (n : Nat) (F : List Edge) : Prop :=
  ∀ v, Frame s.G s.S n v → Represents s.G s.S v F → False

private structure Situated (s : Shore V E) (n : Nat) (F : List Edge)
    (v : Nat → V) (p : Fin 8 → Nat) (σ : Relabelling) : Prop where
  frame : Frame s.G s.S n v
  rep : Represents s.G s.S v F
  bound : ∀ i, p i < n
  link : ∀ i, s.p (σ i) = v (p i)
  perm : P_canon8.permute σ = P_canon8

variable {s : Shore V E} {n : Nat} {F : List Edge} {v : Nat → V}
  {p : Fin 8 → Nat} {σ : Relabelling} {M : PerfMatch 8}

private lemma Situated.explicitSingle (z : Situated s n F v p σ) {a b : Fin 8} {w : Partition}
    (h : partitionTest n F p a b w = true) (M : PerfMatch 8) :
    s.m.sY M s(σ a,σ b) = false := by
  have hsup := s.singles _ _ (partition_sound z.frame z.rep z.link h)
  cases he : s.m.sY M s(σ a,σ b)
  · rfl
  · exact (disjoint_left.mp s.m.hsup_disj hsup (s.m.hsY_imp _ _ he)).elim

private lemma Situated.single (z : Situated s n F v p σ) {a : Fin 8}
    (h : singleTest n p M a = true) : s.m.sY (M.permute σ) (pair σ M a) = false := by
  simp only [singleTest, Bool.and_eq_true, bne_iff_ne] at h
  have hs : P_canon8.mate (σ a) = σ (P_canon8.mate a) := by
    have hh := congrArg (fun N : PerfMatch 8 => N.mate (σ a)) z.perm
    simpa only [PerfMatch.permute, Equiv.symm_apply_apply] using hh.symm
  have hn : P_canon8.mate (σ a) ≠ σ (M.mate a) := hs ▸ σ.injective.ne h.1
  have ha : (s.G.toSimpleGraph s.Sᶜ).Adj (s.p (σ a)) (s.p (σ (M.mate a))) := by
    rw [z.link,z.link]
    exact z.frame.blue (z.bound _) (z.bound _) h.2
  have hsup := s.singles _ _ (EightCutShort.singleton_of_blue s.blue s.red
    (σ.injective.ne (M.ne_self a).symm) hn ha)
  cases he : s.m.sY (M.permute σ) (pair σ M a)
  · rfl
  · exact (disjoint_left.mp s.m.hsup_disj hsup (s.m.hsY_imp _ _ he)).elim

private lemma Situated.doubled (z : Situated s n F v p σ) {a b : Fin 8}
    (hd : separate M a b = true) {W : List (Leg 4)}
    (h : two n F (p ∘ slots M a b) W = true) :
    s.m.yY (M.permute σ) (pair σ M a) (pair σ M b) = false := by
  apply split_zero s.m σ M a b hd
  intro ι hι
  apply s.doubles
  have heq : s.p ∘ ι = v ∘ (p ∘ slots M a b) := by
    funext i
    simp only [Function.comp_apply, hι, z.link]
  obtain ⟨T,hT⟩ := two_sound z.frame s.inj z.rep h
  exact ⟨T, by rw [heq]; exact hT⟩

private lemma Situated.split (z : Situated s n F v p σ) {a b c d : Fin 8}
    (hab : separate M a b = true) (hac : separate M a c = true) (had : separate M a d = true)
    (hbc : separate M b c = true) (hbd : separate M b d = true) (hcd : separate M c d = true)
    {u : Split} (h : splitTest n F p M a b c d u = true) :
    s.m.yY (M.permute σ) (pair σ M a) (pair σ M b) = false := by
  unfold splitTest at h
  split at h
  · rw [s.m.hyY_compl _ (pair_mem σ M a) (pair_mem σ M b) (pair_mem σ M c) (pair_mem σ M d)
      (separate_ne σ hab) (separate_ne σ hac) (separate_ne σ had) (separate_ne σ hbc)
      (separate_ne σ hbd) (separate_ne σ hcd)]
    exact z.doubled hcd h
  · exact z.doubled hab h

lemma separate_symm {a b : Fin 8} (hab : separate M a b = true) : separate M b a = true := by
  simp only [separate, Bool.and_eq_true, bne_iff_ne] at *
  exact ⟨hab.1.symm, fun h => hab.2 (by rw [h,M.invol])⟩

private lemma Situated.block (z : Situated s n F v p σ) (ho : oddY s.m (M.permute σ) = true)
    {r : Row} (h : rowTest n F p M r = true) : False := by
  obtain ⟨a,b,c,d,w⟩ := r
  simp only [rowTest, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hab,hac⟩,had⟩,hbc⟩,hbd⟩,hcd⟩,hw⟩ := h
  cases w with
  | single u =>
    simp only [Bool.and_eq_true] at hw
    have hp := s.m.hsplitY_pair _ (pair_mem σ M a) (pair_mem σ M b) (separate_ne σ hab)
    unfold oddY at ho
    rw [ho,z.single hw.1.1,z.single hw.1.2,z.split hab hac had hbc hbd hcd hw.2] at hp
    contradiction
  | explicitPaths u l r =>
    simp only [Bool.and_eq_true] at hw
    have hp := s.m.hsplitY_pair _ (pair_mem σ M a) (pair_mem σ M b) (separate_ne σ hab)
    have h1 : s.m.sY (M.permute σ) (pair σ M a) = false := z.explicitSingle hw.1.1 _
    have h2 : s.m.sY (M.permute σ) (pair σ M b) = false := z.explicitSingle hw.1.2 _
    unfold oddY at ho
    rw [ho,h1,h2,z.split hab hac had hbc hbd hcd hw.2] at hp
    contradiction
  | triple u u' u'' =>
    simp only [Bool.and_eq_true] at hw
    exact three_splits s.m ho (pair_mem σ M a) (pair_mem σ M b) (pair_mem σ M c) (pair_mem σ M d)
      (separate_ne σ hab) (separate_ne σ hac) (separate_ne σ had) (separate_ne σ hbc)
      (separate_ne σ hbd) (separate_ne σ hcd)
      (z.split hab hac had hbc hbd hcd hw.1.1)
      (z.split hac hab had (separate_symm hbc) hcd hbd hw.1.2)
      (z.split had hab hac (separate_symm hbd) (separate_symm hcd) hbc hw.2)

/-- A certificate rules out every placement of this chord list on the blue cycle. -/
theorem verify_sound (s : Shore V E) {cert : Proof} (h : verify n F cert = true) :
    Excludes s n F := by
  intro v hv hF
  simp only [verify, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, beq_iff_eq] at h
  obtain ⟨⟨hf,hw⟩,ha⟩ := h
  obtain ⟨σ,heq,hσ⟩ := align s.red (hv.cover s.inj hF hf hw)
  have hb (i) : cert.p i < n := by
    unfold walks at hw
    exact (of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hw).1).2 i).1
  have z : Situated s n F v cert.p σ := ⟨hv,hF,hb,heq,hσ⟩
  obtain ⟨j,hj,hodd⟩ := odd_row s.m σ hσ cert.template
  obtain ⟨w,_,_,hr⟩ := ha j hj
  exact z.block hodd hr

end Sheehan.EightCutCensus
