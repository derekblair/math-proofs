import MathProofs.Sheehan.EightCutCensus.Symmetry
import MathProofs.Sheehan.EightCutCensus.Certificate

/-!
# An exhaustive search over polygon diagonals

At a branch we must check both decisions about the next chord. Leaves
supply an obstruction, a degree or component violation, an impossible
remaining length, or an improving symmetry. The proof below is independent
of the procedure that found the tree.
-/

namespace Sheehan.EightCutCensus

open EightCutShort (Shore)

open Finset Multigraph EightCutParity
open scoped Classical

/-- No port is available in a nonempty closed set of saturated vertices. -/
def sealedOff (n : Nat) (F : List Edge) (A : List Nat) : Bool :=
  !A.isEmpty && A.all (fun x => decide (x < n ∧ 2 ≤ degree F x)) &&
    F.all (fun e => A.contains e.1 == A.contains e.2)

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {n : Nat} {F : List Edge}

lemma sealed_sound (s : Shore V E) (hf : simple n F = true)
    {A : List Nat} (h : sealedOff n F A = true) : Excludes s n F := by
  intro v hv hF
  simp only [sealedOff, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    beq_iff_eq, Bool.not_eq_true'] at h
  have step {x y : V} (had : (s.G.toSimpleGraph s.S).Adj x y) (hx : x ∈ A.map v) :
      y ∈ A.map v := by
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    obtain ⟨e,he,hxy⟩ := had
    obtain ⟨⟨a,b⟩,hab,ht⟩ := hF.exists_edge he
    have hem : a ∈ A ↔ b ∈ A := by
      simp only [← List.contains_iff_mem, h.2 (a,b) hab]
    obtain ⟨hlt,hb⟩ := of_decide_eq_true (List.all_eq_true.mp (Bool.and_eq_true_iff.mp hf).1 _ hab)
    have hi' := (h.1.2 i hi).1
    rcases Sym2.eq_iff.mp (ht.trans hxy) with ⟨ha,he⟩ | ⟨he,ha⟩
    · have eq : a = i := hv.inj (hlt.trans hb) hi' ha
      exact List.mem_map.mpr ⟨b,hem.mp (eq.symm ▸ hi),he⟩
    · have eq : b = i := hv.inj hb hi' ha
      exact List.mem_map.mpr ⟨a,hem.mpr (eq.symm ▸ hi),he⟩
  have closed {x y : V} (w : (s.G.toSimpleGraph s.S).Walk x y) (hx : x ∈ A.map v) :
      y ∈ A.map v := by
    induction w with
    | nil => exact hx
    | cons had _ ih => exact ih (step had hx)
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil A (by have := h.1.1; rintro rfl; contradiction)
  obtain ⟨i,⟨w⟩⟩ := s.red.2.2 (v x)
  obtain ⟨y,hy,he⟩ := List.mem_map.mp (closed w (List.mem_map_of_mem hx))
  have hp : 0 < portMult s.p (v y) :=
    card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,he.symm⟩⟩
  obtain ⟨hy',hd⟩ := h.1.2 _ hy
  have deg := s.red.1 (v y)
  rw [hv.degree_eq s.inj hF hf hy'] at deg
  omega

inductive Search where
  | fork (take skip : Search)
  | short
  | improve (k : Nat)
  | excess (x : Nat)
  | closed (A : List Nat)
  | finish (cert : Proof)

def check (n : Nat) : Search → List Edge → List Edge → Nat → Bool
  | .fork yes no, A, e :: B, m+1 =>
    check n yes (A ++ [e]) B m && check n no A B (m+1)
  | .fork _ _, _, _, _ => false
  | .short, _, B, m => decide (B.length < m)
  | .improve k, A, B, m => decide (k < 2*n ∧
      score n A + (if m = 0 then 0 else score n B) < score n (A.map (turnEdge n k)))
  | .excess x, A, _, _ => decide (x < n ∧ 2 < degree A x)
  | .closed D, A, _, m => m == 0 && sealedOff n A D
  | .finish w, A, _, m => m == 0 && verify n A w

/-- The search state records the accepted prefix, the remaining candidates,
and the exact number of chords still to be chosen. -/
def Safe (s : Shore V E) (n : Nat) (A B : List Edge) (m : Nat) : Prop :=
  ∀ D, D.Sublist B → D.length = m → simple n (A ++ D) = true →
    (∀ k < 2*n, score n ((A ++ D).map (turnEdge n k)) ≤ score n (A ++ D)) →
    Excludes s n (A ++ D)

variable {s : Shore V E} {A B : List Edge} {m : Nat}

theorem join {e : Edge}
    (yes : Safe s n (A ++ [e]) B m) (no : Safe s n A B (m+1)) :
    Safe s n A (e :: B) (m+1) := by
  intro D hD hd
  rcases List.sublist_cons_iff.mp hD with h | ⟨R,rfl,hr⟩
  · exact no D h hd
  · simpa only [List.append_assoc, List.singleton_append] using
      yes R hr (Nat.succ.inj hd)

theorem check_sound (s : Shore V E) {tree : Search} (h : check n tree A B m = true) :
    Safe s n A B m := by
  induction tree generalizing A B m with
  | fork yes no ih1 ih2 =>
    cases B <;> cases m <;> simp only [check, Bool.false_eq_true, Bool.and_eq_true] at h
    exact join (ih1 h.1) (ih2 h.2)
  | short =>
    intro D hD hd
    simp only [check,decide_eq_true_eq] at h
    have := hD.length_le
    omega
  | improve k =>
    intro D hD hd _ hmax
    simp only [check,decide_eq_true_eq] at h
    have hle := hmax k h.1
    rw [List.map_append,score_append,score_append] at hle
    have hb : score n D ≤ if m = 0 then 0 else score n B := by
      split
      · have hnil : D = [] := List.length_eq_zero_iff.mp (by omega)
        rw [hnil]
        exact le_rfl
      · exact score_le _ hD
    omega
  | excess x =>
    intro D _ _ hf _ v hv ht
    simp only [check,decide_eq_true_eq] at h
    have hdeg := s.red.1 (v x)
    rw [hv.degree_eq s.inj ht hf h.1] at hdeg
    have hle : degree A x ≤ degree (A ++ D) x := by
      simp [degree,List.countP_append]
    omega
  | closed U =>
    intro D _ hd hf _
    simp only [check,Bool.and_eq_true,beq_iff_eq] at h
    have hnil : D = [] := List.length_eq_zero_iff.mp (hd.trans h.1)
    subst D
    rw [List.append_nil] at hf ⊢
    exact sealed_sound s hf h.2
  | finish w =>
    intro D _ hd _ _
    simp only [check,Bool.and_eq_true,beq_iff_eq] at h
    have hnil : D = [] := List.length_eq_zero_iff.mp (hd.trans h.1)
    subst D
    rw [List.append_nil]
    exact verify_sound s h.2

theorem exhaustive (s : Shore V E) (hn : Fintype.card V = n) (hr : rotations n = true)
    (h : Safe s n [] (chords n) (n-4)) : False := by
  have hs := EightCutShort.cover_order s.red
  obtain ⟨v,F,hv,ht,hf,hsub,hlen,hmax⟩ := maximal_frame s.inj s.blue hn (hs.trans hn) hr
  exact h F hsub hlen hf hmax v hv ht

end Sheehan.EightCutCensus
