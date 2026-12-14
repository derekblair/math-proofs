import MathProofs.SparseEditRootedTraces.Results

/-! Relate the reachability formulation of the two witness promises to
simple cycles, without assuming a path or a choice of a witness as input. -/
namespace SparseEdit
open Finset
variable {V : Type*} [LinearOrder V]

/-- A simple path with initial vertex x. The list records each subsequent
vertex, including the last, so its length is the edge length. -/
inductive Path (G : Graph V) : V → List V → V → Prop where
  | here (x) : Path G x [] x
  | step {x y z l} (h : edge x y ∈ G) (fresh : x ∉ y :: l)
      (tail : Path G y l z) : Path G x (y :: l) z

theorem Path.suffix {G : Graph V} {x y z : V} {l : List V} (h : Path G x l z)
    (hy : y ∈ l) : ∃ t, Path G y t z ∧ t.length < l.length := by
  induction h with
  | here => contradiction
  | @step a b c t _ _ ht ih =>
    rcases List.mem_cons.mp hy with rfl | hm
    · exact ⟨t,ht,by simp⟩
    obtain ⟨u,hu,hl⟩ := ih hm
    exact ⟨u,hu,by simp; omega⟩

/-- Close the simple path by the specified edge. The explicit length
restriction rules out a loop or a re-use of the closing edge. -/
def Closes (A : Graph V) (s : ℕ) (e : Dart V) :=
  ∃ l, Path A e.1 l e.2 ∧ 2 ≤ l.length ∧ l.length + 1 ≤ s

def OnCycle (G : Graph V) (s : ℕ) (e : Dart V) :=
  e ∈ G ∧ Closes (G.erase e) s e

variable [Fintype V]

theorem path_iff_ball {G : Graph V} {x z : V} {k : ℕ} :
    z ∈ ball G k x ↔ ∃ l, Path G x l z ∧ l.length ≤ k := by
  constructor
  · induction k generalizing x with
    | zero =>
      simp only [ball,mem_singleton]
      rintro rfl
      exact ⟨[],.here _,le_rfl⟩
    | succ k ih =>
      intro h
      rw [ball,mem_insert,mem_biUnion] at h
      rcases h with rfl | ⟨y,hy,hz⟩
      · exact ⟨[],.here _,Nat.zero_le _⟩
      obtain ⟨l,hl,hk⟩ := ih hz
      by_cases hm : x ∈ y :: l
      · rcases List.mem_cons.mp hm with rfl | hm
        · exact ⟨_,hl,by omega⟩
        obtain ⟨t,ht,hu⟩ := hl.suffix hm
        exact ⟨t,ht,by omega⟩
      · exact ⟨_,.step (mem_adj.mp hy) hm hl, Nat.succ_le_succ hk⟩
  · rintro ⟨l,hl,hk⟩
    apply ball_mono hk
    clear hk
    induction hl with
    | here => exact center ..
    | step h _ _ ih => exact extend (mem_adj.mpr h) ih

theorem closes_iff {A : Graph V} {s : ℕ} {e : Dart V} (he : e.1 < e.2) (hn : e ∉ A) :
    Closes A s e ↔ e.2 ∈ ball A (s-1) e.1 := by
  rw [path_iff_ball]
  constructor
  · rintro ⟨l,h,_,hs⟩
    exact ⟨l,h,by omega⟩
  · rintro ⟨l,h,hl⟩
    have hlen : 2 ≤ l.length := by
      obtain ⟨x,y⟩ := e
      cases h with
      | here => exact (lt_irrefl _ he).elim
      | step ha _ ht =>
        cases ht with
        | here => rw [canonical he] at ha; contradiction
        | step => simp
    exact ⟨l,h,hlen,by omega⟩

theorem cycle_iff {G : Graph V} {s : ℕ} {e : Dart V} (hg : Simple G) :
    OnCycle G s e ↔ e ∈ short G s := by
  rw [short_iff,OnCycle]
  exact and_congr_right fun he => closes_iff (hg e he) (notMem_erase _ _)

theorem high_iff {B : Graph V} {s : ℕ} (hb : Simple B) :
    High B s ↔ ∀ e, ¬OnCycle B s e := by
  simp only [High, cycle_iff hb, short_iff, not_and]

theorem independent_iff {G B : Graph V} {s : ℕ} (hg : Simple G) :
    Independent G B s ↔ ∀ e ∈ G \ B, Closes (G ∩ B) s e := by
  unfold Independent
  apply forall_congr'
  intro e
  apply forall_congr'
  intro he
  exact (closes_iff (hg e (mem_sdiff.mp he).1)
    (fun h => (mem_sdiff.mp he).2 (mem_inter.mp h).2)).symm

end SparseEdit
