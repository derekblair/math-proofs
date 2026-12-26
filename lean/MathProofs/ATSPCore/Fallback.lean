import MathProofs.ATSPCore.Evaluation

/-! A one-path instance of the same packed recursion solves arbitrary
small cores. Fix an anchor and guess its predecessor to price the last arc. -/
noncomputable section
namespace ATSPCore.Fallback
open Finset Equiv Word
open scoped Classical
variable {V : Type} [Fintype V] (w : V → V → ℤ) (a b : V)

def direct : Network V Unit :=
  ⟨fun _ _ => True,w,fun _ _ => False,fun _ _ => False,fun _ _ => 0,fun _ _ => 0⟩

def cut : Parts V := ⟨{b},{a}⟩

omit [Fintype V] in
lemma exits (h : b ≠ a) : (cut a b).exits = {a} := by
  ext x
  simp only [Parts.exits,cut,mem_sdiff,mem_singleton]
  grind

lemma from_tour {σ : Perm V} (ht : Tour σ) (he : σ b = a) :
    Cover (direct w) (cut a b) ∅ σ := by
  let P := cut a b
  have cross (x : V) : σ x ∈ P.letters ↔ x ∈ P.rows := by
    simp [P,cut,mem_letters,mem_rows,← he]
  refine ⟨⟨fun x => (cross x).mpr,fun _ _ _ _ e => σ.injective e,?_⟩,
    fun _ _ => trivial,?_,by simp⟩
  · intro y hy
    obtain ⟨x,rfl⟩ := σ.surjective y
    exact ⟨x,(cross x).mp hy,rfl⟩
  intro x hx
  obtain ⟨k,rfl⟩ := tour_iff_reaches.mp ht b x
  induction k with
  | zero => exact (mem_rows.mp hx (mem_singleton_self b)).elim
  | succ k ih =>
    rw [Function.iterate_succ_apply'] at hx ⊢
    by_cases hb : (σ^[k]) b = b
    · rw [hb,he] at hx ⊢
      exact ⟨a,mem_sdiff.mpr ⟨mem_singleton_self _,mem_rows.mp hx⟩,.nil⟩
    have hr : (σ^[k]) b ∈ P.rows := mem_rows.mpr (by simpa [P,cut] using hb)
    obtain ⟨e,hm,r⟩ := ih hr
    exact ⟨e,hm,.step r hr⟩

lemma close {g : V → V} (h : Cover (direct w) (cut a b) ∅ g) :
    ∃ σ : Perm V, Tour σ ∧ σ b = a ∧ ∀ x ∈ (cut a b).rows, σ x = g x := by
  let P := cut a b
  have single : Bij (fun _ => a) P.R P.U := by
    constructor <;> simp [P,cut]
  obtain ⟨σ,l,r⟩ := join_bijections single h.bij
  have eq : σ b = a := l b (mem_singleton_self _)
  refine ⟨σ,?_,eq,r⟩
  intro S hs
  have all (x : V) : x ∈ S ↔ b ∈ S := by
    by_cases e : x = b
    · rw [e]
    obtain ⟨y,hy,p⟩ := h.rooted x (mem_rows.mpr (by simpa [cut] using e))
    have ey : y = a := mem_singleton.mp (mem_sdiff.mp hy).1
    subst y
    clear e
    induction p with
    | nil => exact eq ▸ hs b
    | @step u _ hu ih => rw [← r u hu]; exact (hs u).trans ih
  by_cases hb : b ∈ S
  · exact .inr (eq_univ_of_forall fun x => (all x).mpr hb)
  exact .inl (eq_empty_iff_forall_notMem.mpr fun x hx => hb ((all x).mp hx))

lemma cost {σ : Perm V} {g : V → V} (e : σ b = a)
    (r : ∀ x ∈ (cut a b).rows, σ x = g x) :
    tourCost w σ = w b a + coverCost (direct w) (cut a b) g := by
  unfold tourCost coverCost
  rw [← sum_add_sum_compl (cut a b).R]
  have head : (∑ x ∈ (cut a b).R, w x (σ x)) = w b a := by simp [cut,e]
  rw [head]
  exact congrArg _ (sum_congr rfl (fun x hx => congrArg (w x) (r x hx)))

def path :=
  Stream.pathCost (direct w) (cut a b) ∅ (Nat.clog 2 (Fintype.card V))

lemma path_iff (d : ℤ) :
    Le (path w a b) d ↔ Routed (direct w) (cut a b) ∅ d := by
  let P := cut a b
  have e : Order P.exits P.exits.toList := ⟨nodup_toList _,by simp⟩
  rw [path,Stream.pathCost,Stream.word_eq]
  exact Packing.solve_iff (direct w) P ∅ e (by simp [Proper]) _
    ((card_le_univ _).trans (Nat.le_pow_clog (by decide) _)) d

def solve :=
  best (univ.erase a) fun v => combine (some (w v a)) (path w a v)

theorem optimum [Nontrivial V] : Minimum w (solve w a) := by
  apply minimum_of_thresholds
  intro z
  rw [solve,le_best]
  constructor
  · rintro ⟨v,_,p⟩
    obtain ⟨i,j,⟨c,eq,le⟩,hc,h⟩ := (le_combine ..).mp p
    obtain rfl := Option.some.inj eq
    obtain ⟨g,hg,lg⟩ := (path_iff ..).mp hc
    obtain ⟨σ,ht,he,hr⟩ := close w a v hg
    exact ⟨σ,ht,(cost w a v he hr).trans_le ((add_le_add le lg).trans h)⟩
  rintro ⟨σ,ht,le⟩
  obtain ⟨v,he⟩ := σ.surjective a
  have ne : v ≠ a := he ▸ (ht.no_loop v).symm
  refine ⟨v,mem_erase.mpr ⟨ne,mem_univ _⟩,(le_combine ..).mpr
    ⟨w v a,coverCost (direct w) (cut a v) σ,⟨_,rfl,le_rfl⟩,?_,?_⟩⟩
  · exact (path_iff ..).mpr ⟨σ,from_tour w a v ht he,le_rfl⟩
  exact (cost w a v (g := σ) he (by intros; rfl)).symm.trans_le le

end ATSPCore.Fallback
