import MathProofs.PolyspacePoset.PairScore

/-! Relabel a full permutation by a transposition. Only the two
selected positions change. -/
namespace PolyspacePoset.Volume
open Finset
variable {α : Type} [DecidableEq α] {P H : Finset α} {a b x y z t : α} {v w : List α}

def exchangeAt (a b : α) (v : List α) := v.map (Equiv.swap a b)

theorem twice (a b : α) (v : List α) : exchangeAt a b (exchangeAt a b v) = v := by
  simp [exchangeAt,List.map_map,Function.comp_def]

theorem label_index (a b : α) (v : List α) (x : α) :
    (exchangeAt a b v).idxOf x = v.idxOf (Equiv.swap a b x) := by
  induction v with
  | nil => rfl
  | cons y v ih =>
    have e : Equiv.swap a b y = x ↔ y = Equiv.swap a b x := (Equiv.swap a b).eq_symm_apply.symm
    simp only [exchangeAt,List.map_cons,List.idxOf_cons,beq_iff_eq,e]
    rw [← show exchangeAt a b v = v.map (Equiv.swap a b) from rfl,ih]

theorem transposition (ha : a ∈ P) (hb : b ∈ P) (hv : v ∈ arrangements P) :
    exchangeAt a b v ∈ arrangements P := by
  obtain ⟨n,e⟩ := mem_arrangements.mp hv
  refine mem_arrangements.mpr ⟨n.map (Equiv.swap a b).injective,?_⟩
  have mem (x) (h : x ∈ P) : Equiv.swap a b x ∈ P := by
    rw [Equiv.swap_apply_def]; split_ifs <;> assumption
  ext x
  rw [List.mem_toFinset,exchangeAt,List.mem_map]
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact mem _ (e ▸ List.mem_toFinset.mpr hy)
  · intro h
    exact ⟨_,List.mem_toFinset.mp (e.symm ▸ mem x h),by simp⟩

theorem swap_sum (ha : a ∈ P) (hb : b ∈ P) (f : List α → ℚ) :
    ∑ v ∈ arrangements P, f (exchangeAt a b v) = ∑ v ∈ arrangements P, f v := by
  exact sum_bij (fun v _ => exchangeAt a b v) (fun _ h => transposition ha hb h)
    (fun _ _ _ _ h => by simpa only [twice] using congrArg (exchangeAt a b) h)
    (fun v h => ⟨_,transposition ha hb h,twice a b v⟩) (fun _ _ => rfl)

variable [PartialOrder α] [DecidableLT α]

theorem low_congr (h : ∀ i ∈ H, v.idxOf i = w.idxOf i) (e : v.idxOf x = w.idxOf y)
    (a : α) : low v H a x ↔ low w H a y := by
  exact ⟨fun ⟨i,m,k⟩ => ⟨i,m,by rw [← e,← h i (mem_filter.mp m).1]; exact k⟩,
    fun ⟨i,m,k⟩ => ⟨i,m,by rw [e,h i (mem_filter.mp m).1]; exact k⟩⟩

theorem high_congr (h : ∀ i ∈ H, v.idxOf i = w.idxOf i) (e : v.idxOf x = w.idxOf y)
    (a : α) : high v H a x ↔ high w H a y := by
  exact ⟨fun k i m => by rw [← e,← h i (mem_filter.mp m).1]; exact k i m,
    fun k i m => by rw [e,h i (mem_filter.mp m).1]; exact k i m⟩

theorem between_congr (h : ∀ i ∈ H, v.idxOf i = w.idxOf i) (e : v.idxOf x = w.idxOf y)
    (a : α) : between v H a x ↔ between w H a y :=
  and_congr (high_congr h e a) (not_congr (low_congr h e a))

theorem score_congr (h : ∀ i ∈ H, v.idxOf i = w.idxOf i)
    (e : v.idxOf x = w.idxOf y) (f : v.idxOf z = w.idxOf t) (a b : α) :
    pairScore v H a b x z = pairScore w H a b y t := by
  have gate : openGate v H a b = openGate w H a b := by
    unfold openGate separates
    apply decide_eq_decide.mpr
    exact ⟨fun k i m j n => by rw [← h i (mem_filter.mp m).1,← h j (mem_filter.mp n).1]; exact k i m j n,
      fun k i m j n => by rw [h i (mem_filter.mp m).1,h j (mem_filter.mp n).1]; exact k i m j n⟩
  simp only [pairScore,gate,low_congr h e,low_congr h f,high_congr h e,high_congr h f]

theorem contribution_congr (h : ∀ i ∈ H, v.idxOf i = w.idxOf i)
    (c : Component α) (eq : ∀ x ∈ members c, v.idxOf x = w.idxOf x) :
    contribution H v c = contribution H w c := by
  cases c with
  | single a =>
    have A := low_congr h (eq a (by simp [members])) a
    have B := high_congr h (eq a (by simp [members])) a
    unfold low at A
    unfold high at B
    simp [contribution,alternatives,incidence,members,meets,A,B]
  | pair a b =>
    rw [raw_pair,raw_pair,score_congr h (eq a (by simp [members])) (eq b (by simp [members]))]

end PolyspacePoset.Volume
