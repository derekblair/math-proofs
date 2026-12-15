import MathProofs.SparseEditRootedTraces.Split

/-! A finite telescoping update. Only changed rows need to participate.
Both the observed graph and the candidate are available for propagation. -/
namespace SparseEdit
open Finset
variable {V : Type*} [LinearOrder V]

def ends (F : Graph V) := F.image Prod.fst ∪ F.image Prod.snd

theorem ends_size (F : Graph V) : (ends F).card ≤ 2 * F.card := by
  unfold ends
  rw [two_mul]
  exact (card_union_le ..).trans (Nat.add_le_add card_image_le card_image_le)

theorem in_ends {F : Graph V} {x y : V} (h : edge x y ∈ F) : x ∈ ends F := by
  rcases le_total x y with hxy | hyx
  · exact mem_union_left _ (mem_image.mpr ⟨_, h, min_eq_left hxy⟩)
  · exact mem_union_right _ (mem_image.mpr ⟨_, h, max_eq_left hyx⟩)

def changes (G B : Graph V) := (G \ B) ∪ (B \ G)

variable [Fintype V]

theorem adj_union (G B : Graph V) (x : V) :
    adj (G ∪ B) x = adj G x ∪ adj B x := by ext; simp

theorem adj_same {G B : Graph V} {x : V} (hx : x ∉ ends (changes G B)) :
    adj G x = adj B x := by
  ext y
  simp only [mem_adj]
  have h : edge x y ∉ changes G B := fun h => hx (in_ends h)
  simp only [changes, mem_union, mem_sdiff] at h
  tauto

/-- All active union darts pointing into a touched vertex. -/
def dirty (G B : Graph V) :=
  (ends (changes G B)).biUnion fun y => (adj (G ∪ B) y).image fun x => (x,y)

theorem dirty_size {G B : Graph V} {d : ℕ} (hd : Bounded (G ∪ B) d) :
    (dirty G B).card ≤ 2 * (changes G B).card * d := by
  apply card_biUnion_le.trans
  apply (sum_le_card_nsmul _ _ d (fun x _ => card_image_le.trans (hd x))).trans
  simpa using Nat.mul_le_mul_right d (ends_size (changes G B))

theorem clean {G B : Graph V} {e : Dart V} (he : e ∉ dirty G B) :
    steps G e = steps B e := by
  by_cases ha : e.1 ∈ adj (G ∪ B) e.2
  · have ht : e.2 ∉ ends (changes G B) :=
      fun h => he (mem_biUnion.mpr ⟨e.2, h, mem_image.mpr ⟨_, ha, rfl⟩⟩)
    have hs := adj_same ht
    have hi : edge e.1 e.2 ∈ G ↔ edge e.1 e.2 ∈ B := by
      rw [edge_comm, ← mem_adj, ← mem_adj, hs]
    simp only [steps, hi, hs]
  · rw [mem_adj, edge_comm, mem_union] at ha
    simp [steps, not_or.mp ha]

def residual (G B : Graph V) (t : ℕ) (p f : Dart V) :=
  (∑ q ∈ steps G p, walks B t q f) - walks B (t+1) p f

theorem residual_clean {G B : Graph V} {p : Dart V} (hp : p ∉ dirty G B)
    (t : ℕ) (f : Dart V) : residual G B t p f = 0 := by
  rw [residual, walks, clean hp, sub_self]

/-- Each term uses a column of the observed power and rows of the candidate power. -/
def correction (G B : Graph V) (h : ℕ) (e f : Dart V) : ℤ :=
  ∑ i ∈ range h, ∑ p ∈ dirty G B, walks G i e p * residual G B (h-1-i) p f

theorem correction_succ (G B : Graph V) (h : ℕ) (e f : Dart V) :
    correction G B (h+1) e f =
      (∑ z ∈ steps G e, correction G B h z f) + residual G B h e f := by
  unfold correction
  rw [sum_range_succ']
  congr 1
  · rw [sum_comm (t := range h) (s := steps G e)]
    apply sum_congr rfl
    intro i _
    simp only [walks, sum_mul, show h+1-1-(i+1) = h-1-i by omega]
    rw [sum_comm]
  · simp only [walks, ite_mul, one_mul, zero_mul, sum_ite_eq, Nat.add_sub_cancel, Nat.sub_zero]
    split
    · rfl
    next he => exact (residual_clean he h f).symm

/-- The correction is exact even for a nontransitive candidate. -/
theorem correction_eq (G B : Graph V) (h : ℕ) (e f : Dart V) :
    correction G B h e f = walks G h e f - walks B h e f := by
  induction h generalizing e with
  | zero => simp [correction, walks]
  | succ h ih =>
    rw [correction_succ, residual, walks, walks]
    simp only [ih, sum_sub_distrib]
    ring

def predict (G B : Graph V) (r x : V) (t : ℕ) :=
  rooted B r t + ∑ y ∈ adj (G ∪ B) x, correction G B (t+1) (x,y) (x,y)

theorem predict_exact {G B : Graph V} (hb : Transitive B) (r x : V) (t : ℕ) :
    predict G B r x t = rooted G x t := by
  have hl : adj G x ⊆ adj (G ∪ B) x := by rw [adj_union]; exact subset_union_left
  have hr : adj B x ⊆ adj (G ∪ B) x := by rw [adj_union]; exact subset_union_right
  rw [predict, hb.constant r x, rooted_on _ _ _ _ hr, rooted_on _ _ _ _ hl]
  simp only [correction_eq, sum_sub_distrib]
  ring

end SparseEdit
