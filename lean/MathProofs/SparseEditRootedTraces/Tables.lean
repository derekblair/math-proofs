import MathProofs.SparseEditRootedTraces.Recovery

/-! A sparse table program for the arithmetic phase. Tables have a specified
finite domain at each layer. The evaluator uses only the preceding layer. -/
namespace SparseEdit
open Finset
variable {V : Type*} [LinearOrder V] [Fintype V]

def fan (U : Graph V) (x : V) := (adj U x).image (Prod.mk x)

def darts (U : Graph V) := univ.biUnion (fan U)

theorem dart_iff {U : Graph V} {e : Dart V} :
    e ∈ darts U ↔ edge e.1 e.2 ∈ U := by
  obtain ⟨x,y⟩ := e
  simp [darts, fan]

theorem darts_size {U : Graph V} {d : ℕ} (hd : Bounded U d) :
    (darts U).card ≤ Fintype.card V * d := by
  apply card_biUnion_le.trans
  simpa using sum_le_card_nsmul univ (fun x => (fan U x).card) d
    (fun x _ => card_image_le.trans (hd x))

theorem steps_size {G : Graph V} {d : ℕ} (hd : Bounded G d) (e : Dart V) :
    (steps G e).card ≤ d := by
  unfold steps
  split
  · exact card_image_le.trans ((card_erase_le ..).trans (hd _))
  · simp

theorem bounded_sub {G U : Graph V} {d : ℕ} (hd : Bounded U d) (hg : G ⊆ U) :
    Bounded G d := fun x => (card_le_card (adj_mono hg x)).trans (hd x)

omit [Fintype V] in
theorem edge_injective (x : V) : Function.Injective (edge x) := by
  intro u v h
  unfold edge at h
  simp only [Prod.mk.injEq] at h
  cases le_total x u <;> cases le_total x v <;>
    simp_all

/-- Fake candidates may raise the degree by the full edit budget. -/
theorem union_bound {G B : Graph V} {d k : ℕ} (hg : Bounded G d)
    (hc : (changes G B).card ≤ k) : Bounded (G ∪ B) (d+k) := by
  intro x
  rw [add_comm]
  apply card_le_card_sdiff_add_card.trans (Nat.add_le_add _ (hg x))
  apply le_trans _ hc
  apply card_le_card_of_injOn (edge x) _ (edge_injective x).injOn
  intro y hy
  simp only [mem_coe, mem_sdiff, mem_adj, changes, mem_union] at *
  tauto

/-- Domain of a table through H, including level zero. U is the union graph,
T is the set of desired column indices. -/
def cells (U : Graph V) (T : Finset (Dart V)) (H : ℕ) :=
  range (H+1) ×ˢ (darts U ×ˢ T)

def tab (A U : Graph V) (T : Finset (Dart V)) : ℕ → Dart V → Dart V → ℤ
  | 0, e, p => if (e,p) ∈ darts U ×ˢ T ∧ e = p then 1 else 0
  | i+1, e, p => if (e,p) ∈ darts U ×ˢ T then
      ∑ z ∈ steps A e, tab A U T i z p else 0

theorem tab_eq {A U : Graph V} {T : Finset (Dart V)} (ha : A ⊆ U)
    {e p : Dart V} (he : e ∈ darts U) (hp : p ∈ T) (i : ℕ) :
    tab A U T i e p = walks A i e p := by
  induction i generalizing e with
  | zero => simp [tab, walks, he, hp]
  | succ i ih =>
    simp only [tab, mem_product, he, hp, and_self, ↓reduceIte, walks]
    exact sum_congr rfl fun z hz => ih (dart_iff.mpr (ha (step_iff.mp hz).2.2.2))

theorem cells_size {U : Graph V} {d m : ℕ} (hd : Bounded U d)
    {T : Finset (Dart V)} (ht : T.card ≤ m) (H : ℕ) :
    (cells U T H).card ≤ (H+1) * (Fintype.card V * d * m) := by
  rw [cells,card_product,card_range,card_product]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (darts_size hd) ht)

def rows (G B : Graph V) :=
  dirty G B ∪ (dirty G B).biUnion (steps G)

def targets (G B : Graph V) (r : V) :=
  fan B r ∪ (rows G B).image Prod.swap

theorem targets_size {G B : Graph V} {w d : ℕ} (hd : Bounded (G ∪ B) d)
    (hw : (dirty G B).card ≤ w) (r : V) : (targets G B r).card ≤ d + (w + w*d) := by
  have hb := bounded_sub hd (show B ⊆ G ∪ B from subset_union_right)
  have hg := bounded_sub hd (show G ⊆ G ∪ B from subset_union_left)
  apply (card_union_le ..).trans
  refine Nat.add_le_add (card_image_le.trans (hb r)) (card_image_le.trans ?_)
  apply (card_union_le ..).trans
  refine Nat.add_le_add hw (card_biUnion_le.trans ?_)
  apply (sum_le_card_nsmul _ _ d (fun p _ => steps_size hg p)).trans
  exact Nat.mul_le_mul_right _ hw

def sample (A U : Graph V) (T : Finset (Dart V)) (x : V) (t : ℕ) :=
  ∑ y ∈ adj A x, tab A U T (t+1) (x,y) (x,y)

theorem sample_eq {A U : Graph V} {T : Finset (Dart V)} {x : V}
    (ha : A ⊆ U) (ht : fan A x ⊆ T) (t : ℕ) :
    sample A U T x t = rooted A x t := by
  unfold sample rooted
  apply sum_congr rfl
  intro y hy
  exact tab_eq (e := (x,y)) (p := (x,y)) ha (dart_iff.mpr (ha (mem_adj.mp hy))) (ht (mem_image.mpr ⟨y,hy,rfl⟩)) _

def cached (G B : Graph V) (r x : V) (t : ℕ) : ℤ :=
  let U := G ∪ B
  let right := tab B U (targets G B r)
  let row := fun i p e => right i (Prod.swap e) (Prod.swap p)
  let left := tab G U (dirty G B)
  sample B U (targets G B r) r t +
    ∑ y ∈ adj U x, ∑ i ∈ range (t+1), ∑ p ∈ dirty G B,
      left i (x,y) p * ((∑ q ∈ steps G p, row (t-i) q (x,y)) - row (t-i+1) p (x,y))

theorem cached_eq (G B : Graph V) (r x : V) (t : ℕ) :
    cached G B r x t = predict G B r x t := by
  have hl : G ⊆ G ∪ B := subset_union_left
  have hr : B ⊆ G ∪ B := subset_union_right
  have ht : fan B r ⊆ targets G B r := subset_union_left
  simp only [cached, predict, sample_eq hr ht, correction, Nat.add_sub_cancel]
  congr 1
  apply sum_congr rfl
  intro y hy
  have row (i : ℕ) (p : Dart V) (hp : p ∈ rows G B) :
      tab B (G ∪ B) (targets G B r) i (y,x) p.swap = walks B i p (x,y) := by
    rw [backwards B i p (x,y)]
    exact tab_eq (e := (y,x)) (p := p.swap) hr (dart_iff.mpr (mem_adj.mp (reverse_adj hy)))
      (show p.swap ∈ targets G B r from mem_union_right _ (mem_image.mpr ⟨p, hp, rfl⟩)) i
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro p hp
  rw [tab_eq (e := (x,y)) hl (dart_iff.mpr (mem_adj.mp hy)) hp, residual]
  congr 1
  apply congrArg₂ (· - ·) _ (row _ _ (mem_union_left _ hp))
  exact sum_congr rfl fun q hq => row _ _ (mem_union_right _ (mem_biUnion.mpr ⟨p,hp,hq⟩))

end SparseEdit
