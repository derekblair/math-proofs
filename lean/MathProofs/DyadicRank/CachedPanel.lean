import MathProofs.DyadicRank.Payload

/-! Specialize to the actual addressable panel in the packed host.
The inputs may be unsorted and contain repeated keys. -/
noncomputable section
namespace DyadicRank.Cache
open Arena Finset Sparse PrimeTable Route
variable {n : ℕ} {h : Heap n} {p : ℕ} {N : Input n} {xs ys : List (Fin n)}

theorem field_overlap (t : Index h p (panel N xs ys).1) (i j : xs.toFinset) :
    let z := field h p xs i j
    (z.value : ℤ) = overlap (support N xs.toFinset ys.toFinset) i j ∧
      z.reads = (2+(support N xs.toFinset ys.toFinset i).card)*(height n+1) := by
  have hg (k : xs.toFinset) := (panel_spec N xs ys k.val (List.mem_toFinset.mp k.property)).1
  have he := Arena.query_eq t _ _ (hg i) (hg j)
  have hd := dot_spec N xs ys i j
  exact ⟨he.1.trans hd.1,he.2.1.trans hd.2⟩

theorem field_valid (t : Index h p (panel N xs ys).1) :
    Valid (limit (Fin n)) (field h p xs) := by
  constructor
  · intro i j
    have ht := gram_bound (support N xs.toFinset ys.toFinset) univ
      ⟨i,mem_univ i⟩ ⟨j,mem_univ j⟩
    exact Int.ofNat_le.mp ((field_overlap t i j).1.le.trans
      ((le_abs_self _).trans ht))
  · intro i j
    rw [(field_overlap t i j).2]
    exact Nat.mul_pos (by omega) (Nat.succ_pos _)

def grab (ps : List ℕ) (h : Heap n) (p : ℕ) (xs : List (Fin n)) :=
  let o := listing xs.toFinset
  run ps (limit (Fin n)) (field h p xs) (depth o) o.vertices

def shared (n : ℕ) := (bank n (limit (Fin n))).1

theorem grab_eq (t : Index h p (panel N xs ys).1) :
    view (grab (shared n) h p xs) = directed h p xs := by
  have hn : Fintype.card xs.toFinset ≤ n := by
    rw [Fintype.card_coe]
    simpa using card_le_univ xs.toFinset
  simp only [grab,shared,run_eq (field_valid t) hn]
  rfl

theorem grab_slots (t : Index h p (panel N xs ys).1) (ps : List ℕ) :
    (grab ps h p xs).slots ≤ 3*(grab ps h p xs).bill.reads :=
  run_slots (field_valid t) ps _ _

theorem grab_ids (t : Index h p (panel N xs ys).1) :
    keys (grab (shared n) h p xs).ids =
      (plan (support N xs.toFinset ys.toFinset) (listing xs.toFinset)).ids :=
  (congrArg Run.ids (grab_eq t)).trans ((directed_spec t).1.trans (selectPanel_spec N xs ys).1)

theorem grab_matrix (t : Index h p (panel N xs ys).1) (ps : List ℕ) :
    let u := grab ps h p xs
    matrix xs.toFinset (keys u.ids) u.data =
      Sparse.cross (support N xs.toFinset ys.toFinset) (keys u.ids) := by
  dsimp only [grab]
  rw [payload (field_valid t)]
  ext i j
  exact (field_overlap t i j.val).1

end DyadicRank.Cache
