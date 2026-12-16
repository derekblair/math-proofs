import MathProofs.TomarPencil.MixedIncidence
import MathProofs.TomarPencil.MixedPatterns

/-! Finite indices for the three axes of the array and the raw
natural-number coordinates used in the kernel calculation. -/
namespace TomarPencil.Mixed

abbrev Ix := Fin 3
theorem three (i : Ix) : i = 0 ∨ i = 1 ∨ i = 2 := by
  exact (by decide : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2) i

def modI (n : ℕ) : Ix := ⟨n%3, Nat.mod_lt _ (by decide)⟩
def slot (k l : Ix) := modI (k.val + 3 - l.val)
def diag (k l : Ix) := modI (6 - k.val - l.val)
def pos (d k : Ix) := diag k d

theorem mod_val (i : Ix) : modI i.val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
theorem slot_inv : ∀ k j : Ix, slot k (slot k j) = j := by decide
theorem slot_right : ∀ k l m : Ix, slot k l = slot k m → l = m := by decide
theorem slot_left : ∀ k l m : Ix, slot l k = slot m k → l = m := by decide
theorem diag_inv : ∀ d k : Ix, diag k (pos d k) = d := by decide
theorem diagonal_slot : ∀ d k j : Ix, slot k (pos d k) = slot j (pos d j) → k = j := by decide
theorem diff_diag : ∀ j k l : Ix, diag k (slot k j) = diag l (slot l j) → k = l := by decide

variable {α β : Type}
def array3 (f : Ix → α) : Tri α := ⟨f 0,f 1,f 2⟩
def read3 (v : Tri α) (i : Ix) := v.at3 i.val

@[simp] theorem read_arr (f : Ix → α) (i : Ix) : read3 (array3 f) i = f i := by
  rcases three i with rfl|rfl|rfl <;> rfl

theorem raw (v : Tri α) (k : ℕ) : v.at3 k = read3 v (modI k) := by
  simp only [read3,modI,Tri.at3,Nat.mod_mod]

theorem map_read (v : Tri α) (f : α → β) (i : Ix) :
    read3 (v.map f) i = f (read3 v i) := by
  rcases three i with rfl|rfl|rfl <;> rfl

theorem tab_read (f : ℕ → α) (i : Ix) : read3 (Tri.tab f) i = f i.val := by
  rcases three i with rfl|rfl|rfl <;> rfl

theorem tri_ext {p q : Tri α} (e : ∀ i, read3 p i = read3 q i) : p = q := by
  cases p; cases q
  rw [Tri.mk.injEq]
  exact ⟨e 0,e 1,e 2⟩

theorem transpose_read (a : Tri (Tri α)) (i j : Ix) :
    read3 (read3 a.transpose i) j = read3 (read3 a j) i := by
  rcases three i with rfl|rfl|rfl <;> rcases three j with rfl|rfl|rfl <;> rfl

def panel (a : Ix → Ix → ℕ) : Panel := array3 fun k => array3 (a k)
def cube (a : Ix → Ix → Ix → ℕ) : Grid := array3 fun k => panel (a k)
def vec (x : Ix → Ix) : Vec := array3 fun k => (x k).val
def labelsOf (f : Ix → Ix → Ix) : Panel := array3 fun k => vec (f k)

theorem trans_panel (f : Ix → Ix → ℕ) :
    (panel f).transpose = panel fun i j => f j i := by
  apply tri_ext
  intro i
  apply tri_ext
  intro j
  simp only [transpose_read,panel,read_arr]

theorem trans_cube (f : Ix → Ix → Ix → ℕ) :
    (cube f).transpose = cube fun i j => f j i := by
  apply tri_ext
  intro i
  apply tri_ext
  intro j
  simp only [transpose_read,cube,panel,read_arr]

theorem diagonal_cube (f : Ix → Ix → Ix → ℕ) :
    diagonals (cube f) = cube fun d k => f k (pos d k) := by rfl

def LatinMap (f : Ix → Ix → Ix) :=
  (∀ k, Function.Injective (f k)) ∧ (∀ i, Function.Injective fun k => f k i)

theorem vec_mem {f : Ix → Ix} (h : Function.Injective f) : vec f ∈ perms := by
  have ne (i j : Ix) (n : i ≠ j) : (f i).val ≠ (f j).val := fun e => n (h (Fin.ext e))
  have a := ne 0 1 (by decide)
  have b := ne 0 2 (by decide)
  have c := ne 1 2 (by decide)
  simp only [vec,array3,perms,List.mem_cons,List.not_mem_nil,or_false,Tri.mk.injEq]
  omega

theorem vec_inj {f g : Ix → Ix} (h : vec f = vec g) : f = g := by
  funext i
  have e := congrArg (fun p => read3 p i) h
  exact Fin.ext (by simpa only [vec,read_arr] using e)

theorem LatinMap.latin {f : Ix → Ix → Ix} (h : LatinMap f) : Latin (labelsOf f) :=
  ⟨⟨vec_mem (h.1 0),vec_mem (h.1 1),vec_mem (h.1 2)⟩,
    vec_mem (f := fun k => f k 0) (h.2 0),vec_mem (f := fun k => f k 1) (h.2 1),
    vec_mem (f := fun k => f k 2) (h.2 2)⟩

theorem chosen (f : Ix → Ix → Ix) (x : Ix → Ix) :
    pick (labelsOf f) (vec x) = vec fun k => f k (x k) := by
  change Tri.mk (read3 (vec (f 0)) (x 0)) (read3 (vec (f 1)) (x 1))
    (read3 (vec (f 2)) (x 2)) = _
  simp only [vec,read_arr]
  rfl

theorem track_ext {p : Panel} (h : Latin p) {x y : Vec}
    (a : Track p x) (b : Track p y) (e : x.x = y.x) : x = y := by
  obtain ⟨r,g,rfl⟩ := affine h
  obtain ⟨i,k,rfl⟩ := trajectory g a.1 a.2
  obtain ⟨j,m,rfl⟩ := trajectory g b.1 b.2
  simp only [traceAt,Tri.tab,Nat.mul_zero,zero_add,Nat.mod_eq_of_lt k,Nat.mod_eq_of_lt m] at e
  rw [e]

end TomarPencil.Mixed
