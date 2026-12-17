import MathProofs.CubicGraceful.Evaluate
import Mathlib.Algebra.BigOperators.Fin

/-! Reflection for cubic graphs. Refinement is used in one direction only.
Equal colors can overestimate stabilizers, and equal fingerprints never
certify isomorphism. No assumption about hash collisions is needed. -/
namespace CubicGraceful.Refine
open SimpleGraph Function

variable {n : ℕ} [NeZero n]

def vertex (n i : ℕ) [NeZero n] : Fin n := ⟨i % n,Nat.mod_lt _ (NeZero.pos n)⟩

/-- Three five-bit neighbor indices for each vertex. -/
def row (t : ℕ) (x : Fin n) : List (Fin n) :=
  let q := t / 2^(15*x.val)
  [vertex n (q%32), vertex n (q/32%32), vertex n (q/1024%32)]

def containsAt (n t x y : ℕ) : Bool :=
  let q := t / 2^(15*x)
  y == q%32%n || y == q/32%32%n || y == q/1024%32%n

theorem containsAt_iff (t : ℕ) (x y : Fin n) :
    containsAt n t x.val y.val ↔ y ∈ row t x := by
  simp [containsAt,row,vertex,Fin.ext_iff,or_assoc]

def proper (n t x : ℕ) : Bool :=
  let q := t / 2^(15*x)
  let a := q%32%n
  let b := q/32%32%n
  let c := q/1024%32%n
  a != b && a != c && b != c && x != a && x != b && x != c &&
    containsAt n t a x && containsAt n t b x && containsAt n t c x

theorem proper_valid (t : ℕ) (x : Fin n) (h : proper n t x.val) :
    (row t x).Nodup ∧ ∀ y ∈ row t x, x ≠ y ∧ x ∈ row t y := by
  let q := t / 2^(15*x.val)
  let a := vertex n (q%32)
  let b := vertex n (q/32%32)
  let c := vertex n (q/1024%32)
  change (a.val != b.val && a.val != c.val && b.val != c.val &&
    x.val != a.val && x.val != b.val && x.val != c.val &&
    containsAt n t a.val x.val && containsAt n t b.val x.val &&
    containsAt n t c.val x.val) = true at h
  simp only [Bool.and_eq_true,bne_iff_ne,containsAt_iff] at h
  change [a,b,c].Nodup ∧ ∀ y ∈ [a,b,c], x ≠ y ∧ x ∈ row t y
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]
  grind

def every (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | k+1 => every f k && f k

theorem every_iff (f : ℕ → Bool) (k : ℕ) :
    every f k ↔ ∀ i : Fin k, f i.val = true := by
  induction k with
  | zero => simp [every]
  | succ k ih =>
    rw [every]
    simp only [Bool.and_eq_true,ih]
    constructor
    · intro h i
      by_cases e : i.val = k
      · rw [e]; exact h.2
      exact h.1 ⟨i.val,by omega⟩
    · intro h
      exact ⟨fun i => h i.castSucc,h (Fin.last _)⟩

def check (n t : ℕ) : Bool := every (proper n t) n

def unique : List ℕ → Bool
  | [] => true
  | x::xs => !xs.contains x && unique xs

theorem unique_iff (l : List ℕ) : unique l ↔ l.Nodup := by
  induction l with
  | nil => simp [unique]
  | cons x xs ih => simp [unique,ih]

def graph (n t : ℕ) [NeZero n] : SimpleGraph (Fin n) where
  Adj x y := x ≠ y ∧ y ∈ row t x ∧ x ∈ row t y
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.2,h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Normalize the index before evaluating the vertex function. -/
def memo (f : Fin n → ℕ) : Fin n → ℕ :=
  fun x => forceNat (fun i => f (vertex n i)) x.val

def step (t : ℕ) (c : Fin n → ℕ) : Fin n → ℕ :=
  memo fun x => ((c x * 239 + ((row t x).map c).sum + 3)^2) % 2147483647

/-- The diagonal of (2I+A)^d provides the initial vertex colors. The
radix exceeds the row sum, so a single integer holds all source vertices
without carries. -/
def walk (t : ℕ) (c : Fin n → ℕ) : ℕ → Fin n → ℕ
  | 0 => c
  | d+1 =>
    let w := walk t c d
    memo fun x => 2 * w x + ((row t x).map w).sum

/-- The recursion uses natural indices so that all paths reaching the
same vertex at the same depth can share a single kernel reduction. -/
def walkAt (n t B : ℕ) : ℕ → ℕ → ℕ
  | 0 => fun v => B^v
  | d+1 => fun v =>
    let q := t / 2^(15*v)
    let w := forceNat (walkAt n t B d)
    2 * w v + (w (q%32%n) + (w (q/32%32%n) + w (q/1024%32%n)))

def diagonal (n t d : ℕ) [NeZero n] : Fin n → ℕ :=
  let B := 5^d+1
  memo fun r => forceNat (walkAt n t B d) r.val / B^r.val % B

def seed (r x : Fin n) : ℕ := if x = r then 1 else 0

def rooted (t : ℕ) (r : Fin n) : ℕ → Fin n → ℕ
  | 0 => seed r
  | k+1 => step t (rooted t r k)

def uniform (c : Fin n → ℕ) : Bool :=
  (List.finRange n).all (fun x => c x == c 0)

/-- At order twenty a constant diagonal can hide different vertex
orbits. In that case, refine separately from every marked vertex. -/
def colors (n t d : ℕ) [NeZero n] : Fin n → ℕ :=
  let c := diagonal n t d
  if n == 20 && uniform c then memo fun r => rooted t r 10 r else c

def key (n t d : ℕ) [NeZero n] : ℕ :=
  let c := step t (colors n t d)
  let f := if n = 20 then step t c else c
  ((List.finRange n).map fun x => (f x)^3).sum

def cell (c : Fin n → ℕ) (r : Fin n) :=
  (List.finRange n).filter (fun y => c y == c r)

def pin (c : Fin n → ℕ) (r : Fin n) (x : Fin n) :=
  if x = r then 2147483647 + r.val else c x

/-- Zero requests a refinement round, a positive instruction pins a
vertex. Failure to reach discrete colors gives no useful bound. -/
def estimate (t : ℕ) (c : Fin n → ℕ) : List ℕ → ℕ
  | [] => if unique ((List.finRange n).map c) then 1 else n.factorial
  | 0::ps => estimate t (step t c) ps
  | (i+1)::ps =>
    let r := vertex n i
    (cell c r).length * estimate t (pin c r) ps

variable {t u : ℕ}

theorem valid (h : check n t) (x : Fin n) :
    (row t x).Nodup ∧ ∀ y, y ∈ row t x ↔ (graph n t).Adj x y := by
  obtain ⟨hd,ha⟩ := proper_valid t x ((every_iff _ n).mp h x)
  refine ⟨hd,fun y => ⟨fun hy => ?_,fun hy => hy.2.1⟩⟩
  exact ⟨(ha y hy).1,hy,(ha y hy).2⟩

theorem cubic (h : check n t) : Cubic (graph n t) := by
  intro x
  have eq : (graph n t).neighborSet x = ↑(row t x).toFinset := by
    ext y
    simp only [Finset.mem_coe,List.mem_toFinset,mem_neighborSet,(valid h x).2]
  rw [eq]
  change Nat.card ↥(row t x).toFinset = 3
  rw [Nat.card_eq_fintype_card,Fintype.card_coe,List.toFinset_card_of_nodup (valid h x).1]
  rfl

theorem memo_eq (c : Fin n → ℕ) : memo c = c := by
  funext x
  simp [memo,forceNat_eq,vertex,Nat.mod_eq_of_lt x.isLt]

theorem step_iso (ht : check n t) (hu : check n u) (e : graph n t ≃g graph n u)
    {c f : Fin n → ℕ} (h : ∀ x, c x = f (e x)) (x : Fin n) :
    step t c x = step u f (e x) := by
  have sum : ((row t x).map c).sum = ((row u (e x)).map f).sum := by
    rw [← List.sum_toFinset _ (valid ht x).1,← List.sum_toFinset _ (valid hu (e x)).1]
    apply Finset.sum_equiv e.toEquiv _ (fun i _ => h i)
    intro y
    simp only [List.mem_toFinset,(valid ht x).2,(valid hu (e x)).2]
    exact e.map_adj_iff.symm
  simp only [step,memo_eq,h x,sum]

theorem walk_iso (ht : check n t) (hu : check n u) (e : graph n t ≃g graph n u)
    {c f : Fin n → ℕ} (h : ∀ x, c x = f (e x)) (d : ℕ) (x : Fin n) :
    walk t c d x = walk u f d (e x) := by
  induction d generalizing x with
  | zero => exact h _
  | succ d ih =>
    have sum : ((row t x).map (walk t c d)).sum = ((row u (e x)).map (walk u f d)).sum := by
      rw [← List.sum_toFinset _ (valid ht x).1,← List.sum_toFinset _ (valid hu (e x)).1]
      apply Finset.sum_equiv e.toEquiv _ (fun i _ => ih i)
      intro y
      simp only [List.mem_toFinset,(valid ht x).2,(valid hu (e x)).2]
      exact e.map_adj_iff.symm
    simp only [walk,memo_eq,ih x,sum]

omit [NeZero n] in
theorem unpack (B : ℕ) (f : Fin n → ℕ) (h : ∀ i, f i < B) (r : Fin n) :
    (∑ i, B^i.val * f i) / B^r.val % B = f r := by
  induction n with
  | zero => exact r.elim0
  | succ n ih =>
    have pos : 0 < B := Nat.lt_of_le_of_lt (Nat.zero_le _) (h 0)
    have eq : (∑ i, B^i.val * f i) = f 0 + B * ∑ i : Fin n, B^i.val * f i.succ := by
      rw [Fin.sum_univ_succ,Finset.mul_sum]
      simp only [Fin.val_zero,pow_zero,one_mul,Fin.val_succ,pow_succ',mul_assoc]
    rw [eq]
    cases r using Fin.cases with
    | zero => simp [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (h 0)]
    | succ r =>
      rw [Fin.val_succ,pow_succ',← Nat.div_div_eq_div_mul,Nat.add_mul_div_left _ _ pos,
        Nat.div_eq_of_lt (h 0),zero_add]
      exact ih (fun i => f i.succ) (fun i => h i.succ) r

theorem walk_le (r : Fin n) (d : ℕ) (x : Fin n) : walk t (seed r) d x ≤ 5^d := by
  induction d generalizing x with
  | zero => simp [walk,seed]; split <;> omega
  | succ d ih =>
    have le := List.sum_le_length_nsmul ((row t x).map (walk t (seed r) d)) (5^d) (by
      intro a ha
      obtain ⟨v,_,rfl⟩ := List.mem_map.mp ha
      exact ih v)
    rw [List.length_map,show (row t x).length = 3 from rfl,smul_eq_mul] at le
    simp only [walk,memo_eq,pow_succ]
    have := ih x
    omega

theorem packed (B : ℕ) (d : ℕ) (x : Fin n) :
    walk t (fun i : Fin n => B^i.val) d x = ∑ i, B^i.val * walk t (seed i) d x := by
  induction d generalizing x with
  | zero => simp [walk,seed]
  | succ d ih =>
    simp only [walk,memo_eq,row,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,
      ih,mul_add,Finset.sum_add_distrib,Finset.mul_sum]
    simp only [mul_left_comm (2 : ℕ)]

theorem walkAt_eq (B d : ℕ) (x : Fin n) :
    walkAt n t B d x.val = walk t (fun i => B^i.val) d x := by
  induction d generalizing x with
  | zero => rfl
  | succ d ih =>
    simp only [walkAt,forceNat_eq,walk,memo_eq,row,List.map_cons,List.map_nil,
      List.sum_cons,List.sum_nil,add_zero,← ih,vertex]

theorem color_eq (d : ℕ) (r : Fin n) : diagonal n t d r = walk t (seed r) d r := by
  simp only [diagonal,memo_eq,forceNat_eq,walkAt_eq,packed]
  exact unpack _ _ (fun i => Nat.lt_succ_of_le (walk_le i d r)) r

theorem diagonal_iso (ht : check n t) (hu : check n u) (e : graph n t ≃g graph n u)
    (d : ℕ) (x : Fin n) : diagonal n t d x = diagonal n u d (e x) := by
  rw [color_eq,color_eq]
  exact walk_iso ht hu e (by simp [seed,e.injective.eq_iff]) _ _

theorem rooted_iso (ht : check n t) (hu : check n u) (e : graph n t ≃g graph n u)
    (r : Fin n) (k : ℕ) (x : Fin n) : rooted t r k x = rooted u (e r) k (e x) := by
  induction k generalizing x with
  | zero => simp [rooted,seed,e.injective.eq_iff]
  | succ _ ih => exact step_iso ht hu e ih x

theorem uniform_iff (c : Fin n → ℕ) : uniform c ↔ ∀ x y, c x = c y := by
  simp only [uniform,List.all_eq_true,List.mem_finRange,true_implies,beq_iff_eq]
  exact ⟨fun h x y => (h x).trans (h y).symm,fun h x => h x 0⟩

theorem colors_iso (ht : check n t) (hu : check n u) (e : graph n t ≃g graph n u)
    (d : ℕ) (x : Fin n) : colors n t d x = colors n u d (e x) := by
  have he : uniform (diagonal n t d) = uniform (diagonal n u d) := by
    rw [Bool.eq_iff_iff,uniform_iff,uniform_iff]
    constructor
    · intro h y z
      obtain ⟨i,rfl⟩ := e.surjective y
      obtain ⟨j,rfl⟩ := e.surjective z
      rw [← diagonal_iso ht hu e,← diagonal_iso ht hu e,h i j]
    · intro h i j
      rw [diagonal_iso ht hu e,diagonal_iso ht hu e,h (e i) (e j)]
  simp only [colors,he,memo_eq]
  split
  · exact rooted_iso ht hu e _ _ _
  · exact diagonal_iso ht hu e _ _

theorem key_iso (ht : check n t) (hu : check n u) (e : graph n t ≃g graph n u)
    (d : ℕ) : key n t d = key n u d := by
  have a := step_iso ht hu e (colors_iso ht hu e d)
  simp only [key,← List.sum_toFinset _ (List.nodup_finRange n)]
  apply Finset.sum_equiv e.toEquiv (by simp)
  intro i _
  apply congrArg (fun z : ℕ => z^3)
  split
  · exact step_iso ht hu e a i
  · exact a i

instance autFinite (t : ℕ) : Finite (graph n t ≃g graph n t) :=
  Finite.of_injective (fun e => e.toEquiv) (fun _ _ h => RelIso.ext fun x =>
    congrArg (fun f : Equiv.Perm (Fin n) => f x) h)

abbrev Stabilizer (t : ℕ) (c : Fin n → ℕ) :=
  {e : graph n t ≃g graph n t // ∀ x, c x = c (e x)}

theorem pin_bound (t : ℕ) (c : Fin n → ℕ) (r : Fin n) :
    Nat.card (Stabilizer t c) ≤ (cell c r).length * Nat.card (Stabilizer t (pin c r)) := by
  classical
  let image (e : Stabilizer t c) := e.val r
  let I := Set.range image
  let b (y : I) := Classical.choose y.property
  have spec (y : I) : (b y).val r = y.val := Classical.choose_spec y.property
  let g (e : Stabilizer t c) : I := ⟨image e, e, rfl⟩
  let diff (e : Stabilizer t c) := e.val.trans (b (g e)).val.symm
  have cancel (e : Stabilizer t c) (x : Fin n) : (b (g e)).val (diff e x) = e.val x :=
    RelIso.apply_symm_apply _ _
  have fixed (e : Stabilizer t c) (x : Fin n) : pin c r x = pin c r (diff e x) := by
    have hr : diff e r = r := (b (g e)).val.injective ((cancel e r).trans (spec (g e)).symm)
    have hx : diff e x = r ↔ x = r := by
      conv_lhs => rhs; rw [← hr]
      exact (diff e).injective.eq_iff
    have he := (b (g e)).property (diff e x)
    rw [cancel] at he
    simp only [pin,hx,he,← e.property]
  let tag (e : Stabilizer t c) : I × Stabilizer t (pin c r) := (g e,⟨diff e,fixed e⟩)
  have inj : Injective tag := by
    intro e f h
    have h1 : g e = g f := congrArg Prod.fst h
    have h2 : diff e = diff f := congrArg (fun p => p.2.val) h
    apply Subtype.ext
    apply RelIso.ext
    intro x
    rw [← cancel e x,← cancel f x,h1,h2]
  have le : Nat.card I ≤ (cell c r).length := by
    have mem (y : I) : y.val ∈ cell c r := by
      have h := (b y).property r
      rw [spec] at h
      exact List.mem_filter.mpr ⟨List.mem_finRange _,beq_iff_eq.mpr h.symm⟩
    have h := Nat.card_le_card_of_injective
      (fun y : I => (⟨y.val,List.mem_toFinset.mpr (mem y)⟩ : ↥(cell c r).toFinset))
      (fun _ _ e => Subtype.ext (Subtype.mk.inj e))
    rw [Nat.card_eq_fintype_card (α := ↥(cell c r).toFinset),Fintype.card_coe] at h
    exact h.trans (List.toFinset_card_le _)
  have h := Nat.card_le_card_of_injective tag inj
  rw [Nat.card_prod] at h
  exact h.trans (Nat.mul_le_mul_right _ le)

theorem estimate_sound (ht : check n t) (c : Fin n → ℕ) (ps : List ℕ) :
    Nat.card (Stabilizer t c) ≤ estimate t c ps := by
  induction ps generalizing c with
  | nil =>
    rw [estimate]
    split
    next h =>
      have h := (unique_iff _).mp h
      have inj : Injective c := fun x y => (List.nodup_map_iff_inj_on
        (List.nodup_finRange n)).mp h x (List.mem_finRange x) y (List.mem_finRange y)
      let := Fintype.ofFinite (Stabilizer t c)
      rw [Nat.card_eq_fintype_card,Fintype.card_le_one_iff]
      exact fun a b => Subtype.ext (RelIso.ext fun x =>
        inj ((a.property x).symm.trans (b.property x)))
    next =>
      have h := Nat.card_le_card_of_injective (fun a : Stabilizer t c => a.val.toEquiv)
        (fun _ _ e => Subtype.ext (RelIso.ext fun x =>
          congrArg (fun f : Equiv.Perm (Fin n) => f x) e))
      rwa [Nat.card_eq_fintype_card (α := Equiv.Perm (Fin n)),Fintype.card_perm,
        Fintype.card_fin] at h
  | cons i ps ih =>
    cases i with
    | zero =>
      exact (Nat.card_le_card_of_injective
        (fun a : Stabilizer t c => (⟨a.val,step_iso ht ht a.val a.property⟩ :
          Stabilizer t (step t c))) (fun _ _ e => Subtype.ext (Subtype.mk.inj e))).trans
          (ih _)
    | succ i => exact (pin_bound t c (vertex n i)).trans (Nat.mul_le_mul_left _ (ih _))

theorem aut_bound (ht : check n t) (d : ℕ) (ps : List ℕ) :
    Nat.card (graph n t ≃g graph n t) ≤ estimate t (colors n t d) ps :=
  (Nat.card_le_card_of_injective (fun e : graph n t ≃g graph n t =>
    (⟨e,colors_iso ht ht e d⟩ : Stabilizer t (colors n t d)))
    (fun _ _ h => congrArg Subtype.val h)).trans (estimate_sound ht _ ps)

end CubicGraceful.Refine
