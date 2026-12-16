import MathProofs.ATSPCore.Pivot

/-! A fixed schedule for the signed square assignment. Each row gets
|V|+1 rounds, with the state frozen after closing or getting stuck. -/
noncomputable section
namespace ATSPCore.Chip
open Finset Hungarian Circuit
open scoped Classical
variable {V : Type} [DecidableEq V]

structure State (V : Type) where
  active : Prop
  D : Finset V
  L : Finset V
  t : Hungarian.Tree V
  f : V → V

def plan (s : State V) : Plan V := ⟨s.L,s.t.d,s.f⟩

def boot (V : Type) (b : ℕ) : State V :=
  ⟨False,∅,∅,⟨∅,∅,⟨fun _ => -(2:ℤ)^b,fun _ => 0⟩,fun _ => id⟩,id⟩

def beginRow (u : V) (s : State V) : State V :=
  ⟨True,insert u s.D,s.L,seed (plan s) u,s.f⟩

def update (w : Table V) (s : State V) (x y : V) (o : Option V) : State V :=
  let z := raiseDual s.t (slack w s.t (x,y))
  match o with
  | none => ⟨False,s.D,insert y s.L,z,patch (s.t.alt x) x y⟩
  | some r => ⟨True,s.D,s.L,grow z x y r,s.f⟩

variable [Fintype V] [Emit.Enum V]

def pivot (w : Table V) (U : Finset V) (s : State V) :=
  elect (fun e => e ∈ boundary w U s.t) (slack w s.t)

def holder (s : State V) (x y : V) :=
  elect (fun r => r ∈ s.D.erase x ∧ s.t.alt x r = y) (fun _ => 0)

def advance (w : Table V) (U : Finset V) (s : State V) :=
  if s.active then
    match pivot w U s with
    | none => s
    | some (x,y) => update w s x y (holder s x y)
  else s

def rolls (w : Table V) (U : Finset V) : ℕ → State V → State V
  | 0, s => s
  | k+1, s => rolls w U k (advance w U s)

def block (w : Table V) (R U : Finset V) (u : V) (s : State V) :=
  if u ∈ R ∧ ¬ s.active then rolls w U (Fintype.card V+1) (beginRow u s) else s

def process (w : Table V) (R U : Finset V) (b : ℕ) (l : List V) :=
  l.foldr (block w R U) (boot V b)

/-- Rows are processed in the order of `Enum`. -/
def finalState (w : Table V) (R U : Finset V) (b : ℕ) :=
  process w R U b (Emit.Enum.items V)

def Completed (w : Table V) (R U D : Finset V) (s : State V) :=
  (s.active ∧ ¬ Hungarian.Has w R U) ∨ (¬s.active ∧ s.D = D ∧ Good w R U D (plan s))

variable {w : Table V} {R U D : Finset V} {s : State V}

theorem frozen (h : advance w U s = s) (k : ℕ) : rolls w U k s = s := by
  induction k with
  | zero => rfl
  | succ k ih => rw [rolls,h,ih]

theorem finish (inv : Inv w R U D s.L s.t) (sub : D ⊆ R) (cols : s.L ⊆ U)
    (act : s.active) (eq : s.D = D) {k : ℕ} (fuel : s.L.card < s.t.Y.card + k) :
    Completed w R U D (rolls w U k s) := by
  induction k generalizing s with
  | zero =>
    have := card_le_card inv.cols
    omega
  | succ k ih =>
    cases e : pivot w U s with
    | none =>
      have bad : pick w U s.t = none := by
        have no := (vacant ..).mp e
        exact dite_eq_right (show ¬(boundary w U s.t).Nonempty from no)
      rw [frozen (show advance w U s = s by simp [advance,act,e])]
      exact .inl ⟨act,stuck inv sub bad⟩
    | some p =>
      obtain ⟨x,y⟩ := p
      have chosen := (elected ..).mp e
      obtain ⟨step,hx,hy,hn,he,tight⟩ := raise_min inv sub chosen.1
        (fun j hj => (chosen.2 j hj).1)
      rw [rolls,advance,ite_eq_left act,e]
      dsimp only
      cases a : holder s x y with
      | none =>
        let z := update w s x y none
        have inactive : ¬z.active := id
        have free : y ∉ s.L := by
          intro m
          obtain ⟨r,hr,g⟩ := (step.tight x hx).bij.onto _ m
          exact (vacant ..).mp a ⟨r,by rw [eq]; simpa using hr,g⟩
        change Completed _ _ _ _ (rolls w U k z)
        rw [frozen (show advance w U z = z by rw [advance,ite_eq_right inactive])]
        refine .inr ⟨inactive,eq,insert_subset hy cols,step.dual,?_⟩
        convert patch_tight (step.rows hx) free (step.tight x hx) he tight using 1
        · ext v
          simp [z,plan,update]
        · rfl
        · rfl
      | some r =>
        obtain ⟨hr,g⟩ := ((elected ..).mp a).1
        rw [eq] at hr
        have more := grow_inv step hx hn he tight (by simpa using hr) g
        change Completed _ _ _ _ (rolls w U k (update w s x y (some r)))
        apply ih (s := update w s x y (some r)) more cols trivial eq
        have c : (update w s x y (some r)).t.Y.card = s.t.Y.card + 1 := by
          let _ : DecidableEq V := fun a b => Classical.propDecidable (a = b)
          exact card_insert_of_notMem hn
        change s.L.card < (update w s x y (some r)).t.Y.card + k
        omega

end ATSPCore.Chip
