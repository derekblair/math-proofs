import MathProofs.PolyspacePoset.Arena

/-! Serial data operations. Control naturals use unary heads.
The two variable-length loops for a table are the construction pass
and linear search. A search probes every record, even after a match. -/

namespace PolyspacePoset.Serial
open Machine Finset

variable {α β γ δ : Type} {n : ℕ}

def control (n : ℕ) := 64*(buffers n + scanBits n + recordBits n + 1)
def move (n : ℕ) := control n + addFee n
def ceiling (n : ℕ) := move n + mulFee n + (n+4)*control n

theorem control_le (n : ℕ) : control n ≤ ceiling n := by unfold ceiling move; omega
theorem move_le (n : ℕ) : move n ≤ ceiling n := by unfold ceiling; omega

abbrev Line (n : ℕ) := Run (Word n)
abbrev File (n : ℕ) (α : Type) := List (α × Word n)
abbrev Tracks (n : ℕ) (a : Run α) (x : Job α) := Sim (ceiling n) a x id
abbrev OnDisk (n : ℕ) (a : Run (File n α)) (x : Job (Tape α n)) :=
  Sim (ceiling n) a x (fun t => (t : Multiset (α × Word n)))

/-- A low-bit copy, implemented by adding zero. -/
def put (n x : ℕ) : Line n :=
  ⟨(ripple (digits n) x 0 0).out,.strip (move n)⟩

def add (x y : Line n) : Line n :=
  ⟨(addBits x.out y.out).out,.keep (.keep x.log y.log) (.strip (move n))⟩

def mul (x y : Line n) : Line n :=
  ⟨(shiftAdd (digits n) x.out y.out.val).out,
    .keep (.keep x.log y.log) (.strip (control n + mulFee n))⟩

def save (n : ℕ) (x : Run α) (f : α → Run β) : Run β :=
  let y := f x.out
  ⟨y.out,.keep (.keep x.log y.log) (.strip (control n))⟩

theorem put_sim (n x : ℕ) : Tracks n (put n x) (lit n x) := by
  refine ⟨?_,Paid.strip (move_le n)⟩
  simp only [put,id,lit,(ripple_spec ..).1,Nat.add_zero]
  exact (congrArg (fun a : ℕ => (a : Word n)) (ZMod.val_natCast (limit n) x).symm).trans
    (ZMod.natCast_zmod_val _)

variable {a b : Line n} {x y : Wire n}

theorem add_sim (h : Tracks n a x) (k : Tracks n b y) :
    Tracks n (add a b) (plus x y) := by
  have e : a.out = x.out := h.1
  have f : b.out = y.out := k.1
  exact ⟨by simp only [add,id,plus,addBits_out,e,f],
    (h.2.keep k.2).keep (.strip (move_le _))⟩

theorem mul_sim (h : Tracks n a x) (k : Tracks n b y) :
    Tracks n (mul a b) (times x y) := by
  have e : a.out = x.out := h.1
  have f : b.out = y.out := k.1
  refine ⟨?_,(h.2.keep k.2).keep (.strip (by unfold ceiling move; omega))⟩
  exact (mulBits_spec a.out b.out).1.trans (congrArg₂ (· * ·) e f)

theorem save_sim {a : Run α} {x : Job β} {v : α → β} {w : γ → δ}
    {f : α → Run γ} {g : β → Job δ} (h : Sim (ceiling n) a x v)
    (k : Sim (ceiling n) (f a.out) (g (v a.out)) w) :
    Sim (ceiling n) (save n a f) (retain x g) w := by
  rw [h.1] at k
  exact ⟨k.1,(h.2.keep k.2).keep (.strip (control_le n))⟩

def foldAdd : List (Word n) → Word n
  | [] => 0
  | w :: ws => (addBits w (foldAdd ws)).out

theorem foldAdd_eq (xs : List (Word n)) : foldAdd xs = xs.sum := by
  induction xs <;> simp_all [foldAdd,addBits_out]

/-- The pairs carry the iteration variable so the write pass does
not have to regenerate the keys. -/
def collect (xs : List α) (f : α → Line n) : Run (File n α) :=
  let jobs := xs.map fun i => (i,f i)
  ⟨jobs.map (fun p => (p.1,p.2.out)),
    batch (control n) (control n) (fun p => p.2.log) jobs⟩

def total (xs : List α) (f : α → Line n) : Line n :=
  let jobs := xs.map f
  ⟨foldAdd (jobs.map Run.out),batch (move n) (control n) Run.log jobs⟩

theorem batch_map {l : List α} (g : α → β) (f : β → Plan) (s i : ℕ) :
    batch s i f (l.map g) = batch s i (fun a => f (g a)) l := by
  induction l <;> simp_all [batch]

def Enumerates (l : List α) (S : Finset α) := (l : Multiset α) = S.val

theorem Enumerates.mem {l : List α} {S : Finset α} (h : Enumerates l S) {a : α} :
    a ∈ l ↔ a ∈ S := by
  change a ∈ (l : Multiset α) ↔ a ∈ S.val
  rw [show (l : Multiset α) = S.val from h]

theorem collect_sim {xs : List α} {S : Finset α} (e : Enumerates xs S)
    {f : α → Line n} {g : α → Wire n} (h : ∀ a ∈ S, Tracks n (f a) (g a)) :
    OnDisk n (collect xs f) (write S g) := by
  constructor
  · simp only [collect,write,Multiset.map_map,List.map_map]
    rw [← show (xs : Multiset α) = S.val from e,Multiset.map_coe]
    apply congrArg (fun l : File n α => (l : Multiset (α × Word n)))
    exact List.map_congr_left fun a ha =>
      congrArg (fun w => (a,w)) (show (f a).out = (g a).out from (h a (e.mem.mp ha)).1)
  · simp only [collect,write,batch_map,Multiset.map_map]
    rw [← show (xs : Multiset α) = S.val from e]
    exact batch_paid (control_le n) (control_le n) _ _ xs fun a ha => (h a (e.mem.mp ha)).2

theorem total_sim {xs : List α} {S : Finset α} (e : Enumerates xs S)
    {f : α → Line n} {g : α → Wire n} (h : ∀ a ∈ S, Tracks n (f a) (g a)) :
    Tracks n (total xs f) (reduce S g) := by
  constructor
  · simp only [total,reduce,foldAdd_eq,id,Multiset.map_map,List.map_map]
    rw [← show (xs : Multiset α) = S.val from e,Multiset.map_coe,Multiset.sum_coe]
    exact congrArg List.sum (List.map_congr_left fun a ha => (h a (e.mem.mp ha)).1)
  · simp only [total,reduce,batch_map,Multiset.map_map]
    rw [← show (xs : Multiset α) = S.val from e]
    exact batch_paid (move_le n) (control_le n) _ _ xs fun a ha => (h a (e.mem.mp ha)).2

/-- Compare unary fields by simultaneously advancing two heads. -/
def same : ℕ → ℕ → Bool
  | 0,0 => true
  | i+1,j+1 => same i j
  | _,_ => false

theorem same_iff (i j : ℕ) : same i j = true ↔ i = j := by
  induction i generalizing j with
  | zero => cases j <;> simp [same]
  | succ i ih => cases j <;> simp [same,ih]

structure Compare (α : Type) where
  check : α → α → Bool
  spec : ∀ a b, check a b = true ↔ a = b

def natural : Compare ℕ := ⟨same,same_iff⟩

def both (r : Compare α) (s : Compare β) : Compare (α × β) :=
  ⟨fun a b => r.check a.1 b.1 && s.check a.2 b.2,fun a b => by
    simp only [Bool.and_eq_true,r.spec,s.spec,Prod.ext_iff]⟩

def locate (r : Compare α) (t : File n α) (k : α) : Line n :=
  let words := t.map fun p => if r.check p.1 k then p.2 else 0
  ⟨foldAdd words,.strip ((t.length+1)*move n)⟩

theorem locate_sim [DecidableEq α] (r : Compare α) (t : File n α) (k : α) :
    Tracks n (locate r t k) (fetch (n := n) t k) := by
  constructor
  · simp only [locate,id,fetch,Multiset.map_coe,Multiset.sum_coe,foldAdd_eq,r.spec]
  · simp only [Paid,locate,fetch,Plan.cost,fixed,Multiset.coe_card]
    rw [Nat.mul_comm (t.length+1)]
    exact ⟨Nat.mul_le_mul_right _ (move_le n),Nat.mul_le_mul_right _ (move_le n)⟩

end PolyspacePoset.Serial
