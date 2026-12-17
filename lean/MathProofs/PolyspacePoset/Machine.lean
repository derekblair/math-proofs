import MathProofs.PolyspacePoset.Traffic
import Mathlib.Data.ZMod.Basic

/-! The bounded arithmetic machine. Values, elapsed slots and live slots
are separate. Local computations may keep all temporaries until their
caller returns. The exponential traversals use stack discipline instead.
The two resource components are observables of the semantics. -/

namespace PolyspacePoset.Machine

open Finset

variable {α β : Type} {n : ℕ}

/-- The residue ring uses a power of two. -/
abbrev Word (n : ℕ) := ZMod (limit n)

instance (n : ℕ) : NeZero (limit n) := ⟨Nat.ne_of_gt (limit_pos n)⟩

structure Cost where
  time : ℕ
  live : ℕ
  le : live ≤ time

def unit : Cost := ⟨1,1,le_rfl⟩

def together (a b : Cost) : Cost :=
  ⟨a.time+b.time, a.live+b.live, Nat.add_le_add a.le b.le⟩

/-- The second subcomputation starts after the first workspace is freed. -/
def reuse (a b : Cost) : Cost :=
  ⟨a.time+b.time, max a.live b.live, max_le
    (a.le.trans (Nat.le_add_right ..)) (b.le.trans (Nat.le_add_left ..))⟩

structure Job (β : Type) where
  out : β
  cost : Cost

abbrev Wire (n : ℕ) := Job (Word n)

def lit (n x : ℕ) : Wire n := ⟨x,unit⟩

def plus (x y : Wire n) : Wire n :=
  ⟨x.out+y.out,together (together x.cost y.cost) unit⟩

def times (x y : Wire n) : Wire n :=
  ⟨x.out*y.out,together (together x.cost y.cost) unit⟩

def retain (x : Job α) (f : α → Job β) : Job β :=
  let y := f x.out
  ⟨y.out, together (together x.cost y.cost) unit⟩

def bill (cs : Multiset Cost) : Cost :=
  ⟨(cs.map Cost.time).sum + cs.card + 1, (cs.map Cost.live).sum + cs.card + 1, by
    have h : (cs.map Cost.live).sum ≤ (cs.map Cost.time).sum := by
      induction cs using Multiset.induction_on with
      | empty => simp
      | cons c cs ih => simpa only [Multiset.map_cons,Multiset.sum_cons] using Nat.add_le_add c.le ih
    omega⟩

/-- Evaluate each body once. Charge one iteration slot per item,
one slot for setup, and all the body costs. -/
def reduce (S : Finset α) (f : α → Wire n) : Wire n :=
  let t := S.val.map f
  ⟨(t.map Job.out).sum,bill (t.map Job.cost)⟩

abbrev Tape (α : Type) (n : ℕ) := Multiset (α × Word n)

def write (S : Finset α) (f : α → Wire n) : Job (Tape α n) :=
  let t := S.val.map fun a => (a,f a)
  ⟨t.map (fun p => (p.1,p.2.out)),bill (t.map fun p => p.2.cost)⟩

/-- Directly addressed records can also be read by a linear search.
Here every key and every record access is charged. -/
def fetch [DecidableEq α] (t : Tape α n) (x : α) : Wire n :=
  ⟨(t.map fun p => if p.1 = x then p.2 else 0).sum,⟨t.card+1,t.card+1,le_rfl⟩⟩

def encode (n : ℕ) (t : Multiset (α × ℕ)) : Tape α n :=
  t.map (fun p => (p.1,p.2))

theorem reduce_out (S : Finset α) (f : α → Wire n) :
    (reduce S f).out = ∑ a ∈ S, (f a).out := by
  simp only [reduce,Multiset.map_map]
  rfl

theorem write_out (S : Finset α) (f : α → Wire n) (g : α → ℕ)
    (h : ∀ a ∈ S, (f a).out = (g a : Word n)) :
    (write S f).out = encode n (cache S g) := by
  simp only [write,encode,cache,Multiset.map_map]
  apply Multiset.map_congr rfl
  intro a ha
  simp only [Function.comp_apply,h a ha]

theorem fetch_out [DecidableEq α] (t : Multiset (α × ℕ)) (x : α) :
    (fetch (encode n t) x).out = (lookup t x : Word n) := by
  induction t using Multiset.induction_on with
  | empty => simp [fetch,encode,lookup]
  | cons p t ih =>
    simp only [fetch,encode,lookup,Multiset.map_cons,Multiset.sum_cons,Nat.cast_add] at ih ⊢
    rw [ih]
    split <;> simp

theorem reduce_cast (S : Finset α) (f : α → Wire n) (g : α → ℕ)
    (h : ∀ a ∈ S, (f a).out = (g a : Word n)) :
    (reduce S f).out = (↑(∑ a ∈ S, g a) : Word n) := by
  rw [reduce_out,Nat.cast_sum]
  exact sum_congr rfl h

/-- A simultaneous time and live allocation bound. -/
def Within (x : Job α) (t s : ℕ) := x.cost.time ≤ t ∧ x.cost.live ≤ s

def localCost (x : Job α) (t : ℕ) := x.cost.time ≤ t

theorem local_within {x : Job α} {t : ℕ} (h : localCost x t) : Within x t t :=
  ⟨h,x.cost.le.trans h⟩

def loop (a b : ℕ) := a*b+a+1

theorem bill_eq (S : Finset α) (f : α → Job β) :
    (bill (S.val.map fun a => (f a).cost)).time =
      (∑ a ∈ S, (f a).cost.time) + S.card + 1 ∧
    (bill (S.val.map fun a => (f a).cost)).live =
      (∑ a ∈ S, (f a).cost.live) + S.card + 1 := by
  simp only [bill,Multiset.map_map,Multiset.card_map]
  exact ⟨rfl,rfl⟩

theorem sum_le_loop {S : Finset α} {k b : ℕ} (hk : S.card ≤ k) {f : α → ℕ}
    (hf : ∀ i ∈ S, f i ≤ b) : (∑ i ∈ S, f i) + S.card + 1 ≤ loop k b := by
  have h : ∑ i ∈ S, f i ≤ S.card*b := by
    simpa using (sum_le_sum (s := S) (f := f) (g := fun _ => b) hf)
  exact Nat.add_le_add_right (Nat.add_le_add (h.trans (Nat.mul_le_mul_right _ hk)) hk) _

theorem reduce_bound {S : Finset α} {k t s : ℕ} (hk : S.card ≤ k) {f : α → Wire n}
    (hf : ∀ i ∈ S, Within (f i) t s) :
    Within (reduce S f) (loop k t) (loop k s) := by
  have h : (reduce S f).cost = bill (S.val.map fun a => (f a).cost) := by
    simp only [reduce,Multiset.map_map]; rfl
  rw [Within,h,(bill_eq S f).1,(bill_eq S f).2]
  exact ⟨sum_le_loop hk (fun i hi => (hf i hi).1),sum_le_loop hk (fun i hi => (hf i hi).2)⟩

theorem write_bound {S : Finset α} {k t : ℕ} (hk : S.card ≤ k) {f : α → Wire n}
    (hf : ∀ i ∈ S, localCost (f i) t) :
    localCost (write S f) (loop k t) := by
  have h : (write S f).cost = bill (S.val.map fun a => (f a).cost) := by
    simp only [write,Multiset.map_map]; rfl
  rw [localCost,h,(bill_eq S f).1]
  exact sum_le_loop hk hf

theorem reduce_local {S : Finset α} {k t : ℕ} (hk : S.card ≤ k) {f : α → Wire n}
    (hf : ∀ i ∈ S, localCost (f i) t) :
    localCost (reduce S f) (loop k t) :=
  (reduce_bound hk (fun i hi => local_within (hf i hi))).1

theorem mul_bound {a b : Wire n} {i j : ℕ} (ha : localCost a i) (hb : localCost b j) :
    localCost (times a b) (i+j+1) :=
  Nat.add_le_add_right (Nat.add_le_add ha hb) _

theorem add_bound {a b : Wire n} {i j : ℕ} (ha : localCost a i) (hb : localCost b j) :
    localCost (plus a b) (i+j+1) :=
  Nat.add_le_add_right (Nat.add_le_add ha hb) _

theorem lit_bound (n x : ℕ) : localCost (lit n x) 1 := le_rfl

theorem local_mono {x : Job β} {t s : ℕ} (h : localCost x t) (hs : t ≤ s) :
    localCost x s := Nat.le_trans h hs

theorem retain_bound {x : Job α} {f : α → Job β} {t s u v : ℕ}
    (h : Within x t s) (hf : Within (f x.out) u v) :
    Within (retain x f) (t+u+1) (s+v+1) :=
  ⟨Nat.add_le_add_right (Nat.add_le_add h.1 hf.1) _,Nat.add_le_add_right (Nat.add_le_add h.2 hf.2) _⟩

end PolyspacePoset.Machine
