import MathProofs.HasseJump.CountBatch
import MathProofs.HasseJump.RankMagnitude

/-! # Terms for a signed separator row

Start with a weak order of the current bag. Follow the two transfers in
the same order as the signed table. A rejected step contributes no pair.
The continuation receives the merged row and the accumulated sign.
-/

namespace HasseJump.CountProgram.Builder
open Finset Sheets SignedBags Frontier URMTreewidth
open scoped Classical
noncomputable section

abbrev Sink := Row → ℤ → Line

variable {V : Type} [DecidableEq V] {p : Plan}

def via (b c : List V) (s t : Row) (d : ℤ) (k : Sink) : Line :=
  let i := overlap b c
  let l := (project b i s.1).g
  if l = (project c i t.1).g then
    let r := expand i b (project c i t.1) s.1.g
    if compat s.1 r then k (merge s.1 r,s.2+t.2) (d * polarity l.toFinset.card) else []
  else []

private theorem via_spec (b c : List V) (s t : Row) (k : Sink) (g : Test)
    (a d : ℤ) (hd : |d| = 1)
    (ok : ∀ u e, |e| = 1 → Denotes p (k u e) (e * (a * g u.1 u.2))) :
    Denotes p (via b c s t d k)
      (d * (a * transfer b c (overlap b c) g s.1 s.2 t.1 t.2)) := by
  simp only [via,transfer,pass]
  split
  · split
    · rw [mul_left_comm a (polarity _),← mul_assoc]
      apply ok
      rw [abs_mul,hd,one_mul,polarity,abs_pow,abs_neg,abs_one,one_pow]
    · simp only [mul_zero]
      exact zero _
  · simp only [mul_zero]
    exact zero _

def visit (b c : List V) (xs : List Row) (k : Row → Sink) : Sink :=
  fun s d => xs.flatMap fun t => via b c s t d (k t)

private theorem visit_spec (b c : List V) (xs : List Row) (v : Row → ℤ)
    (k : Row → Sink) (g : Test) (a : ℤ) (s : Row) (d : ℤ) (hd : |d| = 1)
    (ok : ∀ t ∈ xs, ∀ u e, |e| = 1 → Denotes p (k t u e) (e * ((a*v t) * g u.1 u.2))) :
    Denotes p (visit b c xs k s d)
      (d * (a * Sheets.read (xs.map fun t => (t,v t))
        (transfer b c (overlap b c) g s.1 s.2))) := by
  simp only [visit,Sheets.read,List.map_map,Function.comp_def]
  rw [← mul_assoc d a]
  refine collect xs (fun t => via b c s t d (k t))
    (fun t => v t * transfer b c (overlap b c) g s.1 s.2 t.1 t.2) (d*a) ?_
  intro t ht
  simpa only [mul_assoc] using via_spec b c s t (k t) g (a*v t) d hd (ok t ht)

def selectTerm (a b : Names) (r : Row) : Sink :=
  fun u d => if u = r then term a b d else []

private theorem select_spec {a b : Names} {x y : ℤ} (h : Signed p a x) (j : Signed p b y)
    (r u : Row) (d : ℤ) (hd : |d| = 1) :
    Denotes p (selectTerm a b r u d) (d * ((x*y) * point r u.1 u.2)) := by
  change Denotes p (if u = r then term a b d else [])
    (d * ((x*y) * (if u = r then 1 else 0)))
  split
  · rw [mul_one]
    exact term_spec h j hd
  · rw [mul_zero,mul_zero]
    exact zero _

variable [Fintype V] (rule : Rule V) (w : Weight V)

def orders (b : List V) := (univ : Finset (WeakOrder b.toFinset)).toList

def seed (b : List V) (E : Arcs V) (k : Sink) : Line :=
  (orders b).flatMap fun a =>
    let f := rank a
    let T := tied E f
    if Legal rule E f then
      k (stateOf T b f,SignedDecisions.score w T) (charge a * polarity (cardRel T))
    else []

theorem seed_spec (b : List V) (E : Arcs V) (k : Sink) (g : Test)
    (ok : ∀ u d, |d| = 1 → Denotes p (k u d) (d * g u.1 u.2)) :
    Denotes p (seed rule w b E k) (model rule w b.toFinset b E g) := by
  have sum (f : WeakOrder b.toFinset → Line) (z : WeakOrder b.toFinset → ℤ)
      (h : ∀ a, Denotes p (f a) (z a)) :
      Denotes p ((orders b).flatMap f) (∑ a, z a) := by
    have m := collect (p := p) (orders b) f z 1 (fun a _ => by rw [one_mul]; exact h a)
    unfold orders at m
    rw [one_mul,← List.sum_toFinset _ (nodup_toList _),toList_toFinset] at m
    exact m
  unfold seed model integral
  apply sum
  intro a
  simp only [cell]
  split
  · rw [← mul_assoc]
    apply ok
    simp only [abs_mul,charge,polarity,abs_pow,abs_neg,abs_one,one_pow,one_mul]
  · rw [mul_zero]
    exact zero _

def tipLine (b : List V) (E : Arcs V) (r : Row) :=
  seed rule w b E (selectTerm (1,0) (1,0) r)

theorem tip_spec (base : Keeps [] p) (b : List V) (E : Arcs V) (r : Row) :
    Denotes p (tipLine rule w b E r) (model rule w b.toFinset b E (point r)) := by
  have init : Signed [] (1,0) 1 := ⟨⟨by decide,rfl⟩,⟨by decide,rfl⟩⟩
  have unit := init.keep base
  apply seed_spec
  intro u d hd
  simpa only [one_mul] using select_spec unit unit r u d hd

def forkLine (b c e : List V) (xs ys : List Row) (i j : Row → Names) (r : Row) :=
  seed rule w b noArcs (visit b c xs fun x =>
    visit b e ys fun y => selectTerm (i x) (j y) r)

theorem fork_spec (b c e : List V) (xs ys : List Row) (i j : Row → Names)
    (v z : Row → ℤ) (left : ∀ x ∈ xs, Signed p (i x) (v x))
    (right : ∀ y ∈ ys, Signed p (j y) (z y)) (r : Row) :
    Denotes p (forkLine rule w b c e xs ys i j r)
      (Sheets.attach b e (overlap b e)
        (Sheets.attach b c (overlap b c) (model rule w b.toFinset b noArcs)
          (Sheets.read (xs.map fun x => (x,v x)))) (Sheets.read (ys.map fun y => (y,z y))) (point r)) := by
  let g : Test := fun s a =>
    Sheets.read (ys.map fun y => (y,z y)) (transfer b e (overlap b e) (point r) s a)
  let k := fun x => visit b e ys fun y => selectTerm (i x) (j y) r
  refine seed_spec rule w b noArcs (visit b c xs k)
    (fun s a => Sheets.read (xs.map fun x => (x,v x)) (transfer b c (overlap b c) g s a)) ?_
  intro u d hd
  have step (x : Row) (hx : x ∈ xs) (t : Row) (m : ℤ) (hm : |m| = 1) :
      Denotes p (k x t m) (m * ((1*v x) * g t.1 t.2)) := by
    rw [one_mul]
    exact visit_spec b e ys z (fun y => selectTerm (i x) (j y) r) (point r)
      (v x) t m hm (fun y hy => select_spec (left x hx) (right y hy) r)
  simpa only [one_mul] using visit_spec b c xs v k g 1 u d hd step

end
end HasseJump.CountProgram.Builder
