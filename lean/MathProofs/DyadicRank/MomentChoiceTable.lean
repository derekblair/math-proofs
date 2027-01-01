import MathProofs.DyadicRank.MomentChoiceClamp

/-! A bottom-up array of k+1 prices per node, before any enumeration
of tuples. The only information read from a fork is its number of IDs. -/
noncomputable section
namespace DyadicRank.MomentChoice
open Finset
open MomentKey (Plan Ready plan palette palette_spec books ready)
open MomentLocal (letters mass root)
open Route (Input)
variable {n d : ℕ} {N : Input n} {vs : List (Fin n)} {P : ℕ → MomentKey.Book n}

theorem keys (h : Ready N P (d+1) vs) (hn : vs.Nodup) :
    (MomentKey.scan (P 0) vs).items.toFinset.card = letters N vs := by
  obtain ⟨hl,hr⟩ := h.split hn
  have hu := (h 0 (Nat.succ_pos d)).1
  obtain ⟨_,hv,he⟩ := palette_spec hl hr (MomentLevel.halves_union vs)
    ({true} : Finset Bool) {false}
  let S := palette (MomentKey.scan (P 0) vs).items.toFinset ({true} : Finset Bool) {false}
  have hi : (S.image (P 0).read).card = S.card := by
    apply card_image_iff.mpr
    intro a ha b hb
    exact hu a (hv a ha) b (hv b hb)
  unfold S at hi
  rw [he] at hi
  simpa [palette,MomentShore.colors,letters,MomentObstruction.alphabet,MomentTrace.rows]
    using hi.symm

def table (k t : ℕ) : Plan n → Array ℕ
  | .tip _ => Array.replicate (k+1) (min t 1)
  | .fork _ S l r =>
    let x := table k t l
    let y := table k t r
    Array.ofFn fun i : Fin (k+1) =>
      let a := i.val
      let j := a-1
      joinRow t (S.card ^ MomentTrace.extra j) x[a]! y[a]! x[j]! y[j]!

theorem read_row {k : ℕ} (f : Fin (k+1) → ℕ) {a : ℕ} (ha : a ≤ k) :
    (Array.ofFn f)[a]! = f ⟨a,Nat.lt_succ_of_le ha⟩ := by
  rw [getElem!_pos _ _ (by simpa using Nat.lt_succ_of_le ha)]
  simp

theorem table_correct (k t : ℕ) (h : Ready N P d vs) (hn : vs.Nodup) {a : ℕ} (ha : a ≤ k) :
    (table k t (plan d vs P).1)[a]! = min t (mass N d vs a) := by
  induction d generalizing vs P a with
  | zero =>
    simp only [plan,table,mass]
    rw [getElem!_pos _ _ (by simpa using Nat.lt_succ_of_le ha)]
    simp
  | succ d ih =>
    obtain ⟨hx,hy⟩ := h.children hn
    obtain ⟨hl,hr,_⟩ := shores hn
    have hj := (Nat.sub_le a 1).trans ha
    simp only [plan,table]
    rw [read_row _ ha]
    simp only [keys h hn,ih hx hl ha,ih hy hr ha,ih hx hl hj,ih hy hr hj,joinRow_eq,mass]

def measure (o : Order (Fin n)) (N : Input n) (p t : ℕ) :=
  (table (2+p) t (plan (depth o) o.vertices (books o N)).1)[2+p]!

theorem measure_eq (o : Order (Fin n)) (N : Input n) (p t : ℕ) :
    measure o N p t = min t (root o N p) :=
  table_correct (2+p) t (ready o N) o.nodup le_rfl

end DyadicRank.MomentChoice
