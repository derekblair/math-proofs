import MathProofs.ATSPCore.Unit
import MathProofs.ATSPCore.Evaluation

/-! Sequential composition of bit operations. A child returns a tagged
scalar. The first result occupies exactly b+2 bits while its sibling
runs. Each circuit result is copied out before its local wires die. -/
noncomputable section
namespace ATSPCore.Circuit
open Word Finset
open scoped Classical

variable {b : ℕ} {x y : Option ℤ} {a d : Run (Scalar b)} {t u p q : ℕ}

structure Models (a : Run (Scalar b)) (x : Option ℤ) (ticks space : ℕ) : Prop where
  value : a.value = packed b x
  safe : Safe b x
  work : a.ticks ≤ ticks
  liveBits : a.peak ≤ space

lemma Models.mono (h : Models a x t p) (ht : t ≤ u) (hp : p ≤ q) :
    Models a x u q := ⟨h.value,h.safe,h.work.trans ht,h.liveBits.trans hp⟩

lemma Models.pre (h : Models a x t p) (n m : ℕ) :
    Models (Run.pre n m a) x (n+t) (m+p) :=
  ⟨h.value,h.safe,Nat.add_le_add_left h.work _,Nat.add_le_add_left h.liveBits _⟩

def literal (b : ℕ) (x : Option ℤ) : Run (Scalar b) := ⟨packed b x,b+2,b+2⟩

lemma literal_ok (h : Safe b x) : Models (literal b x) x (b+2) (b+2) :=
  ⟨rfl,h,le_rfl,le_rfl⟩

lemma missing_ok (b : ℕ) : Models (literal b none) none (b+2) (b+2) :=
  literal_ok (safe_zero b)

def joinNet (c : UnitNet b) (a d : Run (Scalar b)) :=
  a.seq (b+2) fun x => d.seq (b+2) fun y => applyNet c x y

lemma Models.join {c : UnitNet b} {f : Option ℤ → Option ℤ → Option ℤ}
    (ha : Models a x t p) (hd : Models d y u q) (size : c.ops.length ≤ scalarGates b)
    (ok : Performs c f) (safe : Safe b (f x y)) :
    Models (joinNet c a d) (f x y) (t+u+scalarTicks b)
      (max p q + 2*(b+2)+scalarTicks b) := by
  have z := scalar_bill size a.value d.value
  have ta := ha.work
  have td := hd.work
  have pa := ha.liveBits
  have pd := hd.liveBits
  refine ⟨?_,safe,?_,?_⟩
  · change (applyNet c a.value d.value).value = _
    rw [ha.value,hd.value]
    exact ok _ _ ha.safe hd.safe
  · simp only [joinNet,Run.seq]; omega
  simp only [joinNet,Run.seq]; omega

lemma Models.best (ha : Models a x t p) (hd : Models d y u q) (c : Arithmetic b) :
    Models (joinNet c.least a d) (better x y) (t+u+scalarTicks b)
      (max p q + 2*(b+2)+scalarTicks b) := by
  refine ha.join hd c.minSize c.minima ?_
  rw [prefer_spec]
  split
  · exact ha.safe
  exact hd.safe

def unitCost (b : ℕ) := 2*(b+2)+scalarTicks b

variable {V : Type} (c : Arithmetic b)

def fold (l : List V) (f : V → Run (Scalar b)) :=
  l.foldr (fun v d => joinNet c.least (f v) d) (literal b none)

theorem fold_bound (S : Finset V) (f : V → Run (Scalar b)) (z : V → Option ℤ)
    (h : ∀ v ∈ S, Models (f v) (z v) t p) :
    Models (fold c S.toList f) (Word.best S z)
      ((S.card+1)*unitCost b + S.card*t) ((S.card+1)*unitCost b + p) := by
  suffices all : ∀ l : List V, (∀ v ∈ l, Models (f v) (z v) t p) →
      Models (fold c l f) (l.foldr (fun v d => better (z v) d) none)
        ((l.length+1)*unitCost b + l.length*t) ((l.length+1)*unitCost b + p) by
    simpa only [length_toList,Word.best] using all S.toList (fun v hv => h v (mem_toList.mp hv))
  intro l hl
  induction l with
  | nil =>
    apply (missing_ok b).mono <;> simp only [List.length_nil,zero_mul,zero_add,one_mul,add_zero,
      unitCost] <;> omega
  | cons v l ih =>
    have a := (hl v (List.mem_cons_self ..)).best
      (ih (fun u hu => hl u (List.mem_cons_of_mem _ hu))) c
    apply a.mono <;> rw [List.length_cons,Nat.succ_mul (l.length+1)] <;>
      simp only [Nat.succ_mul,unitCost] <;> omega

end ATSPCore.Circuit
