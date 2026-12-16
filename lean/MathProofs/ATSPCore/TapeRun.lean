import MathProofs.ATSPCore.TapeBudget
import MathProofs.ATSPCore.StructuredTime

/-! Optimization from an actual bit list. The mathematical network,
its costs and its encoding witness appear only in the correctness statement. -/
namespace ATSPCore.Tape
open Circuit Meter
variable {V I J : Type} {b n k m : ℕ}

noncomputable section
open Emit Finset
open scoped Classical
variable {L : ℕ} [Fintype V] [Fintype I]
local notation "N₀" => Fintype.card V
local notation "A₀" => Fintype.card I
variable (v : Emit.Order V) (a : Emit.Order I)

def loadInput (b : ℕ) (l : List Bool) :=
  (collect v a b l).seq (readCap N₀ A₀ b) fun x =>
    let y := prepare x
    (⟨(subsetOf fun i => x (.inr (.inl i)),unpackData y.value),
      y.ticks,y.peak⟩ : Run (Finset V × Packet V I b))

def run (c : Kit V I b L) (l : List Bool) :=
  (loadInput v a b l).seq (setupCost N₀ A₀ b) fun r => optimize c r.2 r.1

def semantic (d : Table V I) (h : Small d b) :=
  fitted (Table.job d h) (Table.S d) (Table.E d) (Table.D d) (Table.exception_fit d h)

theorem load_ok (d : Table V I) (h : Small d b) (sz : (writeTable v a d).length ≤ b) :
    let r := loadInput v a b (writeTable v a d)
    r.value = (Table.S d,(semantic d h).packet) ∧
      r.ticks ≤ setupCost N₀ A₀ b ∧ r.peak ≤ setupCost N₀ A₀ b := by
  obtain ⟨e,t,p⟩ := collect_ok v a d h sz
  obtain ⟨q,_,u,z⟩ := prepare_ok (Table.job d h) (Table.S d) (Table.E d)
    (Table.D d) (Table.exception_fit d h)
  simp only [loadInput,Run.seq,e,q]
  refine ⟨?_,Nat.add_le_add t u,max_le (p.trans (Nat.le_add_right ..))
    (Nat.add_le_add_left z _)⟩
  change (subsetOf (vector (Table.S d)),_) = _
  rw [unpack]
  rfl

def Solved (d : Table V I) (r : Run (Scalar (outWidth N₀ b))) (rate : ℚ) (p : ℕ) :=
  (∃ z, Minimum (Table.w d) z ∧ Safe (outWidth N₀ b) z ∧ r.value = packed _ z) ∧
  (r.ticks : ℚ) ≤ rate*p ∧ r.peak + (programSize N₀ A₀ b + prepCode N₀ A₀ b) ≤ p

omit [Fintype V] [Fintype I] in
lemma joined {x y t c f g : ℕ} (p : x ≤ t) (s : y+c ≤ g) (h : t+f+g ≤ k) :
    max x (t+y) + (c+f) ≤ k := by omega

omit [Fintype V] [Fintype I] in
lemma seq_result {X Y : Type} {r : Run X} {x : X} (f : X → Run Y) (P : Y → Prop)
    {c t g fee : ℕ} {R : ℚ} (pos : 1 ≤ R) (cap : t+fee+g ≤ k)
    (e : r.value = x) (u : r.ticks ≤ t) (p : r.peak ≤ t)
    {s y : Run Y} (hf : f x = s) (hy : y = r.seq t f)
    (ok : P s.value ∧ (s.ticks : ℚ) ≤ R*g ∧ s.peak + c ≤ g) :
    P y.value ∧ (y.ticks : ℚ) ≤ R*k ∧ y.peak + (c+fee) ≤ k := by
  obtain ⟨value,work,space⟩ := ok
  simp only [hy,Run.seq,e,hf]
  refine ⟨value,?_,joined p space cap⟩
  rw [Nat.cast_add]
  have cast : (r.ticks : ℚ) ≤ t := Nat.cast_le.mpr u
  have s := cast.trans (le_mul_of_one_le_left (by positivity) pos)
  apply (add_le_add s work).trans
  rw [← mul_add,← Nat.cast_add]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (by omega)) (le_trans (by norm_num) pos)

theorem use_job (j : Job V I b) (S : Finset V) (c : Kit V I b L) (d : Table V I)
    (r : Run (Finset V × Packet V I b)) {R : ℚ} {g : ℕ} (pos : 1 ≤ R)
    (cap : setupCost N₀ A₀ b + prepCode N₀ A₀ b + g ≤ k)
    (e : r.value = (S,j.packet)) (t : r.ticks ≤ setupCost N₀ A₀ b) (p : r.peak ≤ setupCost N₀ A₀ b)
    (ok : PricedRun j S c (Table.w d) R g) :
    Solved (b := b) d (r.seq (setupCost N₀ A₀ b) fun q => optimize c q.2 q.1) R k := by
  refine seq_result (r := r) (t := setupCost N₀ A₀ b)
    (x := (S,j.packet)) (c := programSize N₀ A₀ b) (fee := prepCode N₀ A₀ b) (g := g)
    (fun q : Finset V × Packet V I b => optimize c q.2 q.1)
    (fun x => ∃ z, Minimum (Table.w d) z ∧ Safe (outWidth N₀ b) z ∧ x = packed _ z)
    (s := optimize c j S)
    (y := r.seq (setupCost N₀ A₀ b) fun q => optimize c q.2 q.1)
    pos cap e t p rfl rfl ok

theorem transfer {d : Table V I} (c : Kit V I b L) (h : Small d b) (sz : (writeTable v a d).length ≤ b)
    {R : ℚ} (pos : 1 ≤ R)
    (ok : PricedRun (semantic d h) (Table.S d) c (Table.w d) R
      (budget N₀ A₀ b L (univ \ Table.S d).card))
    (cap : capacity N₀ A₀ b L (univ \ Table.S d).card ≤ k) :
    Solved (b := b) d (run v a c (writeTable v a d)) R k := by
  obtain ⟨e,t,p⟩ := load_ok v a d h sz
  exact use_job (semantic d h) (Table.S d) c d _ pos cap e t p ok

end

end ATSPCore.Tape
