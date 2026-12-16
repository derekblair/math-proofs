import MathProofs.PolyspacePoset.ProbeRun

/-! Control traffic from initialization through the last return.
Charge every bit probe and a full rewrite of both stores, even
when the transition would only move the head. Also count
serializer visits and emitted bits. Building the local syntax
and internal arithmetic remain outside this charge. -/
namespace PolyspacePoset.Store
open Machine Serial

structure Journey (k : ℕ) where
  now : Online k
  traffic : ℕ
  peak : ℕ

variable {n k w : ℕ}

def footprint (s : Online k) := s.1.length+k

def journey (p : Machine.Matrix n) (s : Online k) : ℕ → Journey k
  | 0 => ⟨s,footprint s,footprint s⟩
  | i+1 =>
    let a := journey p s i
    let b := serialStep p a.now
    ⟨b.1,a.traffic+(1+b.2.1+k+footprint b.1+b.2.2),max a.peak (footprint b.1)⟩

theorem journey_limits (p : Machine.Matrix n) (s : Online k) (t : ℕ)
    (l : ∀ i ≤ t, ((advance p)^[i] s).1.length ≤ w) :
    let z := journey p s t
    z.now = (advance p)^[t] s ∧ z.peak ≤ w+k ∧
    z.traffic ≤ (t+1)*(1+(w+k)+(w+k)+2*(w+k)) := by
  induction t with
  | zero =>
    have h : footprint s ≤ w+k := Nat.add_le_add_right (l 0 le_rfl) _
    exact ⟨rfl,h,by dsimp only [journey]; omega⟩
  | succ t ih =>
    obtain ⟨e,h,c⟩ := ih (fun i hi => l i (by omega))
    obtain ⟨b,a,q⟩ := serial_step p (journey p s t).now
    rw [e] at b a q
    rw [← Function.iterate_succ_apply' (advance p) t s] at b q
    have sz : footprint ((advance p)^[t+1] s) ≤ w+k :=
      Nat.add_le_add_right (l _ le_rfl) _
    have j := a.trans (l t (Nat.le_succ _))
    dsimp only [journey]
    rw [e,b,Nat.succ_mul (t+1)]
    exact ⟨rfl,max_le h sz,Nat.add_le_add c (Nat.add_le_add (Nat.add_le_add (by omega) sz)
      (q.trans (Nat.mul_le_mul_left _ ((Nat.le_add_right ..).trans sz))))⟩

def liveBits (n : ℕ) := stripLimit n+dataLimit n
def trafficFactor (n : ℕ) := (onlineRate n+1)*(1+liveBits n+liveBits n+2*liveBits n) + 2*liveBits n

theorem live_poly : Poly liveBits := strip_poly.add limit_poly

theorem traffic_poly : Poly trafficFactor :=
  let a := (Poly.const 2).mul live_poly
  ((online_poly.add (.const 1)).mul ((((Poly.const 1).add live_poly).add live_poly).add a)).add a

theorem traffic_time {n u t r : ℕ} (tm : (t : ℚ) ≤ onlineRate n * (24889/10000 : ℚ)^n)
    (a : u ≤ (t+1)*(1+liveBits n+liveBits n+2*liveBits n)) (b : r ≤ 2*liveBits n) :
    ((u+r : ℕ) : ℚ) ≤ trafficFactor n * (24889/10000 : ℚ)^n := by
  have h : (1:ℚ) ≤ (24889/10000 : ℚ)^n := one_le_pow₀ (by norm_num)
  calc
    _ ≤ ((t : ℚ)+1)*(1+liveBits n+liveBits n+2*liveBits n)+2*liveBits n := by
      exact_mod_cast Nat.add_le_add a b
    _ ≤ (onlineRate n * (24889/10000 : ℚ)^n + (24889/10000 : ℚ)^n) *
        (1+liveBits n+liveBits n+2*liveBits n)+2*liveBits n*(24889/10000 : ℚ)^n :=
      add_le_add (mul_le_mul_of_nonneg_right (add_le_add tm h) (by positivity))
        (le_mul_of_one_le_right (by positivity) h)
    _ = _ := by unfold trafficFactor; push_cast; ring

def boot (n : ℕ) (bits : Fin (n*n) → Bool) :=
  let z := layout (mainPacket (shape n))
  restrictTo (dataLimit n) (z.send []) (inputBits n bits)

theorem boot_ok (n : ℕ) (bits : Fin (n*n) → Bool) : boot n bits = launch n bits := by
  simp only [boot,(renders _).2.1,List.append_nil]
  rfl

def initialCharge (n : ℕ) := (layout (mainPacket (shape n))).charge

theorem serial_control :
    Poly onlineRate ∧ Poly liveBits ∧ Poly trafficFactor ∧ ∀ (n : ℕ)
    [PartialOrder (Point (shape n))] [DecidableLT (Point (shape n))]
    (bits : Fin (n*n) → Bool), Reads false (inputBits n bits) (shape n) →
    ∃ t : ℕ, let z := journey (shape n) (boot n bits) t
      Result n z.now ∧ z.peak ≤ liveBits n ∧
      (t : ℚ) ≤ onlineRate n * (24889/10000 : ℚ)^n ∧
      ((z.traffic + initialCharge n : ℕ) : ℚ) ≤ trafficFactor n * (24889/10000 : ℚ)^n := by
  refine ⟨online_poly,live_poly,traffic_poly,?_⟩
  intro n _ _ bits pm
  obtain ⟨t,tm,l,r⟩ := online_execution.2.2.2 n bits pm
  obtain ⟨e,h,c⟩ := journey_limits (shape n) (launch n bits) t l
  have sz : (flatten (mainPacket (shape n))).length ≤ stripLimit n := l 0 (Nat.zero_le _)
  have j : initialCharge n ≤ 2*liveBits n :=
    (render_bits _).trans (Nat.mul_le_mul_left _ (sz.trans (Nat.le_add_right ..)))
  refine ⟨t,?_⟩
  rw [boot_ok]
  exact ⟨e.symm ▸ r,h,tm,traffic_time tm c j⟩

end PolyspacePoset.Store
