import MathProofs.DyadicRank.LateCRT
import MathProofs.DyadicRank.Radix

/-! Consume each field answer once, immediately extending the partial
CRT state. Only two long words need to pass between successive moduli.
Accounting fields do not affect either word. -/
namespace DyadicRank.Radix

def stream (b k B : ℕ) (u : ℕ → ℕ × ℕ) : List ℕ → State × ℕ
  | [] => (⟨1,0,0⟩,0)
  | q::qs =>
    let s := stream b k B u qs
    let y := u q
    (step b k B q y.1 s.1,y.2+s.2)

theorem stream_eq (b k B : ℕ) (u : ℕ → ℕ × ℕ) (qs : List ℕ) :
    stream b k B u qs =
      (accumulate b k B (fun q => (u q).1) qs,(qs.map (fun q => (u q).2)).sum) := by
  induction qs with
  | nil => rfl
  | cons q qs ih => simp only [stream,ih,accumulate,List.map_cons,List.sum_cons]

def output (b k B : ℕ) (u : ℕ → ℕ × ℕ) (qs : List ℕ) :=
  let s := stream b k B u qs
  let t := Wide.finish k B s.1.value
  (t.1,s.2+(s.1.columns+t.2))

theorem output_eq (b k B : ℕ) (u : ℕ → ℕ × ℕ) (qs : List ℕ) :
    let r := recover b k B (fun q => (u q).1) qs
    output b k B u qs = (r.1,(qs.map (fun q => (u q).2)).sum+r.2) := by
  simp only [recover,output,stream_eq]

end DyadicRank.Radix

noncomputable section
namespace DyadicRank.WordSieve
open Sieve
variable {n : ℕ} {a : Arena.Image n} {N : Route.Input n} {o : Order (Fin n)}

def wide (n M p : ℕ) := bits n M p * rounds n M p + 1

theorem fits (e : Arena.Ready o N a) (M p : ℕ) :
    (primesFor a o M p).prod < 2^wide n M p := by
  have ht (q : ℕ) (hq : q ∈ primesFor a o M p) : q ≤ 2^bits n M p :=
    (Nat.le_pow_clog (by decide) _).trans
      (Nat.pow_le_pow_right (by decide) (bits_le e _ _ _ hq))
  have he := (Radix.product_fits _ _ ht).trans (Nat.pow_le_pow_right (by decide : 0 < 2)
    (Nat.mul_le_mul_left _ (length_le a o M p)))
  rw [wide,pow_succ]
  have hh : 0 < 2^(bits n M p * rounds n M p) := by positivity
  omega

def solve (a : Arena.Image n) (o : Order (Fin n)) (R M : ℕ)
    (u v : Weight (Fin n)) {p : ℕ} (w : Fin p → Weight (Fin n)) :=
  Radix.output (bits n M p) (wide n M p) (bound n M p)
    (trial a o R M u v w) (primesFor a o M p)

def unitPrice (n M p : ℕ) :=
  columns (bits n M p) n M p + Radix.fee (bits n M p) (wide n M p)

theorem solve_eq (e : Arena.Ready o N a) (R M : ℕ)
    (u v : Weight (Fin n)) {p : ℕ} (w : Fin p → Weight (Fin n))
    (hu : small M u) (hv : small M v) (hw : ∀ i, small M (w i)) :
    solve a o R M u v w = (answer a o R M u v w,
      (primesFor a o M p).length * unitPrice n M p + wide n M p) := by
  let t := trial a o R M u v w
  let us := fun q => ((t q).1 : ZMod q)
  let ps := primesFor a o M p
  have hh := moduli_spec _ (bound n M p) (Arena.avoid_pos a o)
  have he (q : ℕ) (hq : q ∈ ps) : q.Prime ∧ q ≤ 2^bits n M p ∧ (t q).1 = (us q).val := by
    obtain ⟨hp,hg⟩ := hh.2.2.1 q hq
    let : Fact q.Prime := ⟨hp⟩
    refine ⟨hp,(Nat.le_pow_clog (by decide) _).trans
      (Nat.pow_le_pow_right (by decide) (bits_le e M p q hq)),?_⟩
    simp only [us,t,trial_spec e R M u v w hu hv hw q hp hg,ZMod.natCast_zmod_val]
  have hr := Radix.recover_spec (bits n M p) (wide n M p) (bound n M p) us
    (fun q => (t q).1) ps hh.2.1 he hh.2.2.2 (fits e M p)
  rw [solve,Radix.output_eq]
  change ((Radix.recover _ _ _ _ _).1,charged a o R M u v w+(Radix.recover _ _ _ _ _).2) = _
  rw [hr,charged_eq e R M u v w hu hv hw]
  change (answer a o R M u v w, _ + (ps.length*_+_)) = _
  rw [unitPrice,Nat.mul_add,add_assoc]

theorem solve_spec (e : Arena.Ready o N a) (hn : ∀ x, x ∉ N x) (R M : ℕ)
    (u v : Weight (Fin n)) {p : ℕ} (w : Fin p → Weight (Fin n)) (hm : 1 ≤ M)
    (hu : small M u) (hv : small M v) (hw : ∀ i, small M (w i)) :
    (solve a o R M u v w).1 = labeled o N R M u v w ∧
    (solve a o R M u v w).2 ≤ rounds n M p * unitPrice n M p + wide n M p := by
  rw [solve_eq e R M u v w hu hv hw,answer_eq e hn R M u v w hm hu hv hw]
  exact ⟨rfl,Nat.add_le_add_right (Nat.mul_le_mul_right _ (length_le a o M p)) _⟩

end DyadicRank.WordSieve
