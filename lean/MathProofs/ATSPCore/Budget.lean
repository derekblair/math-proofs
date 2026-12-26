import MathProofs.ATSPCore.PolyPrograms

/-! One exponent for all dimensions. The size parameter majorizes
number of labels, number of ports and the signed input width. Depth has
already been clamped. The working charge includes the numeric loops. -/
noncomputable section
namespace ATSPCore.Meter
open Finset Circuit
open scoped Classical
variable {V I X Y : Type} {b L k m n a t u p q w : ℕ}

structure Sizes where
  n : ℕ
  a : ℕ
  b : ℕ
  L : ℕ
  m : ℕ
  N : ℕ
  labels : n ≤ N
  ports : a ≤ N
  width : b ≤ N
  depth : L ≤ n
  outside : m ≤ n

def budget (n a b L m : ℕ) :=
  let k := Nat.clog 2 ((L+2)*m)
  workCap n a b L k + fallCap n b + programSize n a b +
    ledger n a L + (outWidth n b+2)

theorem polynomial : ∃ e : ℕ, ∀ n a b L m N : ℕ, n ≤ N → a ≤ N → b ≤ N → L ≤ n → m ≤ n →
    budget n a b L m ≤ (N+2)^e := by
  have h : Poly Sizes.N Sizes.n := Poly.input Sizes.labels
  have g : Poly Sizes.N Sizes.a := Poly.input Sizes.ports
  have r : Poly Sizes.N Sizes.b := Poly.input Sizes.width
  have j : Poly Sizes.N Sizes.L := h.mono Sizes.depth
  have f : Poly Sizes.N Sizes.m := h.mono Sizes.outside
  have k := ((j.add (Poly.c 2)).mul f).log
  have bound : Poly Sizes.N (fun x => budget x.n x.a x.b x.L x.m) :=
    ((((Poly.optimum h g r j k).add (Poly.backup h r)).add (Poly.program h g r)).add
      (Poly.memory h g j)).add ((Poly.output h r).add (Poly.c 2))
  obtain ⟨e,le⟩ := bound
  exact ⟨e,fun n a b L m N hn ha hb hL hm => le ⟨n,a,b,L,m,N,hn,ha,hb,hL,hm⟩⟩

lemma input_majorizes (hn : 1 ≤ n) (a b : ℕ) :
    n ≤ inputBits n a b ∧ a ≤ inputBits n a b ∧ b ≤ inputBits n a b := by
  have z := factor hn (n*(b+1))
  have x := factor hn (b+1)
  have p := factor hn a
  have q := factor (by omega : 1 ≤ b+2) (n*a+a*n)
  rw [mul_comm (b+2)] at q
  have t : n ≤ n*(b+1) := Nat.le_mul_of_pos_right _ (by omega)
  unfold inputBits
  omega

lemma budget_large (n a b L m : ℕ) :
    workCap n a b L (Nat.clog 2 ((L+2)*m)) + programSize n a b ≤ budget n a b L m := by
  unfold budget
  dsimp only
  omega

end ATSPCore.Meter
