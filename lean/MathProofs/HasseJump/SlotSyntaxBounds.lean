import MathProofs.HasseTreedepth.Parameterized

/-! # Polynomial time and output size with a shared palette parameter

The same colour allowance applies to every element of a row and every
row of the grid. The map rule charges the sum of the running times.
No padding of the caller's code or new cost-model law is required.
-/
namespace HasseJump.Clique.Slots.Syntax
open HasseTreedepth Param

variable {A B C : Type} [Code A] [Code B] [Code C]

def Within (M : CostModel) (s : A → ℕ) (f : A → B) : Prop :=
  (∃ τ, M.Runs f τ ∧ PolyIn τ s) ∧ PolyIn (fun x => csize (f x)) s

def charge (g : ℕ → ℕ) (q : ℕ × A) := csize q + g q.1

namespace Within
variable {M : CostModel} {s : A → ℕ} {r : B → ℕ} {f : A → B} {g : ℕ → ℕ}

theorem of_pts (p : PTS M f) (lim : ∀ x, csize x ≤ s x) : Within M s f := by
  obtain ⟨τ,h,t⟩ := p.1
  have small : PolyIn (fun x : A => csize x) s := PolyIn.self.mono lim
  exact ⟨⟨τ,h,PolyIn.comp (f := id) t small⟩,PolyIn.comp (f := id) p.2 small⟩

theorem pair {h : A → C} (p : Within M s f) (q : Within M s h) :
    Within M s (fun x => (f x,h x)) := by
  obtain ⟨τ,u,a⟩ := p.1
  obtain ⟨ρ,v,b⟩ := q.1
  exact ⟨⟨_,M.pair u v,a.add b⟩,(p.2.add q.2).add (PolyIn.const 1)⟩

theorem comp {h : B → C} (p : Within M s f) (q : Within M r h)
    (lim : PolyIn (fun x => r (f x)) s) : Within M s (fun x => h (f x)) := by
  obtain ⟨τ,u,a⟩ := p.1
  obtain ⟨ρ,v,b⟩ := q.1
  exact ⟨⟨_,M.comp u v,a.add (PolyIn.comp (f := f) b lim)⟩,PolyIn.comp (f := f) q.2 lim⟩

theorem post {h : B → C} (p : Within M s f) (q : PTS M h) :
    Within M s (fun x => h (f x)) :=
  p.comp (r := csize) q p.2

/-- Preprocessing can change the expression while preserving the charge
for the palette of the ensuing call. -/
theorem pre {h : B → C} (p : PTS M f) (q : Within M (fun x => csize x + r x) h)
    (extra : A → ℕ) (eq : ∀ x, r (f x) = extra x) :
    Within M (fun x => csize x + extra x) (fun x => h (f x)) := by
  have start : Within M (fun x => csize x + extra x) f :=
    of_pts p (fun _ => Nat.le_add_right _ _)
  have small : PolyIn (fun x => r (f x)) (fun x => csize x + extra x) :=
    PolyIn.self.mono fun x => (eq x).le.trans (Nat.le_add_left _ _)
  exact start.comp q (start.2.add small)

private theorem map_sum {v : ℕ × A → ℕ} (p : PolyIn v (charge g)) :
    PolyIn (fun q : ℕ × List A => (q.2.map fun a => v (q.1,a)).sum + q.2.length + 1)
      (charge g) := by
  obtain ⟨c,e,h⟩ := p
  have len : PolyIn (fun q : ℕ × List A => q.2.length) (charge g) :=
    PolyIn.self.mono fun q => (length_le_csize_env q).trans (Nat.le_add_right _ _)
  have each : PolyIn (fun q : ℕ × List A => c * (charge g q + 1)^e) (charge g) :=
    ⟨c,e,fun _ => le_rfl⟩
  refine (((len.mul each).add len).add (PolyIn.const 1)).mono fun q => ?_
  apply Nat.add_le_add_right
  apply Nat.add_le_add_right
  apply sum_map_le_of_mem
  intro a ha
  have le : charge g (q.1,a) ≤ charge g q :=
    Nat.add_le_add_right (csize_env_le (q := q) ha) _
  exact (h _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ le) _))

theorem map {h : ℕ × A → B} (p : Within M (charge g) h) :
    Within M (charge g) (fun q : ℕ × List A => q.2.map fun a => h (q.1,a)) := by
  obtain ⟨τ,hτ,b⟩ := p.1
  refine ⟨⟨_,M.map hτ,map_sum b⟩,(map_sum p.2).mono fun q => ?_⟩
  rw [csize_list,List.map_map,List.length_map]
  exact le_rfl

end Within
end HasseJump.Clique.Slots.Syntax
