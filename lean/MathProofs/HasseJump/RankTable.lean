import MathProofs.HasseJump.RankSlots

/-! # Signed tables tested against arbitrary functions of a state and score

Count all levels, including visible ones. Projection then carries no
sign, and the join supplies the sign of the shared levels exactly once.
-/
namespace HasseJump.Sheets
open Finset SignedBags SignedDecisions Frontier
open scoped Classical
noncomputable section

abbrev Test := State → ℤ → ℤ
abbrev SumTable := Test → ℤ

variable {V : Type} [DecidableEq V] [Fintype V] (p : Rule V) (w : Weight V)

def cell (E : Arcs V) (b : List V) (f : V → ℕ) (k : Test) : ℤ :=
  if Legal p E f then
    polarity (cardRel (tied E f)) * k (stateOf (tied E f) b f) (SignedDecisions.score w (tied E f))
  else 0

def model (A : Finset V) (b : List V) (E : Arcs V) : SumTable :=
  fun k => integral A fun f => cell p w E b f k

/-- Keep the left bag. The right child exposes precisely the common
vertices after projection onto i. -/
def pass (b c i : List V) (k : Test) (s : State) (x : ℤ) (t : State) (y : ℤ) : ℤ :=
  let r := expand i b (project c i t) s.g
  if compat s r then k (merge s r) (x+y) else 0

def transfer (b c i : List V) (k : Test) (s : State) (x : ℤ) (t : State) (y : ℤ) : ℤ :=
  let l := (project b i s).g
  if l = (project c i t).g then polarity l.toFinset.card * pass b c i k s x t y else 0

def attach (b c i : List V) (P Q : SumTable) : SumTable :=
  fun k => P fun s x => Q (transfer b c i k s x)

variable {A B D : Finset V} {b c i : List V} {L R : Arcs V}

structure Seam (A B : Finset V) (b c i : List V) (L R : Arcs V) : Prop where
  left : endsOf L ⊆ A
  right : endsOf R ⊆ B
  lb : b.toFinset ⊆ A
  rb : c.toFinset ⊆ B
  nb : b.Nodup
  nc : c.Nodup
  ni : i.Nodup
  meet : i.toFinset = A ∩ B
  il : i ⊆ b
  ir : i ⊆ c
  apart : Apart b L R

theorem cell_local (sub : endsOf L ⊆ A) (bag : b.toFinset ⊆ A) {f g : V → ℕ}
    (u : Same A f g) : cell p w L b f = cell p w L b g := by
  funext k
  simp only [cell,legal_local sub u p,tied_local sub u,stateOf,u.code bag]

theorem pass_cell (m : Seam A B b c i L R) (k : Test) (f : V → ℕ) :
    cell p w (unionR L R) b f k =
      cell p w L b f fun s x => cell p w R c f (pass b c i k s x) := by
  by_cases l : Legal p L f
  · by_cases r : Legal p R f
    · have sep : ∀ z ∈ endsOf R, z ∈ b → z ∈ i := by
        intro z hz h
        rw [← List.mem_toFinset,m.meet]
        exact mem_inter.mpr ⟨m.lb (List.mem_toFinset.mpr h),m.right hz⟩
      have ex := expand_state sep ((legal_iff p).mp r).1 f
      have ar := score_add w (tied_disjoint m.apart f)
      have e : (stateOf (tied L f) b f).g = codeL b f := rfl
      simp only [cell,legal_union m.nb m.apart,l,r,true_and,ite_true,pass,
        project_state c i m.nc m.ir,e,ex,tied_union,ar.1,ar.2,polarity_add,
        merge_stateOf b (tied L f) (tied R f) f f]
      split <;> ring
    · simp [cell,legal_union m.nb m.apart,l,r]
  · simp [cell,legal_union m.nb m.apart,l]

theorem pair_cell (m : Seam A B b c i L R) (k : Test) (g h : V → ℕ) :
    (if Same (A ∩ B) g h then polarity ((A ∩ B).image g).card *
      cell p w L b g (fun s x => cell p w R c h (pass b c i k s x)) else 0) =
    cell p w L b g (fun s x => cell p w R c h (transfer b c i k s x)) := by
  by_cases l : Legal p L g
  · by_cases r : Legal p R h
    · have eq : codeL i g = codeL i h ↔ Same (A ∩ B) g h := by
        rw [← m.meet]
        exact ⟨same_of_code m.ni,fun u => u.code (Subset.refl _)⟩
      have e (T : Arcs V) (f : V → ℕ) : (stateOf T i f).g = codeL i f := rfl
      simp only [cell,l,r,ite_true,transfer,project_state b i m.nb m.il,
        project_state c i m.nc m.ir,e,eq,classes _ _ m.ni,m.meet]
      split <;> ring
    · simp [cell,l,r]
  · simp [cell,l]

theorem cell_integral (L : Arcs V) (b : List V) (g : V → ℕ)
    (B : Finset V) (F : (V → ℕ) → Test) :
    (integral B fun h => cell p w L b g (F h)) =
      cell p w L b g fun s x => integral B fun h => F h s x := by
  by_cases t : Legal p L g
  · simp only [integral,cell,t,ite_true,mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
  · simp [integral,cell,t]

/-- This is an equality of signed measures, including at zero-valued
rows. The right hand side uses only the two child tables. -/
theorem attach_model (m : Seam A B b c i L R) (cover : A ∪ B = D) :
    model p w D b (unionR L R) =
      attach b c i (model p w A b L) (model p w B c R) := by
  funext k
  let G := fun g h => cell p w L b g fun s x => cell p w R c h (pass b c i k s x)
  have localize (f g h : V → ℕ) (l : Same A f g) (r : Same B f h) :
      cell p w (unionR L R) b f k = G g h := by
    unfold G
    rw [pass_cell p w m,cell_local p w m.left m.lb l,cell_local p w m.right m.rb r]
  unfold attach model
  rw [integrate_union cover _ G localize]
  apply congrArg (integral A)
  funext g
  unfold G
  simp_rw [pair_cell p w m k g]
  exact cell_integral p w L b g B
    (fun h s x => cell p w R c h (transfer b c i k s x))

end
end HasseJump.Sheets
