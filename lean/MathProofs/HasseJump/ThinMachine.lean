import MathProofs.HasseJump.ThinBounds
import MathProofs.HasseJump.ThinQueryCost
import MathProofs.HasseJump.ThinReadCost

/-! # Composing the thin-set query with an arbitrary target machine -/

namespace HasseJump.Thin
open HasseTreedepth Param SixCycle Finset

variable {d : Bool} {M : CostModel}

def volume (y : Query d) := y.val.1.val.code.N + y.val.2.2.length

def width (y : Query d) := y.val.2.1

noncomputable def value (y : Query d) := jumpValue y.val.1

def Optimal (solve : Query d → List ℕ) : Prop :=
  ∀ y, ∃ l ∈ minJumpExts (R := y.val.1.val.code.rel) univ, solve y = l.map Fin.val

namespace Grid

def size (x : Grid) := x.q + x.m

theorem vertices_le (x : Grid) : x.build.target.N + 1 ≤ 7*(x.size+1)^4 := by
  have n : x.build.n ≤ (x.size+1)^2 := by
    change 2*x.q + 1 + 2*(x.m*x.q) ≤ (x.q+x.m+1)^2
    nlinarith
  have a : x.build.edges.length ≤ (x.size+1)^4 :=
    x.build.arc_bound.trans ((Nat.mul_le_mul n n).trans_eq (by ring))
  have le : (x.size+1)^2 ≤ (x.size+1)^4 := succ_pow_le (by decide : 2 ≤ 4)
  have pos := one_le_succ_pow x.size 4
  have eq : x.build.target.N = 2*x.build.n + 4*x.build.edges.length := x.build.target_size
  omega

theorem volume_le (x : Grid) (d : Bool) : volume (x.query d) + 1 ≤ 98*(x.size+1)^8 :=
  size_bound x.vertices_le x.program_length

theorem coded_size (d : Bool) :
    PolyIn (fun x : Grid => csize (x.query d)) size :=
  PolyIn.comp (f := fun x : Grid => x) (pts_query (M := treeModel) d).2 Grid.input_size

variable {A Y Z : Type} [Code A] {make : Grid → A} [Code Y] [Code Z]

section General
variable {solve : A → Y} {t : A → ℕ}

/-- Both the size of the source table and that of the actual reply are
charged. The number of machine steps of solve enters just once. -/
theorem runs_call (pre : PTS M make) {readReply : Grid × Y → Z} (run : M.Runs solve t)
    (post : PTS M readReply)
    (reply : ∀ x : Grid, csize (solve (make x)) ≤ (x.build.target.N+1)^2) :
    ∃ p, PolyIn p size ∧
      M.Runs (fun x : Grid => readReply (x,solve (make x)))
        (fun x => p x + t (make x)) := by
  let data := fun x : Grid => (x,solve (make x))
  have n : PolyIn (fun x : Grid => x.build.target.N+1) size := ⟨7,4,vertices_le⟩
  have out : PolyIn (fun x : Grid => csize (solve (make x))) size :=
    (n.mul n).mono fun x => by simpa only [pow_two] using reply x
  have total : PolyIn (fun x => csize (data x)) size :=
    (Grid.input_size.add out).add (PolyIn.const 1)
  obtain ⟨a,copy,ra⟩ := (PTS.ident (M := M) (α := Grid)).1
  obtain ⟨b,build,rb⟩ := pre.1
  obtain ⟨c,read,rc⟩ := post.1
  have before := PolyIn.comp (f := fun x : Grid => x) (ra.add rb) Grid.input_size
  have after := PolyIn.comp (f := data) rc total
  refine ⟨_,before.add after,?_⟩
  refine M.mono (M.comp (M.pair copy (M.comp build run)) read) ?_
  intro x
  change a x + (b x + t (make x)) + c (data x) ≤ a x + b x + c (data x) + t (make x)
  omega

theorem runs_value_on {get : A → ℕ} (pre : PTS M make)
    (eq : ∀ x, get (make x) = jumpValue x.build.reduce) (run : M.Runs get t) :
    ∃ p, PolyIn p size ∧ M.Runs answer (fun x => p x + t (make x)) := by
  have bound (x : Grid) : csize (get (make x)) ≤ (x.build.target.N+1)^2 := by
    rw [eq]
    change x.build.target.N - 1 - maxBumps (R := x.build.target.rel) univ + 1 ≤ _
    have le : x.build.target.N+1 ≤ (x.build.target.N+1)^2 := by nlinarith
    omega
  obtain ⟨p,hp,machine⟩ := runs_call pre run pts_testValue bound
  refine ⟨p,hp,M.of_eq machine fun x => ?_⟩
  change x.answer = x.testValue (get (make x))
  rw [eq,testValue_eq]

def AtOptimum (x : Grid) (l : List ℕ) : Prop :=
  ∃ w ∈ minJumpExts (R := x.build.target.rel) univ, l = w.map Fin.val

theorem order_size (x : Grid) {a : List ℕ} (ok : x.AtOptimum a) :
    csize a ≤ (x.build.target.N+1)^2 := by
  obtain ⟨l,hl,eq⟩ := ok
  have len : l.length = x.build.target.N := by
    rw [length_isExt' (mem_exts.mp (mem_minJumpExts.mp hl).1),card_univ,Fintype.card_fin] <;> rfl
  have bd : ∀ i ∈ l.map Fin.val, i < x.build.target.N := by
    intro i hi
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hi
    exact v.isLt
  rw [eq]
  refine (csize_le_of_entries bd).trans ?_
  rw [List.length_map,len]
  nlinarith

theorem runs_order_on {find : A → List ℕ} (pre : PTS M make)
    (ok : ∀ x : Grid, x.AtOptimum (find (make x))) (run : M.Runs find t) :
    ∃ p, PolyIn p size ∧ M.Runs answer (fun x => p x + t (make x)) := by
  obtain ⟨p,hp,machine⟩ := runs_call pre run pts_testOrder
    (fun x => x.order_size (ok x))
  refine ⟨p,hp,M.of_eq machine fun x => ?_⟩
  obtain ⟨l,hl,eq⟩ := ok x
  change x.answer = x.testOrder (find (make x))
  rw [eq]
  exact (x.testOrder_eq hl).symm

end General

variable {solve : Query d → Y} {t : Query d → ℕ} {findOrder : Query d → List ℕ}

theorem runs_read {readReply : Grid × Y → Z} (run : M.Runs solve t)
    (post : PTS M readReply)
    (reply : ∀ x : Grid, csize (solve (x.query d)) ≤ (x.build.target.N+1)^2) :
    ∃ p, PolyIn p size ∧
      M.Runs (fun x : Grid => readReply (x,solve (x.query d)))
        (fun x => p x + t (x.query d)) :=
  runs_call (pts_query d) run post reply

theorem runs_value {t : Query d → ℕ} (run : M.Runs value t) :
    ∃ p, PolyIn p size ∧ M.Runs answer (fun x => p x + t (x.query d)) :=
  runs_value_on (pts_query d) (fun _ => rfl) run

/-- Keeping the decoded word instead of its acceptance bit costs the same
one call, with a possibly different polynomial overhead. -/
theorem runs_word (ok : Optimal findOrder) (run : M.Runs findOrder t) :
    ∃ p, PolyIn p size ∧
      M.Runs (fun x : Grid => x.word (findOrder (x.query d))) (fun x => p x + t (x.query d)) :=
  runs_read run pts_word (fun x => x.order_size (ok (x.query d)))

theorem runs_order (ok : Optimal findOrder) (run : M.Runs findOrder t) :
    ∃ p, PolyIn p size ∧ M.Runs answer (fun x => p x + t (x.query d)) :=
  runs_order_on (pts_query d) (fun x => ok (x.query d)) run

end Grid
end HasseJump.Thin
