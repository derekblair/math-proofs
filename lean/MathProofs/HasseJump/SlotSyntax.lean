import MathProofs.HasseJump.SlotTables

/-! # A postorder language for directed expressions

A named leaf carries a vertex index for looking up its two decisions.
The unconditioned histogram needs only fresh anonymous vertices. Their
identities are determined by occurrences of the leaf instruction.
-/
namespace HasseJump.Clique.Slots.Syntax
open Finset

abbrev OpCode := ℕ × ℕ × ℕ
abbrev Tape := List OpCode

variable {V K W : Type} {k n : ℕ}

def encode (name : V → ℕ) (colour : K → ℕ) : Term V K → Tape
  | .empty i => [(0,colour i,0)]
  | .leaf x i => [(1,colour i,name x)]
  | .fork l r => encode name colour l ++ encode name colour r ++ [(2,0,0)]
  | .paint i j t => encode name colour t ++ [(3,colour i,colour j)]
  | .link i j t => encode name colour t ++ [(4,colour i,colour j)]

theorem encode_length (name : V → ℕ) (colour : K → ℕ) (t : Term V K) :
    (encode name colour t).length = t.nodes := by
  induction t <;> simp_all only [encode,Term.nodes,List.length_append,List.length_singleton]

def named (t : Term (Fin n) (Fin k)) := encode Fin.val Fin.val t

def anonymous (colour : K → ℕ) (t : Term V K) := encode (fun _ => 0) colour t

def palette (k : ℕ) : Paint (Fin k) → ℕ
  | .inl i => i.val
  | .inr false => k
  | .inr true => k+1

theorem palette_lt (i : Paint (Fin k)) : palette k i < k+2 := by
  rcases i with i | (_|_) <;> simp only [palette] <;> omega

theorem palette_injective (k : ℕ) : Function.Injective (palette k) := by
  rintro (i | (_|_)) (j | (_|_)) h <;> simp only [palette] at h
  · exact congrArg Sum.inl (Fin.ext h)
  all_goals first | rfl | omega

/-- Fork with one temporary vertex, link it, then retire it. -/
def suffix (k i : ℕ) (d : Bool) : Tape :=
  [(1,k,0),(2,0,0),(bif d then (4,i,k) else (4,k,i)),(3,k,k+1)]

def copiesCode (k i : ℕ) (d : Bool) (m : ℕ) : Tape :=
  (List.range m).flatMap fun _ => suffix k i d

theorem copiesCode_length (k i : ℕ) (d : Bool) (m : ℕ) :
    (copiesCode k i d m).length = 4*m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    unfold copiesCode at ih ⊢
    rw [List.range_succ,List.flatMap_append,List.length_append,ih]
    change 4*m + 4 = 4*(m+1)
    omega

private theorem addLeaf_code (i : Fin k) (w : W) (d : Bool) (t : Tree V W (Fin k)) :
    anonymous (palette k) (addLeaf i w d t) =
      anonymous (palette k) t ++ suffix k i.val d := by
  cases d <;> simp [anonymous,addLeaf,encode,palette,suffix,List.append_assoc]

private theorem group_code (owner : W → V × Bool) (x : V) (i : Fin k)
    (d : Bool) (ws tail : List W) (same : ∀ w ∈ ws, (owner w).2 = d) :
    anonymous (palette k) (star owner x i (ws ++ tail)) =
      anonymous (palette k) (star owner x i tail) ++ copiesCode k i.val d ws.length := by
  induction ws with
  | nil => simp [copiesCode]
  | cons w ws ih =>
    rw [List.cons_append,star,addLeaf_code,same w List.mem_cons_self,
      ih (fun z h => same z (List.mem_cons_of_mem w h)),List.length_cons]
    simp only [copiesCode,List.range_succ,List.flatMap_append,List.flatMap_cons,
      List.flatMap_nil,List.append_nil,List.append_assoc]

open scoped Classical
variable [DecidableEq V] [Fintype W]

private noncomputable def part (owner : W → V × Bool) (x : V) (d : Bool) :=
  ((univ : Finset W).toList.filter fun w => decide ((owner w).2 = d)).filter
    fun w => decide ((owner w).1 = x)

private theorem part_dir (owner : W → V × Bool) (x : V) (d : Bool) :
    ∀ w ∈ part owner x d, (owner w).2 = d := by
  intro w hw
  exact of_decide_eq_true (List.mem_filter.mp (List.mem_filter.mp hw).1).2

private theorem part_length (owner : W → V × Bool) (x : V) (d : Bool) :
    (part owner x d).length = multiplicity owner (x,d) := by
  unfold part multiplicity
  rw [← List.toFinset_card_of_nodup (((nodup_toList (univ : Finset W)).filter _).filter _)]
  apply congrArg Finset.card
  ext w
  simp only [List.mem_toFinset,List.mem_filter,mem_toList,mem_univ,true_and,
    decide_eq_true_eq,mem_filter,Prod.ext_iff]
  exact and_comm

theorem star_code (owner : W → V × Bool) (x : V) (i : Fin k) :
    anonymous (palette k)
      (star owner x i ((probeLeaves owner).filter fun w => decide ((owner w).1 = x))) =
    [(1,i.val,0)] ++ copiesCode k i.val true (multiplicity owner (x,true)) ++
      copiesCode k i.val false (multiplicity owner (x,false)) := by
  have split : (probeLeaves owner).filter (fun w => decide ((owner w).1 = x)) =
      part owner x false ++ part owner x true := by
    have f : (fun w => !(owner w).2) = (fun w => decide ((owner w).2 = false)) := by
      funext w
      cases (owner w).2 <;> rfl
    have t : (fun w => !(!(owner w).2)) = (fun w => decide ((owner w).2 = true)) := by
      funext w
      cases (owner w).2 <;> rfl
    simp only [probeLeaves,List.filter_append]
    rw [t,f]
    rfl
  have out := group_code owner x i true (part owner x true) [] (part_dir owner x true)
  rw [List.append_nil,part_length] at out
  rw [split,group_code owner x i false _ _ (part_dir owner x false),out,part_length]
  rfl

end HasseJump.Clique.Slots.Syntax
