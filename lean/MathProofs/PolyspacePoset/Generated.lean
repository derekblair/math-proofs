import MathProofs.PolyspacePoset.PriceTape
import MathProofs.PolyspacePoset.Scaling

/-! Compare two generated prices. The tournament may regenerate
the two winning operands. Charge all six generations. The chosen
stream is scaled and divided using bounded words. -/
namespace PolyspacePoset.Volume
open Machine

def pickFee (n : ℕ) := generationFee n + generationFee n + compareFee (n+35) + 1
def tourFee (n : ℕ) := 3 * pickFee n
def endFee (n : ℕ) := scaleFee n + recoveryTime n
def fullRate (n : ℕ) := tourFee n + ((runRate n+1)*(5*(n+1)^6+3) + endFee n)
def fullSpace (n : ℕ) := tourFee n + (runSpace n + 8*n + 2 + endFee n)

theorem tour_poly : Poly tourFee := by
  have k := Poly.var.add (.const 35)
  have d := (k.add (k.mul k)).add (.const 1)
  have plus := ((Poly.const 32).mul d).add (.const 1)
  have e := d.add (.const 1)
  have m := (d.mul ((e.add plus).add plus)).add e
  exact (Poly.const 3).mul (((generation_poly.add generation_poly).add
    (m.add (m.add (plus.add (.const 1))))).add (.const 1))

theorem full_rate_poly : Poly fullRate :=
  tour_poly.add (allowance_poly.add (scale_poly.add recovery_poly))

theorem full_space_poly : Poly fullSpace :=
  tour_poly.add (((run_space_poly.add ((Poly.const 8).mul .var)).add (.const 2)).add
    (scale_poly.add recovery_poly))

variable {α : Type} [DecidableEq α] [PartialOrder α] [DecidableLT α]

def contest (xs : List α) (a b : Method) : Job Method :=
  let x := generatePrice xs a
  let y := generatePrice xs b
  let c := comparePrice (xs.length+35) x.out y.out
  ⟨if c.out then a else b,together (together (together x.cost y.cost) c.cost) unit⟩

theorem contest_ok (xs : List α) (a b : Method) :
    (contest xs a b).out = cheaper (quoteFor xs) a b ∧
    (contest xs a b).cost.time ≤ pickFee xs.length := by
  obtain ⟨e,_,_,p⟩ := generation xs a
  obtain ⟨f,_,_,q⟩ := generation xs b
  obtain ⟨g,t⟩ := pick_spec xs a b
  simp only [contest,e,f,together,unit]
  refine ⟨g,?_⟩
  have u := p.1
  have v := q.1
  unfold pickFee
  simp only [pick,together,unit] at t
  omega

def tournament (xs : List α) : Job Method :=
  let l := contest xs .U .A
  let r := contest xs .B .C
  let k := contest xs l.out r.out
  ⟨k.out,together l.cost (together r.cost k.cost)⟩

theorem tournament_ok (xs : List α) :
    (tournament xs).out = select xs ∧
    Within (tournament xs) (tourFee xs.length) (tourFee xs.length) := by
  refine ⟨by simp only [tournament,select,(contest_ok ..).1],local_within ?_⟩
  simp only [tournament,together,tourFee,localCost]
  have a := (contest_ok xs .U .A).2
  have b := (contest_ok xs .B .C).2
  have c := (contest_ok xs (contest xs .U .A).out (contest xs .B .C).out).2
  omega

def scaledBranch (xs : List α) (i : Method) : Job ℕ :=
  if i = .A then ⟨(run xs).out.1,(run xs).cost⟩ else
    let d := decomposition xs i
    let t := route xs.length d.1 d.2
    let r := finish xs.length (d.1.flatMap members).toFinset.card d.2.length t.out.natAbs
    ⟨r.out.1,together t.cost r.cost⟩

theorem scaled_branch {xs : List α} (hn : xs.Nodup) (i : Method) :
    let r := scaledBranch xs i
    r.out = (extensions xs.toFinset).card ∧
    Within r (branchTime xs i + endFee xs.length) (branchSpace xs i + endFee xs.length) := by
  simp only [scaledBranch,branchTime,branchSpace]
  split
  · rw [run_correct]
    exact ⟨rfl,Nat.le_add_right ..,Nat.le_add_right ..⟩
  · have k := finish_ok hn (decomp_perm xs i) (decomp_independent xs i)
    exact ⟨congrArg Prod.fst k.1,Nat.add_le_add_left k.2.1 _,Nat.add_le_add_left k.2.2 _⟩

def generatedCount (xs : List α) : Job ℕ :=
  let s := tournament xs
  let b := scaledBranch xs s.out
  ⟨b.out,together s.cost b.cost⟩

theorem generated_run {xs : List α} (hn : xs.Nodup) :
    (generatedCount xs).out = (extensions xs.toFinset).card ∧
    ((generatedCount xs).cost.time : ℚ) ≤ fullRate xs.length * (30893/12500:ℚ)^xs.length ∧
    (generatedCount xs).cost.live ≤ fullSpace xs.length := by
  have s := tournament_ok xs
  have b := scaled_branch hn (select xs)
  simp only [generatedCount,s.1,together]
  refine ⟨b.1,?_,Nat.add_le_add s.2.2 (b.2.2.trans (Nat.add_le_add_right (common_space hn _) _))⟩
  have t := Nat.add_le_add s.2.1 b.2.1
  have h := chosen_time hn
  have g : 1 ≤ target^xs.length := one_le_pow₀ (by norm_num [target])
  apply le_trans (Nat.cast_le (α := ℚ) |>.mpr t)
  have a := le_mul_of_one_le_right (by positivity : (0:ℚ) ≤ tourFee xs.length) g
  have c := le_mul_of_one_le_right (by positivity : (0:ℚ) ≤ endFee xs.length) g
  unfold fullRate
  push_cast
  rw [add_mul,add_mul]
  exact add_le_add a (add_le_add h c)

end PolyspacePoset.Volume
