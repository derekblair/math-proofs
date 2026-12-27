import HasseBlockWindow
import HasseOffsetRank
import HasseOperandTime

/-! The population term in a scaled row uses the old bank at a
possibly nonzero offset. The caller supplies its digit tuple on 3.
The rank and the parked prefix are both cleared after the sum. -/
namespace HasseCounting.Stack.SampleSweep.Dot
open Reg Arith CoMoMRecursiveEvaluator CoMoMContraction
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000
local notation:max v "[" k " ↦ " t "]" => Function.update v k t

variable {M r w h t : ℕ} {s : Store Reg} {m : Fin M → ℕ}

theorem splitLevel (W : ℕ) (f : (Alphabet r → ℕ) → Fin M → ℤ) (old : List ℤ)
    (u : Alphabet r → ℕ) (ok : deg u ≤ M) :
    let i := (bankOrder M r ((M+1)^r)).idxOf u
    ∃ (front : List Bool) (tail : List ℤ), front.length = i*M*W ∧
      levelBits W f ++ cellWords W old = front ++ cellWords W (List.ofFn (f u) ++ tail) := by
  intro i
  let xs := bankOrder M r ((M+1)^r)
  have mem : u ∈ xs := bankComplete.mpr ok
  have hi : i < xs.length := List.idxOf_lt_length_iff.mpr mem
  have eq : xs = xs.take i ++ u :: xs.drop (i+1) := by
    have atIndex : xs[i] = u := List.getElem_idxOf hi
    exact (List.take_append_drop i xs).symm.trans (congrArg (xs.take i ++ ·)
      ((List.drop_eq_getElem_cons hi).trans (by rw [atIndex])))
  refine ⟨cellWords W (bankValues f (xs.take i)),bankValues f (xs.drop (i+1)) ++ old,?_,?_⟩
  · rw [cellWords_size,bankSize,List.length_take,Nat.min_eq_left hi.le]
  · have parts : bankValues f xs =
        bankValues f (xs.take i) ++ (List.ofFn (f u) ++ bankValues f (xs.drop (i+1))) := by
      conv => lhs; rw [eq]
      simp [bankValues]
    change cellWords W (bankValues f xs) ++ _ = _
    rw [parts,cellWords_append,List.append_assoc,← cellWords_append,List.append_assoc]

def atOffset : Flow Reg :=
  .seq offsetRank (.seq exposeBlock (.seq program (.seq restoreBlock (dropAll (work 31)))))

def offsetCost (w h M r S : ℕ) :=
  let N := (M+1)^r
  rankCost M r + (exposeCost N M (w+1) + (cost w h M r S + (2*(N*M*(w+1))+2 + (N+1))))

/-- The row offset uses the column bank's rank, including for
a population equation. Only the prefix before that block moves. -/
def atOffsetTicks (w h : ℕ) (m : Fin M → ℕ) (u : Alphabet r → ℕ) :=
  let i := (bankOrder M r ((M+1)^r)).idxOf u
  rankTicks M u + (exposeCost i M (w+1) + (ticks w h r m + (2*(i*M*(w+1))+2 + (i+1))))

theorem atOffsetTicks_le (w h : ℕ) (m : Fin M → ℕ) (u : Alphabet r → ℕ) (ok : deg u ≤ M) :
    atOffsetTicks w h m u ≤ offsetCost w h M r (List.ofFn m).sum := by
  have mem : u ∈ bankOrder M r ((M+1)^r) := bankComplete.mpr ok
  have le : (bankOrder M r ((M+1)^r)).idxOf u ≤ (M+1)^r :=
    (List.idxOf_lt_length_iff.mpr mem).le.trans (bankOrder_length _ _ _)
  have a := rankTicks_le M u
  have b := ticks_le w h r m
  simp only [atOffsetTicks,offsetCost,exposeCost,Layout.mulUCost]
  gcongr

theorem atOffset_exact (f : (Alphabet r → ℕ) → Fin M → ℤ) (old : List ℤ)
    (input : Inputs s w h t r m (f 0)) (hm : M ≤ 2*h+2)
    (bank : s (work 25) = levelBits (w+1) f ++ cellWords (w+1) old)
    (ready : SweepReady M r s) (spare : s (work 9) = []) (empty : s total = [])
    (rank : s (work 31) = []) (a0 : s (work 46) = []) (b0 : s (work 47) = [])
    (c0 : s (work 48) = []) (u : Alphabet r → ℕ) (ok : deg u ≤ M) :
    Runs atOffset (visiting s (digitsOf u))
      (s[a ↦ enc (w+1) (∑ k, value h t r m (f u) k)]) (atOffsetTicks w h m u) := by
  let i := (bankOrder M r ((M+1)^r)).idxOf u
  let v := withRank s i
  obtain ⟨front,tail,len,splitBank⟩ := splitLevel (w+1) f old u ok
  let rest := cellWords (w+1) (List.ofFn (f u) ++ tail)
  have bits : v (work 25) = front ++ rest := bank.trans splitBank
  have r1 := offsetRank_exact ready rank u ok
  have p := input.ports
  have r2 := exposeBlock_exact (i := i) (M := M) (W := w+1) front rest len bits rfl
    ready.bound p.width p.temp p.spare a0 b0 c0
  let x := exposed v front rest
  have clear : alu.Clear x :=
    ((p.clear.upd (A := work 31) (by decide)).upd (A := work 25) (by decide)).upd
      (A := work 48) (by decide)
  have ports : Workspace x w := ⟨p.width,clear,p.wide,p.unit,p.temp,p.spare,p.six,p.seven,
    p.eight,p.x,p.divisor,p.quotient,p.parity,p.count,p.half⟩
  have shifted : Inputs x w h t r m (f u) := ⟨ports,input.column,input.coreSize,
    input.pointWord,input.slots,⟨tail,rfl⟩,input.src,input.divisor,input.saved⟩
  have r3 := program_exact shifted hm ready.bound spare empty
  let out := enc (w+1) (∑ k, value h t r m (f u) k)
  have r4 := restoreBlock_runs front rest bits p.temp c0 out
  have r5 := dropAll_eq (A := work 31) (unary i) (s := v[a ↦ out]) rfl
  rw [length_unary] at r5
  change front.length = i*M*(w+1) at len
  rw [len] at r4
  refine (r1.seq (r2.seq (r3.seq (r4.seq r5)))).congr ?_ rfl
  · funext k
    by_cases he : k = work 31
    · subst k; exact rank.symm
    simp [v,withRank,out,Function.update_apply,he]

theorem atOffset_runs (f : (Alphabet r → ℕ) → Fin M → ℤ) (old : List ℤ)
    (input : Inputs s w h t r m (f 0)) (hm : M ≤ 2*h+2)
    (bank : s (work 25) = levelBits (w+1) f ++ cellWords (w+1) old)
    (ready : SweepReady M r s) (spare : s (work 9) = []) (empty : s total = [])
    (rank : s (work 31) = []) (a0 : s (work 46) = []) (b0 : s (work 47) = [])
    (c0 : s (work 48) = []) (u : Alphabet r → ℕ) (ok : deg u ≤ M) :
    RunsLE atOffset (visiting s (digitsOf u))
      (s[a ↦ enc (w+1) (∑ k, value h t r m (f u) k)]) (offsetCost w h M r (List.ofFn m).sum) :=
  (atOffset_exact f old input hm bank ready spare empty rank a0 b0 c0 u ok).le
    (atOffsetTicks_le w h m u ok)

end HasseCounting.Stack.SampleSweep.Dot
