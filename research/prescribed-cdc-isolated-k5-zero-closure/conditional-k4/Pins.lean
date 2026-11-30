import Std
namespace K4Inserted
inductive Bits where
 | leaf : Nat → Bits
 | fork : Bits → Bits → Bits
open Bits
def cost (T : Bits) : Nat × Nat :=
  match T with
  | leaf a => (a,1-a)
  | fork A B =>
    let (c,d) := cost A
    let (e,f) := cost B
    let l := c+e
    let r := d+f
    (min l (r+1), min (l+1) r)
def O := leaf 0
def R := leaf 1
def quad := fork (fork O O) (fork O O)
def ins0 := fork R (fork O O)
def ins1 := fork O (fork R O)
def originalBoxes : List Bits :=
  [fork quad (fork ins0 O), fork quad (fork O ins0),
   fork quad (fork ins1 O), fork quad (fork O ins1)]
def surrogate := fork O (fork R O)
theorem rare_pin :
    originalBoxes.all (fun t => cost t == (1,2)) = true ∧
    cost surrogate = (1,2) := by decide

theorem four_hues (x y a : Nat) (h : x ≠ y) : ¬ (x = a ∧ y = a) := by
  intro Q
  exact h (Q.1.trans Q.2.symm)

theorem cut_sum (old : Nat) (h : 3 ≤ old) : 4 ≤ old+1 := by omega
#print axioms rare_pin
#print axioms four_hues
#print axioms cut_sum
end K4Inserted
