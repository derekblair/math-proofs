import MathProofs.HasseJump.BagTape
import MathProofs.HasseJump.CountTrace
import MathProofs.HasseJump.RankAutomatic

/-! # Computing a tree decomposition from the order matrix

Keep the first successful guess, the actual width of the returned tree,
and its postorder records. No routing lists or table entries are output.
-/

namespace HasseJump.Frontier.Transfer.Traversal
open HasseTreedepth Param
open Binary (Graph Matrix)

abbrev BagReport := ℕ × ℕ × BagTree.Tape

def recordBag (e : Event) := (e.1,e.2.2.1)

def bagReport (x : Input) : BagReport :=
  let p := x.val.1.code
  let t := x.val.2.1
  let w := (journal p.N (coverRows p) t x.val.2.2).map recordBag
  (t,BagTree.width w,w)

def decompose (P : Poset) : BagReport := bagReport (selectInput P [])

theorem record_postorder {n : ℕ} (f : Fin n ↪ ℕ) (w : Matrix)
    (s : Frontier.Schedule (Fin n)) (g : Graph) :
    (postorder w (Transport.rename f s) g).map recordBag = BagTree.write f s.bags := by
  induction s generalizing g with
  | tip b => rfl
  | fork b ls l r il ir =>
    simp only [Transport.rename,postorder,List.map_append,List.map_cons,List.map_nil,
      il,ir,recordBag,answer,Frontier.Schedule.root,Frontier.Schedule.bags,BagTree.write]

variable (P : Poset)

theorem decompose_eq :
    decompose P =
      let w := BagTree.write Fin.val (Sheets.selected P).bags
      (guess P.code,BagTree.width w,w) := by
  let p := P.code
  let f : Fin p.N ↪ ℕ := ⟨Fin.val,Fin.val_injective⟩
  have listed : (List.finRange p.N).map f = List.range p.N := by
    apply List.ext_getElem <;> simp [f]
  have eq : Transport.plan (List.range p.N) (coverRows p) (guess p) =
      Transport.rename f (Sheets.selected P) := by
    rw [← listed]
    exact Transport.plan_eq f (List.finRange p.N) (by simp)
      (List.nodup_finRange _) _ p.rel (entry_coverRows p) _
  obtain ⟨m,hm,fit⟩ := automatic_fits P
  have tape : (journal p.N (coverRows p) (guess p) []).map recordBag =
      BagTree.write Fin.val (Sheets.selected P).bags := by
    rw [journal_eq _ (shape_cover p) fit hm,eq,record_postorder] <;> rfl
  change (guess p,BagTree.width ((journal p.N (coverRows p) (guess p) []).map recordBag),
    (journal p.N (coverRows p) (guess p) []).map recordBag) = _
  rw [tape]

theorem decompose_valid :
    BagTree.Valid (HasseAdj P.code.rel) (Sheets.selected P).bags (decompose P).2.1 := by
  rw [decompose_eq]
  refine ⟨(BagTree.coverage (Sheets.selected_regions P)).symmetrize,?_⟩
  exact (BagTree.width_le Fin.val (Sheets.selected P).bags _).mp le_rfl

theorem decompose_read :
    BagTree.read (decompose P).2.2 = some (BagTree.number Fin.val (Sheets.selected P).bags) := by
  rw [decompose_eq]
  exact BagTree.read_write _ _

/-- In particular the guess is a lower bound, even when it is too
small to be the width of any decomposition of this graph. -/
theorem decompose_bounds :
    let a := decompose P
    let w := treewidth (HasseAdj P.code.rel)
    a.1 ≤ w ∧ w ≤ a.2.1 ∧ a.2.1 ≤ 5*(a.1+1) ∧ a.2.2.length ≤ 2*P.code.N+1 := by
  dsimp only
  have upper := Nat.sInf_le (s := {t | TreewidthLE (HasseAdj P.code.rel) t})
    (decompose_valid P).treewidth
  obtain ⟨lower,m,hm,fit⟩ := Sheets.selected_size P
  refine ⟨?_,upper,?_,?_⟩
  · rw [decompose_eq]
    exact lower
  · rw [decompose_eq]
    exact (BagTree.width_le Fin.val (Sheets.selected P).bags _).mpr (BagTree.size_of_fits fit)
  · rw [decompose_eq]
    change (BagTree.write Fin.val (Sheets.selected P).bags).length ≤ _
    rw [BagTree.write_length Fin.val fit]
    omega

end HasseJump.Frontier.Transfer.Traversal
