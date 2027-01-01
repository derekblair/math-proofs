import MathProofs.HasseJump.CountScoreOrder
import MathProofs.HasseJump.CountTargetFlags

/-! # The ordered full-window rows of every scheduled bag

Use the recorded tag, routed arc bits and ordered bag. Replace the
numerical targets with the product of the state universe and the signed
window, using the same last-occurrence rule as the recursive compiler.
-/

namespace HasseJump.CountProgram.Window.Catalog
open HasseTreedepth Param
open Sheets (Arcs Row Weight keyList selected selected_size)
open Targets (Source Description signed number)
open Frontier.Transfer.Traversal (guess)
open Binary (Word pairs)
open Scores (Pair)

abbrev Key := State × Pair
abbrev Sheet := Bool × Word × List ℕ × List Key
abbrev Bank := List (List State)
abbrev Data := Guarded.Mask × List Sheet

def decode (u : Key) : Row := (u.1,Scores.decode u.2)

def same (u v : Key) := stateEq u.1 v.1 && Scores.equal u.2 v.2

theorem same_iff (u v : Key) : same u v = true ↔ decode u = decode v := by
  simp only [same,Bool.and_eq_true,stateEq_iff,Scores.equal_iff,decode,Prod.mk.injEq]

def keys (states : List State) (zs : List Pair) :=
  Distinct.keep same (states.product zs)

theorem keys_eq (b : ℕ) (zs : List Pair) (H : Finset ℤ)
    (scores : zs.map Scores.decode = H.sort (· ≤ ·)) :
    (keys (allStates b) zs).map decode = keyList b H := by
  have prod (xs : List State) :
      (xs ×ˢ zs).map decode = xs ×ˢ (zs.map Scores.decode) := by
    induction xs with
    | nil => rfl
    | cons x xs ih => simp [List.product_cons,ih,List.map_map,Function.comp_def,decode]
  rw [keys,Distinct.decode same decode same_iff]
  change ((allStates b ×ˢ zs).map decode).dedup = _
  rw [prod,scores,keyList]
  rfl

def fill (u : Bank) (zs : List Pair) (d : Targets.Sheet) : Sheet :=
  let b := d.2.2.1
  (d.1,d.2.1,b,keys (u.getD b.length []) zs)

def unpack (d : Sheet) : Description :=
  (d.1,d.2.1,d.2.2.1,d.2.2.2.map decode)

def expand (u : Bank) (zs : List Pair) (c : Targets.Catalog) : Data :=
  (c.1,c.2.2.map (fill u zs))

def bank (d : ℕ) : Bank := (List.range d).map allStates

/-- A two-vertex order never needs the six-position state universe. -/
def depth (n t : ℕ) := min (5*(t+1)+1) n + 1

def generate (s : Source) :=
  expand (bank (depth s.1.code.N (guess s.1.code))) (Scores.ordered s)
    (Targets.generate s.1 s.2)

def windowOf (s : Source) := sparse (effective s.1 (signed s.1.code.N s.2))

section
variable {n : ℕ} (H : Finset ℤ)

def schedule : Frontier.Schedule (Fin n) → Arcs (Fin n) → List Description
  | .tip b, E => [(true,(pairs n).map (fun e => E e.1 e.2),b.map (number n),keyList b.length H)]
  | .fork b ls l r, E =>
    schedule l (fun x y => E x y && Frontier.Schedule.route ls x y) ++
    schedule r (fun x y => E x y && !Frontier.Schedule.route ls x y) ++
    [(false,[],b.map (number n),keyList b.length H)]

private def rekey (u : Bank) (zs : List Pair) (d : Description) : Description :=
  let b := d.2.2.1
  (d.1,d.2.1,b,(keys (u.getD b.length []) zs).map decode)

private theorem rekey_eq (zs : List Pair) (scores : zs.map Scores.decode = H.sort (· ≤ ·))
    {k : ℕ} (b : List (Fin n)) (small : b.length ≤ k)
    (tag : Bool) (bits : Word) (rs : List Row) :
    rekey (bank (k+1)) zs (tag,bits,b.map (number n),rs) =
      (tag,bits,b.map (number n),keyList b.length H) := by
  have lookup : (bank (k+1)).getD b.length [] = allStates b.length := by
    have h : b.length < (bank (k+1)).length := by
      simpa only [bank,List.length_map,List.length_range] using Nat.lt_succ_of_le small
    rw [getD_of_lt _ h]
    simp only [bank,List.getElem_map,List.getElem_range]
  simp only [rekey,List.length_map,lookup,keys_eq _ zs H scores]

private theorem schedule_eq (zs : List Pair) (scores : zs.map Scores.decode = H.sort (· ≤ ·))
    (v : Weight (Fin n)) (s : Frontier.Schedule (Fin n)) (E : Arcs (Fin n))
    {k m : ℕ} (ok : s.Fits k m) :
    (Targets.layouts v s E).map (rekey (bank (k+1)) zs) = schedule H s E := by
  induction s generalizing E m with
  | tip b =>
    rw [Frontier.Schedule.Fits] at ok
    simp only [Targets.layouts,schedule,List.map_cons,List.map_nil,rekey_eq H zs scores b ok.1]
  | fork b ls l r il ir =>
    rw [Frontier.Schedule.Fits] at ok
    obtain ⟨small,_,_,_,left,right⟩ := ok
    simp only [Targets.layouts,schedule,List.map_append,List.map_cons,List.map_nil,
      il (fun x y => E x y && Frontier.Schedule.route ls x y) left,
      ir (fun x y => E x y && !Frontier.Schedule.route ls x y) right,rekey_eq H zs scores b small]

private theorem cap_fits {v : Weight (Fin n)} {s : Frontier.Schedule (Fin n)}
    {E : Arcs (Fin n)} {k m : ℕ} (ready : Sheets.Ready v s E) (ok : s.Fits k m) :
    s.Fits (min k n) m := by
  have short (b : List (Fin n)) (nd : b.Nodup) : b.length ≤ n := by
    rw [← List.toFinset_card_of_nodup nd]
    exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
  induction ready generalizing m with
  | leaf nd _ _ =>
    rw [Frontier.Schedule.Fits] at ok ⊢
    exact ⟨le_min ok.1 (short _ nd),ok.2⟩
  | join nd _ _ _ il ir =>
    rw [Frontier.Schedule.Fits] at ok ⊢
    obtain ⟨small,i,j,e,left,right⟩ := ok
    refine ⟨le_min small (short _ nd),i,j,e,?_,?_⟩
    · apply il
      exact left
    · apply ir
      exact right

end

theorem generate_eq (s : Source) :
    (generate s).1 = Guarded.rootMask (pairs s.1.code.N) (coversB s.1.code.rel) ∧
    (generate s).2.map unpack =
      schedule (windowOf s) (selected s.1) (coversB s.1.code.rel) := by
  obtain ⟨_,_,_,fit⟩ := selected_size s.1
  refine ⟨Targets.permissions_eq s.1,?_⟩
  let v := signed s.1.code.N s.2
  have sound := Sheets.selected_sound s.1 (fun _ _ => True) v _ (Sheets.window_span v)
  have ready := sound.ready (coversB s.1.code.rel)
    (fun _ _ e => ⟨Finset.mem_univ _,Finset.mem_univ _,of_decide_eq_true e⟩)
  let u := bank (depth s.1.code.N (guess s.1.code))
  let zs := Scores.ordered s
  have step (l : List Targets.Sheet) :
      (l.map (fill u zs)).map unpack = (l.map Targets.unpack).map (rekey u zs) := by
    simp only [List.map_map,Function.comp_def,fill,unpack,rekey,Targets.unpack]
  change ((Targets.generate s.1 s.2).2.2.map (fill u zs)).map unpack = _
  rw [step,Targets.generate_layouts]
  exact schedule_eq _ _ (Scores.ordered_eq s) v _ _ (cap_fits ready fit)

theorem generate_length (s : Source) : (generate s).2.length ≤ 2*s.1.code.N+1 := by
  simp only [generate,expand,List.length_map]
  exact Targets.generate_length s.2 s.1

end HasseJump.CountProgram.Window.Catalog
