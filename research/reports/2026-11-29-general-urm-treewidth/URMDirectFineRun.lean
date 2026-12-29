import URMDirectFineEdge

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Control.Fine
open KeyBits (tag tag_length)
open Linker.Producer
variable {α : Type} {t k : ℕ} (f : Ports α)

theorem unary_path (d : Bool) (i : ℕ) (ys xs s c : List Bool) (z u : α) (p : ℕ)
    (h : ∀ l, Path f (.down ys l c (f.enterOne z)) p (.up xs l c u)) :
    Path f (.down (true::false::d::tag i ys) s c z) (p+14*(i+1)+34)
      (.up xs s c (f.one d (tag i []) u)) := by
  let l := true::true::true::d::saved (tag i []) s
  have a := scan_path f (.single d) i ys (false::s) c z
  have b := restore_path f (.single d) (tag i []) xs s c u
  rw [tag_length,List.length_nil,add_zero] at b
  have ret : Path f (.up xs l c u) (12+(7*(i+1)+3)) (.up xs s c (f.one d (tag i []) u)) :=
    .cons (u := .pop (.single d) xs (saved (tag i []) s) c [] u) rfl b
  rw [show p+14*(i+1)+34 = 11+(7*(i+1)+8+(p+(12+(7*(i+1)+3)))) by omega]
  exact Path.cons (u := .scan (.single d) (tag i ys) (false::s) c z) rfl
    (append f a (append f (h l) ret))

theorem prefix_path (o : Outline (t+1) k) (xs s : List Bool) (z : α) :
    Path f (.down (outlineBits o ++ xs) s (Sequential.Serial.Memory.Frame.marks (k+1)) z) (charge o)
      (.up xs s (Sequential.Serial.Memory.Frame.marks (k+1)) (fold f o z)) := by
  let c := Sequential.Serial.Memory.Frame.marks (k+1)
  induction o generalizing xs s z with
  | leaf => exact single f _
  | add i u ih | drop i u ih =>
    simp only [outlineBits,List.cons_append,append_field,charge,fold]
    apply unary_path
    exact fun l => ih xs l (f.enterOne z)
  | edge i j e o ih =>
    let l := true::true::false::saved (names e) (saved (tag i.val (tag j.val [])) s)
    have a := edge_in f i.val j.val e (outlineBits o ++ xs) s z
    have b := edge_out f i.val j.val e xs s c (fold f o (f.enterOne z))
    simp only [outlineBits,List.cons_append,append_field,List.append_assoc,charge,fold]
    let n := i.val+1+(j.val+1)
    rw [show charge o+14*n+19*(2*(k+1))+33 =
      7*n+12*(2*(k+1))+18+(charge o+(7*n+7*(2*(k+1))+15)) by omega]
    exact append f a (append f (ih xs l (f.enterOne z)) b)
  | join l r il ir =>
    let u := fold f l (f.enterTwo z)
    let v := fold f r (f.left u)
    have back : Path f (.up xs (true::false::s) c v) 6 (.up xs s c (f.right v)) :=
      single f _
    have right := append f (ir xs (true::false::s) (f.left u)) back
    have mid : Path f (.up (outlineBits r ++ xs) (false::true::s) c u)
        (10+(charge r+6)) (.up xs s c (f.right v)) :=
      .cons (u := .down (outlineBits r ++ xs) (true::false::s) c (f.left u)) rfl right
    simp only [outlineBits,List.cons_append,List.append_assoc,charge,fold]
    rw [show charge l+charge r+26 = 10+(charge l+(10+(charge r+6))) by omega]
    exact Path.cons (u := .down (outlineBits l ++ (outlineBits r ++ xs))
      (false::true::s) c (f.enterTwo z)) rfl
      (append f (il (outlineBits r ++ xs) (false::true::s) (f.enterTwo z)) mid)

theorem full_path (o : Outline (t+1) k) (xs : List Bool) (z : α) :
    Path f (.down (outlineBits o ++ xs) [false,false] (Sequential.Serial.Memory.Frame.marks (k+1)) z) (charge o+6)
      (.done xs [] (Sequential.Serial.Memory.Frame.marks (k+1)) (fold f o z)) :=
  append f (prefix_path f o xs [false,false] z) (single f _)

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Control.Fine
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Control.Fine.unary_path
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Control.Fine.prefix_path
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Control.Fine.full_path
