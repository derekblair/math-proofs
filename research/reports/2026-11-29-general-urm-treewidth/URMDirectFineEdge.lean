import URMDirectFineFields

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Control.Fine
open KeyBits (tag tag_length)
variable {α : Type} {k : ℕ} (f : Ports α)

theorem words_path (e : Bus (k+1) × Bus (k+1)) (xs s : List Bool) (z : α) :
    Path f (.word true (List.ofFn e.1 ++ (List.ofFn e.2 ++ xs)) (false::s) (Sequential.Serial.Memory.Frame.marks (k+1)) [] z)
      (12*(2*(k+1))+8)
      (.down xs (true::true::false::saved (names e) s) (Sequential.Serial.Memory.Frame.marks (k+1)) (f.enterOne z)) := by
  have first := word_path f true (List.ofFn e.1) (List.ofFn e.2 ++ xs) (false::s) [] z
  have last := word_path f false (List.ofFn e.2) xs (cells (List.ofFn e.1).reverse (false::s)) [] z
  simp only [List.length_ofFn,List.append_nil,extraWord,Bool.false_eq_true,if_false,
    if_pos (rfl : true = true),afterWord] at first last
  rw [show 12*(2*(k+1))+8 = 12*(k+1)+1+(12*(k+1)+7) by omega,
    saved,names,List.reverse_append,cells_append]
  exact append f first last

theorem edge_in (i j : ℕ) (e : Bus (k+1) × Bus (k+1)) (xs s : List Bool) (z : α) :
    Path f (.down (true::true::tag i (tag j (List.ofFn e.1 ++ (List.ofFn e.2 ++ xs))))
        s (Sequential.Serial.Memory.Frame.marks (k+1)) z)
      (7*(i+1+(j+1))+12*(2*(k+1))+18)
      (.down xs (true::true::false::saved (names e) (saved (tag i (tag j [])) s))
        (Sequential.Serial.Memory.Frame.marks (k+1)) (f.enterOne z)) := by
  let w := List.ofFn e.1 ++ (List.ofFn e.2 ++ xs)
  let c := Sequential.Serial.Memory.Frame.marks (k+1)
  have a := scan_path f .first i (tag j w) (false::s) c z
  have b := scan_path f .second j w (saved (tag i []) s) c z
  have u := words_path f e xs (saved (tag i (tag j [])) s) z
  have eq : saved (tag i (tag j [])) s =
      cells (tag j []).reverse (saved (tag i []) s) := by
    rw [saved,← tag_tail i (tag j []),List.reverse_append,cells_append] <;> rfl
  rw [eq] at u ⊢
  rw [show 7*(i+1+(j+1))+12*(2*(k+1))+18 =
    8+(7*(i+1)+0+(7*(j+1)+2+(12*(2*(k+1))+8))) by omega]
  exact Path.cons (u := .scan .first (tag i (tag j w)) (false::s) c z) rfl
    (append f a (append f b u))

theorem edge_out (i j : ℕ) (e : Bus (k+1) × Bus (k+1)) (xs s c : List Bool) (z : α) :
    Path f (.up xs (true::true::false::saved (names e) (saved (tag i (tag j [])) s)) c z)
      (7*(i+1+(j+1))+7*(2*(k+1))+15)
      (.up xs s c (f.edge (tag i (tag j [])) (names e) z)) := by
  let tags := tag i (tag j [])
  have a := restore_path f .names (names e) xs (saved tags s) c z
  have b := restore_path f (.slots (names e)) tags xs s c z
  rw [show 7*(i+1+(j+1))+7*(2*(k+1))+15 =
    9+(7*(names e).length+3+(7*tags.length+3)) by
      simp only [names,tags,List.length_append,List.length_ofFn,tag_length,List.length_nil]
      omega]
  exact Path.cons (u := .pop .names xs (saved (names e) (saved tags s)) c [] z) rfl
    (append f a b)

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Control.Fine
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Control.Fine.words_path
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Control.Fine.edge_in
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Control.Fine.edge_out
