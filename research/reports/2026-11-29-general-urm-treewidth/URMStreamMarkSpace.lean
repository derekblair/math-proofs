import URMStreamMarkDevice

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Marks.Head
open KeyBits Linker.Template
variable {α : Type} {f : Marks.Field α}

/-- At return the live prefix is restored. Popped cells remain on
the right, so that list has grown exactly when a push first reached
a new cell. The space argument counts cells above the entry head. -/
def Footprint (p : Codec α) (d : Device f) (space : α → ℕ) (x : α) : Prop :=
  ∀ l r tail : List Bool,
    let a := d.run l r (p.write x ++ tail)
    a.result.value.rest = tail ∧ a.right.length = max r.length (space x)

/-- Before the first pop all marks are live. During the first item
only the remaining marks and stop are live. The rest of the list
then starts with exactly that shorter header. -/
def peak (space : α → ℕ) : List α → ℕ
  | [] => 1
  | x::xs => max (xs.length+2) (max (xs.length+1+space x) (peak space xs))

theorem peak_bounds (space h : α → ℕ) (xs : List α) (cap : ∀ x, space x ≤ h x) :
    xs.length+1 ≤ peak space xs ∧ peak space xs ≤ listPrice h xs := by
  induction xs with
  | nil => exact ⟨le_rfl,le_rfl⟩
  | cons x xs ih =>
    have head := cap x
    simp only [peak,listPrice,List.length_cons,List.map_cons,List.sum_cons] at ih ⊢
    constructor <;> omega

theorem fill_right (j : ℕ) (s tail l r : List Bool) :
    (fill (tag j s ++ tail) l r).2.length = r.length - j := by
  induction j generalizing l r with
  | zero => rfl
  | succ j ih =>
    simp only [tag,List.cons_append,fill,ih,List.length_tail]
    <;> omega

theorem pop_space (p : Codec α) (d : Device f) (space : α → ℕ) (xs : List α)
    (ok : ∀ x ∈ xs, Footprint p d space x) (l r tail : List Bool) :
    let z := pop d (tag xs.length l) r (xs.flatMap p.write ++ tail)
    z.result.value.rest = tail ∧
      z.right.length = max (xs.length+1+r.length) (peak space xs) := by
  induction xs generalizing r with
  | nil =>
    simp only [List.length_nil,tag,List.flatMap_nil,List.nil_append,pop,List.length_cons,peak]
    exact ⟨rfl,by omega⟩
  | cons x xs ih =>
    let a := d.run (tag xs.length l) (true::r) (p.write x ++ (xs.flatMap p.write ++ tail))
    have head := ok x (by simp) (tag xs.length l) (true::r) (xs.flatMap p.write ++ tail)
    have sub := ih (r := a.right) (fun y hy => ok y (List.mem_cons_of_mem _ hy))
    dsimp only [a] at sub
    simp only [List.length_cons,tag,List.flatMap_cons,List.append_assoc,pop,Device.restores,
      head.1,sub.1,sub.2,head.2,peak]
    exact ⟨rfl,by omega⟩

theorem nested_space (p : Codec α) (d : Device f) (space : α → ℕ) (xs : List α)
    (ok : ∀ x ∈ xs, Footprint p d space x) :
    Footprint (series p) (nested d) (peak space) xs := by
  intro l r tail
  let a := fill (tag xs.length (xs.flatMap p.write) ++ tail) (false::l) r.tail
  have sub := pop_space p d space xs ok l a.2 tail
  dsimp only [a] at sub
  have head := save_tag xs.length (xs.flatMap p.write) tail 0 l
  simp only [tag,zero_add] at head
  have room := (peak_bounds space space xs (fun _ => le_rfl)).1
  simp only [nested,runList,series,fill_eq,head,sub.1,sub.2,fill_right,List.length_tail]
  exact ⟨rfl,by omega⟩

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Marks.Head
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Marks.Head.peak_bounds
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Marks.Head.fill_right
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Marks.Head.pop_space
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Marks.Head.nested_space
