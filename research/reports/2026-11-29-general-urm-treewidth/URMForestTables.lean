import URMForestOrdered
import URMForestSchedule

/-!
The ordered forest machine agrees with the score projection of every
coefficient table. The induction bounds proposals before any collision,
so it covers the losing operand as well as the winner.
-/
set_option autoImplicit false
namespace URMForestLift.Reduction.Summary.Bits.Program.Ordered
open URMChoice Scores URMBitRun.Graph PacketGraph
attribute [local instance] ForestTrial.eqKey
variable {p w t m n k R : ℕ} {A : Type} [CommRing A]

theorem signed {z : ℤ} (le : Bitmap.width m w ≤ R) (h : z.natAbs ≤ m*2^w) :
    (BitVec.ofInt R z).toInt = z := by
  obtain ⟨u,hu,rfl⟩ := Bitmap.extendWidth le
  exact Bitmap.signed z (h.trans (Nat.mul_le_mul_right _ hu))

variable {B : Type} {X : A} (f : Model X B R t)

theorem scaleRow (x : Value A) (ys : Rows (State (t+1)) A) :
    Typed.scale f.a (f.save x) (ys.map (row f.save)) =
      (URMChoice.extend x ys).map (row f.save) := by
  simp only [Typed.scale,URMChoice.extend,List.map_map,Function.comp_def,row,f.product]

theorem insert {x : State (t+1) × Value A} {xs}
    (le : Bitmap.width m w ≤ R) (h : Safe (m*2^w) (x::xs)) :
    Typed.put f.a (row f.save x) (xs.map (row f.save)) =
      (put x.1 x.2 xs).map (row f.save) := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    obtain ⟨j,v⟩ := y
    obtain ⟨hx,bx⟩ := h _ List.mem_cons_self
    obtain ⟨hy,by'⟩ := h.tail _ List.mem_cons_self
    have tail : Safe (m*2^w) (x::ys) := by
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact ⟨hx,bx⟩
      · exact h.tail.tail _ hz
    rw [List.map_cons,Typed.put,put,ih tail]
    simp only [row,same hx hy]
    split
    · rw [List.map_cons]
      simp only [row,f.collision x.2 v (signed le bx) (signed le (z := v.1) by')]
    · rfl

theorem collected {xs : Rows (State (t+1)) A}
    (le : Bitmap.width m w ≤ R) (h : Safe (m*2^w) xs) :
    Typed.collect f.a (xs.map (row f.save)) = (collect xs).map (row f.save) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨j,v⟩ := x
    have tail := ih h.tail
    unfold Typed.collect at tail ⊢
    rw [List.map_cons,List.foldr_cons,tail,collect]
    apply insert f le
    intro y hy
    rcases List.mem_cons.mp hy with rfl|hy
    · exact h _ List.mem_cons_self
    · exact h.tail.fold y hy

def Tables (w n : ℕ) (xs : Rows (State (t+1)) A)
    (ys : Typed.Rows (ForestKey.Key (t+1)) B) :=
  Safe (n*2^w) xs ∧ ys = xs.map (row f.save)

theorem Tables.fold {xs : Rows (State (t+1)) A} {ys} (le : Bitmap.width m w ≤ R)
    (count : n ≤ m) (h : Tables f w n xs ys) :
    Tables f w n (collect xs) (Typed.collect f.a ys) := by
  refine ⟨h.1.fold,?_⟩
  rw [h.2]
  exact collected f le fun x hx =>
    ⟨(h.1 x hx).1,(h.1 x hx).2.trans (Nat.mul_le_mul_right _ count)⟩

private theorem flatten {α β γ δ : Type} (xs : List α) (a : α → β) (b : γ → δ)
    (f : α → List γ) (g : β → List δ)
    (eq : ∀ x ∈ xs, g (a x) = (f x).map b) :
    (xs.map a).flatMap g = (xs.flatMap f).map b := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons,List.flatMap_cons,List.flatMap_cons,List.map_append,eq x List.mem_cons_self,
      ih (fun z hz => eq z (List.mem_cons_of_mem _ hz))]

theorem Tables.unaryRow {xs : Rows (State (t+1)) A} {ys} (h : Tables f w n xs ys)
    (op : Script.Unary t) (delta : ∀ u, Good u → Safe (k*2^w) (one X op u)) :
    Tables f w (n+k) (bindRows xs (one X op)) (ys.flatMap (Typed.single f.a op)) := by
  constructor
  · rw [Nat.add_mul]
    exact h.1.bind delta
  · rw [h.2,bindRows]
    apply flatten
    intro x hx
    change Typed.scale f.a (f.save x.2) (f.a.unary op (label x.1)) = _
    rw [f.localRow op _ (h.1 x hx).1,scaleRow]

theorem Tables.pairRow {xs zs : Rows (State (t+1)) A} {ys us}
    (l : Tables f w n xs ys) (r : Tables f w k zs us) :
    Tables f w (n+k) (bindRows xs fun u => bindRows zs (join u))
      (ys.flatMap fun x => us.flatMap (Typed.pair f.a x)) := by
  constructor
  · rw [Nat.add_mul]
    apply l.1.bind
    intro u hu
    have delta (v) (hv : Good v) : Safe 0 (join (R := A) u v) := by
      intro y hy
      refine ⟨sound_join hu hv y hy,?_⟩
      rw [(join_contribution u v hy).2.score]
      exact Nat.le_refl _
    exact r.1.bind delta
  · rw [l.2,r.2,bindRows]
    apply flatten
    intro x hx
    rw [URMChoice.extend,bindRows,List.map_flatMap]
    apply flatten
    intro y hy
    change Typed.scale f.a (f.save x.2)
      (Typed.scale f.a (f.save y.2)
        (f.a.join (label x.1) (label y.1))) = _
    rw [f.combine _ _ (l.1 x hx).1 (r.1 y hy).1,scaleRow,scaleRow]
    rfl

theorem tables (d : Script.Code p w t) (le : Bitmap.width m w ≤ R)
    (count : (Simple.records d).length ≤ m) :
    Tables f w (Simple.records d).length (table (compile X (program d))) (Typed.solve f.a d) := by
  induction d with
  | leaf =>
    rw [program,compile,table,Typed.solve]
    apply Tables.fold f le count
    refine ⟨?_,f.leaf⟩
    intro x hx
    obtain rfl := List.mem_singleton.mp hx
    exact ⟨initial_good _,Nat.zero_le _⟩
  | add x i d ih =>
    rw [program,compile,table,Typed.solve]
    apply Tables.fold f le count
    apply Tables.unaryRow f (ih count) (k := 0) (.add i)
    intro u hu y hy
    refine ⟨sound_intro i hu y hy,?_⟩
    rw [(intro_contribution i u hy).score]
    exact Nat.zero_le _
  | drop x i d ih =>
    rw [program,compile,table,Typed.solve]
    apply Tables.fold f le count
    apply Tables.unaryRow f (ih count) (k := 0) (.drop i)
    intro u hu y hy
    refine ⟨sound_forget i hu y hy,?_⟩
    rw [(drop_contribution i u hy).score]
    exact Nat.zero_le _
  | edge e i j d ih =>
    rw [Simple.records,List.length_append,List.length_singleton] at count ⊢
    rw [program,compile,table,Typed.solve]
    apply Tables.fold f le count
    apply Tables.unaryRow f (ih (by omega)) (k := 1) (.edge i j e.2.1 e.2.2.1 e.2.2.2.toInt)
    intro u hu y hy
    refine ⟨sound_edge X i j e.2.1 e.2.2.1 e.2.2.2.toInt hu y hy,?_⟩
    rcases edge_contribution X i j e.2.1 e.2.2.1 e.2.2.2.toInt u hy with l|r
    · rw [l.2.score]; exact Nat.zero_le _
    · rw [r.2.2.2.score,Nat.one_mul]; exact Bitmap.amount true e.2.2.2
  | join l r il ir =>
    rw [Simple.records,List.length_append] at count ⊢
    rw [program,compile,table,Typed.solve]
    exact Tables.fold f le count (Tables.pairRow f (il (by omega)) (ir (by omega)))

end URMForestLift.Reduction.Summary.Bits.Program.Ordered
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Ordered.signed
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Ordered.insert
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Ordered.collected
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Ordered.Tables.fold
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Ordered.Tables.unaryRow
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Ordered.Tables.pairRow
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Ordered.tables
