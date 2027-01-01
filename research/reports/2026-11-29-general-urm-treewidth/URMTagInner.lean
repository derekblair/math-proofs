import URMTagMachine

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.EdgeTape.TagClock.Tapes
open Forest.TableTape Routing
variable {d : ℕ}

theorem keep_row (r x i y : Bus d) (g s : List Bool) (len : g.length = d)
    (more : (down i).value.2 = true) :
    let dst := (send (List.ofFn (concatenate x y)) s).1
    ∃ es, advance d (inside r x i y g s) =
      (inside r x (down i).value.1 (up y) (List.ofFn (up y)) dst,es) ∧
      Bill es (46*d+3) (d+d) := by
  intro dst
  obtain ⟨a,ha,pa⟩ := decr_eq i g len
  obtain ⟨b,hb,pb⟩ := emit_eq x (List.ofFn (down i).value.1) s List.length_ofFn
  obtain ⟨c,hc,pc⟩ := emit_eq y (List.ofFn x) ((List.ofFn x).reverse ++ s) List.length_ofFn
  obtain ⟨_,e,he,pe⟩ := incr_eq y (List.ofFn y) List.length_ofFn
  have h := (((pa.join (testing true)).join pb).join pc).join pe
  refine ⟨_,?_,h.adjust (by omega) (by omega)⟩
  simp only [advance,inside,ha,more,if_pos (rfl : true = true),if_true,hb,hc,he,dst,send_eq,Assembly.list_concat,
    List.reverse_append,List.append_assoc]

theorem leave_row (r x i y : Bus d) (g s : List Bool) (len : g.length = d)
    (stop : (down i).value.2 = false) :
    ∃ f k g' es, advance d (inside r x i y g s) =
      (outside r (up x) f k g' s,es) ∧ f.length = d ∧ k.length = d ∧ g'.length = d ∧
      Bill es (30*d+3) 0 := by
  obtain ⟨a,ha,pa⟩ := decr_eq i g len
  obtain ⟨b,hb,pb⟩ := clear_word (down i).value.1
  obtain ⟨c,hc,pc⟩ := clear_word y
  obtain ⟨_,e,he,pe⟩ := incr_eq x (List.ofFn (down i).value.1) List.length_ofFn
  have h := (((pa.join (testing false)).join pb).join pc).join pe
  refine ⟨(List.ofFn (down i).value.1).reverse,(List.ofFn y).reverse,List.ofFn (up x),
    _,?_,by simp,by simp,List.length_ofFn,h.adjust (by omega) (by omega)⟩
  simp only [advance,inside,ha,stop,Bool.false_eq_true,if_false,hb,hc,he,outside]

def rowWork (d n : ℕ) := n*(46*d+3)+(30*d+3)

theorem one_row (n : ℕ) (fit : n < 2^d) (r x y : Bus d) (g s : List Bool) (len : g.length = d) :
    ∃ f k g' es, Steps d (inside r x (digits d n) y g s) (n+1)
      (outside r (up x) f k g' ((row (digits d n) x y s 0).1)) es ∧
      f.length = d ∧ k.length = d ∧ g'.length = d ∧ Bill es (rowWork d n) (n*(d+d)) := by
  induction n generalizing y g s with
  | zero =>
    obtain ⟨f,k,l,a,h,hf,hk,hl,p⟩ := leave_row r x (digits d 0) y g s len (down_zero d)
    have run := Steps.next (by simp [inside]) h (.idle _)
    rw [List.append_nil] at run
    rw [row]
    simp only [down_zero,Bool.false_eq_true,if_false,dif_neg (show ¬ False by simp),
      rowWork,zero_mul,zero_add]
    exact ⟨f,k,l,a,run,hf,hk,hl,p⟩
  | succ n ih =>
    have pass := down_succ fit
    have more : (down (digits d (n+1))).value.2 = true := congrArg Prod.snd pass
    obtain ⟨a,h,p⟩ := keep_row r x (digits d (n+1)) y g s len more
    rw [pass] at h
    let dst := (send (List.ofFn (concatenate x y)) s).1
    obtain ⟨f,k,l,b,u,hf,hk,hl,q⟩ := ih (by omega) (up y) (List.ofFn (up y)) dst List.length_ofFn
    have run := Steps.next (by simp [inside]) h u
    refine ⟨f,k,l,a ++ b,?_,hf,hk,hl,(p.join q).adjust (by unfold rowWork; ring) (by ring)⟩
    rw [row]
    have small : n < 2^d := by omega
    simp only [dif_pos more,if_pos more]
    simp only [pass,row_eq n small]
    rw [row_eq n small] at run
    exact run

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.EdgeTape.TagClock.Tapes
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.EdgeTape.TagClock.Tapes.keep_row
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.EdgeTape.TagClock.Tapes.leave_row
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.EdgeTape.TagClock.Tapes.one_row
