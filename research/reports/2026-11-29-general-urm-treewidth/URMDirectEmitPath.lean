import URMDirectEmitPass
import URMDirectEmitGroups

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Carry
open KeyBits

/-- Storage path for one bank. Each turn includes every idle head,
and the live archive is unchanged throughout. The last two marks
of an accepted row are included at its exit. -/
inductive Path : Bank → FreeSides → Bank → FreeSides → ℕ → Prop where
  | stay (z : Bank) (f : FreeSides) : Path z f z f (occupied z f)
  | row (z : Bank) (f g : FreeSides) (xs ys : List Bool) (h : ℕ)
      (legs : appendRow z xs ys f g h) (exitOK : occupied (accept xs ys z) g ≤ h) :
      Path z f (accept xs ys z) g h
  | openGroup (z : Bank) (f : FreeSides) :
      Path z f (enter z) {f with items := f.items.tail} (occupied z f+2)
  | closeGroup (z : Bank) (f g : FreeSides) (h : ℕ)
      (leg : endFrame z f g h) (exitOK : occupied (leave z) g ≤ h) :
      Path z f (leave z) g h
  | chain {z u v : Bank} {f g k : FreeSides} {i j : ℕ} :
      Path z f u g i → Path u g v k j → Path z f v k (max i j)

theorem follow {z u : Bank} (h : Emits z u) (f : FreeSides) :
    z.cost ≤ u.cost ∧ ∃ g high, Path z f u g high ∧ occupied u g ≤ high ∧
      high+z.cost ≤ occupied z f+u.cost := by
  induction h generalizing f with
  | refl z => exact ⟨le_rfl,f,_,.stay z f,le_rfl,le_rfl⟩
  | push z xs ys =>
    obtain ⟨price,g,legs,finish⟩ := append_row z xs ys f
    exact ⟨by omega,g,_,.row z f g xs ys _ legs finish,finish,by omega⟩
  | beginGroup z =>
    refine ⟨?_,_,_,.openGroup z f,?_,?_⟩
    all_goals simp only [enter,occupied,FreeSides.size,List.length_tail,List.length_cons] <;> omega
  | endGroup z i s tags =>
    obtain ⟨price,g,leg,finish⟩ := end_frame z i s tags f
    exact ⟨by omega,g,_,.closeGroup z f g _ leg finish,finish,by omega⟩
  | trans _ _ first last =>
    obtain ⟨p,g,i,left,hg,hi⟩ := first f
    obtain ⟨q,k,j,right,hk,hj⟩ := last g
    exact ⟨p.trans q,k,max i j,.chain left right,hk.trans (le_max_right _ _),by omega⟩

/-- Initialize the five stops by overwriting old cells. Use the
emptied plain tape for both field shuttles, then for the raw pile. -/
theorem emit_path {step : Bank → Bank} (writes : Writes step) (f : FreeSides) :
    let z := step fresh
    ∃ g high, Path fresh (loadBank fresh f) z g high ∧
      g.size ≤ high ∧ high ≤ f.size + z.cost := by
  intro z
  obtain ⟨_,g,high,path,used,paid⟩ := follow (writes fresh) (loadBank fresh f)
  have debit := load_le fresh f
  refine ⟨g,high,path,?_,?_⟩
  · unfold occupied at used
    omega
  · have start : occupied fresh (loadBank fresh f) = 5 + (loadBank fresh f).size := rfl
    rw [start] at paid
    change high+10 ≤ 5+(loadBank fresh f).size+z.cost at paid
    omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Carry
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Carry.follow
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Carry.emit_path
