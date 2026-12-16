import MathProofs.PolyspacePoset.PrintJoin

/-! Exhausted singleton and recursive filters. The recursive
case sends both children at the shared temporary address, saves
each returned board, then refreshes the caller's board. -/
namespace PolyspacePoset.Store.Physical.Builder
open Machine Serial

variable {X : Type} {W : Scope X} {n a i : X → ℕ} {q o l r : ∀ x, Domain (n x)}

theorem ask_core (v : Bool) (k : Makes W i) (s : Span W (fun x => ids (q x)))
    (t : Span W (fun x => ids (o x))) (b : Makes W a) :
    PrintsAt W (fun x => raw (.ask (.core v (i x) (q x) (o x) (a x)))) :=
  (((((Marked.fixed W [v]).cat k.marked).cat s.marked).cat t.marked).cat b.marked).cons false
    |>.cons false |>.send

theorem print_fork (v : Bool) (m : Makes W n) (k : Makes W i) (s : Span W (fun x => ids (q x)))
    (t : Span W (fun x => ids (o x))) (u : Span W (fun x => ids (l x)))
    (w : Span W (fun x => ids (r x))) (b : Makes W a) :
    PrintsAt W (fun x => raw (forkPacket v (i x) (q x) (o x) (l x) (r x) (a x))) := by
  have size := m.board
  have left := b.add size
  have right := left.add size
  have temp := left.add (size.add size)
  have x := (ask_core v k u w temp).pair (temp.transfer left size)
  have y := (ask_core v k (s.minus u) (t.minus w) temp).pair (temp.transfer right size)
  have z := print_refresh v m s t u w left right b temp
  exact (x.pair y).pair (z.pair (temp.transfer b size))

abbrev DoneSingle (n : ℕ) := Domain n × Domain n × Domain n × ℕ
abbrev DoneFork (n : ℕ) := ℕ × Domain n × Domain n × Domain n × Domain n × ℕ

def finishSingle (v : Bool) (n : ℕ) (d : DoneSingle n) : Request (shape n) :=
  .pick (.single v d.1 d.2.1) [] d.2.2.1 d.2.2.2

def finishFork (v : Bool) (n : ℕ) (d : DoneFork n) : Request (shape n) :=
  .pick (.fork v d.1 d.2.1 d.2.2.1 d.2.2.2.1) [] d.2.2.2.2.1 d.2.2.2.2.2

theorem finish_single (v : Bool) : Serves (imageOf (finishSingle v)) := by
  apply field_program _ [true,true,false,false,v] (fun _ d =>
    putDomain d.1 ++ (putDomain d.2.1 ++ (putNat 0 ++ (putDomain d.2.2.1 ++ putNat d.2.2.2))))
    (by intros; simp [finishSingle,putTask,putFilter,
      show ∀ n, putDomain ([] : Domain n) = putNat 0 from fun _ => rfl])
  intro X W n f m a
  obtain ⟨s,a⟩ := a.domain
  obtain ⟨t,a⟩ := a.domain
  obtain ⟨u,a⟩ := a.scalar.2.domain
  exact print_single v m s t u a.last

theorem finish_fork (v : Bool) : Serves (imageOf (finishFork v)) := by
  apply field_program _ [true,true,false,true,v] (fun _ d =>
    putNat d.1 ++ (putDomain d.2.1 ++ (putDomain d.2.2.1 ++ (putDomain d.2.2.2.1 ++
      (putNat 0 ++ (putDomain d.2.2.2.2.1 ++ putNat d.2.2.2.2.2))))))
    (by intros; simp [finishFork,putTask,putFilter,
      show ∀ n, putDomain ([] : Domain n) = putNat 0 from fun _ => rfl])
  intro X W n f m a
  obtain ⟨k,a⟩ := a.scalar
  obtain ⟨s,a⟩ := a.domain
  obtain ⟨t,a⟩ := a.domain
  obtain ⟨u,a⟩ := a.domain
  obtain ⟨w,a⟩ := a.scalar.2.domain
  exact print_fork v m k s t u w a.last

theorem finish_program : Serves endPick := by
  have s := Serves.orAt 3 (finish_single true) (finish_single false)
    (by rintro n r ⟨d,rfl⟩; rfl) (by rintro n r ⟨d,rfl⟩; rfl)
  have f := Serves.orAt 3 (finish_fork true) (finish_fork false)
    (by rintro n r ⟨d,rfl⟩; rfl) (by rintro n r ⟨d,rfl⟩; rfl)
  have a := Serves.orAt 2 f s
    (by rintro n r (⟨d,rfl⟩|⟨d,rfl⟩) <;> rfl) (by rintro n r (⟨d,rfl⟩|⟨d,rfl⟩) <;> rfl)
  apply Serves.bitAt 1 last_program a
  intro n r g
  cases r with
  | pick c xs l a =>
    cases xs with
    | cons => contradiction
    | nil =>
      cases c with
      | single v q o =>
        cases v
        · exact ⟨false,rfl,Or.inr (Or.inr ⟨(q,o,l,a),rfl⟩)⟩
        · exact ⟨false,rfl,Or.inr (Or.inl ⟨(q,o,l,a),rfl⟩)⟩
      | fork v k q o t =>
        cases v
        · exact ⟨false,rfl,Or.inl (Or.inr ⟨(k,q,o,t,l,a),rfl⟩)⟩
        · exact ⟨false,rfl,Or.inl (Or.inl ⟨(k,q,o,t,l,a),rfl⟩)⟩
      | last h t => exact ⟨true,rfl,True.intro⟩
  | _ => contradiction

end PolyspacePoset.Store.Physical.Builder
