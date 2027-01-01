import MathProofs.HasseJump.ExpressionSaturatePeak

/-! # Writing just the colouring rows of the remaining searches

Use the palette of the returned piece. An empty request contributes the
single empty colouring, independently of that palette.
-/

namespace HasseJump.Clique.Search.Saturated.Local
open HasseTreedepth Param Slots.Syntax
open Parts (part Index)

variable (d : Bool)

def shape (q : Index) :=
  ((request d (part q.1 q.2)).code.N,(piece d q.1 q.2).1)

def rows (q : Index) := Coded.paintRows (shape d q).1 (shape d q).2

def directory (p : Poset) := ((List.range p.code.N).map fun i => rows d (p,i)).flatten

theorem shape_volume (p : Poset) (i : ℕ) :
    volume (shape d (p,i)).1 (shape d (p,i)).2 = work d (part p i) := by
  simp only [shape,piece_width,work_eq,request,volume]
  cases Woods.ready d (part p i) with
  | true => exact pow_zero _
  | false => rfl

theorem rows_length (p : Poset) (i : ℕ) : (rows d (p,i)).length = work d (part p i) := by
  rw [rows,Coded.paintRows_length,← shape_volume] <;> rfl

theorem directory_length (p : Poset) :
    (directory d p).length = ((List.range p.code.N).map fun i => work d (part p i)).sum := by
  simp only [directory,List.length_flatten,List.map_map,Function.comp_def,rows_length]

theorem peak_length (p : Poset) : peak d p ≤ (directory d p).length := by
  rw [directory_length]
  apply maxList_le
  exact fun _ m => List.single_le_sum (fun _ _ => Nat.zero_le _) _ m

theorem shape_time (M : CostModel) : Within M (fee d) (shape d) := by
  have lim (q : Index) : csize q ≤ fee d q := Nat.le_add_right _ _
  have r := ((Parts.pts_part (M := M)).comp (pts_request d)).comp (pts_posetCode.comp pts_N)
  exact (Within.of_pts r lim).pair ((piece_time d M).post PTS.fst)

theorem paint_time (M : CostModel) :
    Within M (fun a : ℕ × ℕ => volume a.1 a.2 + csize a)
      (fun a => Coded.paintRows a.1 a.2) := by
  let Q := Frontier.PowerPad (fun a : ℕ × ℕ => a.2+1) Prod.fst
  have v : PTS M fun q : Q => q.val := PTS.ident.recode fun _ => rfl
  have padded : PTS M fun q : Q => Coded.paintRows q.val.1.1 q.val.1.2 :=
    Coded.pts_paintRows v.fst'.fst' v.fst'.snd'
      (v.snd'.2.mono fun q => q.property.trans (by rw [csize_nat]; exact Nat.le_succ _))
  have base : PTS M fun a : ℕ × ℕ => a.2+1 := PTS.snd.add (PTS.const 1)
  refine ⟨Frontier.unpadPower (f := fun a : ℕ × ℕ => Coded.paintRows a.1 a.2)
    base PTS.fst padded,?_⟩
  let pack : ℕ × ℕ → Q := fun a => ⟨(a,volume a.1 a.2),le_rfl⟩
  let s := fun a : ℕ × ℕ => volume a.1 a.2 + csize a
  have bound : PolyIn (fun a => csize (pack a)) s := by
    refine (PolyIn.self.add (PolyIn.const 2)).mono fun a => ?_
    change csize (a,volume a.1 a.2) ≤ s a + 2
    rw [csize_prod,csize_nat]
    unfold s
    omega
  exact PolyIn.comp (f := pack) padded.2 bound

theorem rows_time (M : CostModel) : Within M (fee d) (rows d) := by
  have size := shape_time d M
  have cap : PolyIn (fun q => volume (shape d q).1 (shape d q).2) (fee d) := by
    apply PolyIn.self.mono
    rintro ⟨p,i⟩
    rw [shape_volume]
    exact (Nat.le_add_right _ _).trans (Nat.le_add_left _ _)
  exact size.comp (paint_time M) (cap.add size.2)

theorem directory_time (M : CostModel) : Within M (budget d) (directory d) :=
  (collect d (rows_time d M)).post PTS.flatten

end HasseJump.Clique.Search.Saturated.Local
