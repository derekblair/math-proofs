import MathProofs.TomarPencil.MixedTracks
import MathProofs.TomarPencil.SquareLayout

/-! Derive both terminal tests from incidences. The six omitted
triples belong to separate spreads through the prescribed block.
The last two tracks come from one further candidate. -/
namespace TomarPencil.Mixed
open Finset
variable {P L : Type*} [DecidableEq P] [DecidableEq L] {T : TD P L}
  {S : T.Skeleton} {F : Finset (Finset L)} {t : L}

/-- A chart indexes the nine side triples by (k,l). The normalized
left classes have label x+k. The right label array need only be Latin.
The two track families record incidences, without assuming any line
intersection bound or inequality between the final selected values. -/
structure Chart (S : T.Skeleton) (t : L) (F : Finset (Finset L)) where
  shared : Grid
  left : Grid
  right : Grid
  labels : Panel
  normal : NormalGrid shared
  leftSide : Side shared left
  rightSide : Side shared.transpose right
  latin : Latin labels
  diagonal : diagonalTest (reorder (sheet standard) left) (reorder labels right) = true
  point : ℕ → ℕ → ℕ → P
  separate : ∀ j < 3, ∀ k < 3, ∀ l < 3, k ≠ l → ∀ u v, point j k u ≠ point j l v
  spread : Bool → Vec → Finset L
  injective : ∀ (b : Bool) (x : Vec) (c : Bool) (y : Vec),
    Track (if b then labels else sheet standard) x → Track (if c then labels else sheet standard) y →
    spread b x = spread c y → b = c ∧ x = y
  lines : ∀ j < 3, ∀ (b : Bool) (x : Vec), Track (if b then labels else sheet standard) x →
    spread b x ∈ F ∧ ∃ m ∈ S.complete (spread b x), m ≠ t ∧
      ∀ k < 3, point j k ((if b then omittedB shared right j x else
        omittedA shared left j x).at3 k) ∈ S.block m
  lastA : Vec
  lastB : Vec
  trackA : Track (sheet standard) lastA
  trackB : Track labels lastB
  rest : Finset L
  member : rest ∈ F
  pair : ∀ k < 3, ∀ l < 3, ∃ m ∈ rest, ∃ n ∈ rest, m ≠ n ∧
    point ((k+3-l)%3) k (third shared left k l (lastA.at3 k)) ∈ S.block m ∧
    point ((k+3-l)%3) k (third shared.transpose right l k (lastB.at3 l)) ∈ S.block n

theorem two_agreements {p q : Vec} (h : 1 < agreements p q) :
    ∃ i < 3, ∃ j < 3, i ≠ j ∧ p.at3 i = q.at3 i ∧ p.at3 j = q.at3 j := by
  have cases : (p.x = q.x ∧ p.y = q.y) ∨ (p.x = q.x ∧ p.z = q.z) ∨
      (p.y = q.y ∧ p.z = q.z) := by
    unfold agreements same at h
    split_ifs at h <;> omega
  rcases cases with ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩
  · exact ⟨0,by decide,1,by decide,by decide,a,b⟩
  · exact ⟨0,by decide,2,by decide,by decide,a,b⟩
  exact ⟨1,by decide,2,by decide,by decide,a,b⟩

namespace Chart
variable (C : Chart S t F) (v : S.Vertex t F)

def line (b : Bool) (j : ℕ) (x : Vec) : Vec :=
  if b then omittedB C.shared C.right j x else omittedA C.shared C.left j x

include v in
theorem bound {j : ℕ} (hj : j < 3) (b : Bool) (x : Vec) (c : Bool) (y : Vec)
    (i : Track (if b then C.labels else sheet standard) x)
    (k : Track (if c then C.labels else sheet standard) y)
    (ne : ¬ (b = c ∧ x = y)) : agreements (C.line b j x) (C.line c j y) ≤ 1 := by
  obtain ⟨a,m,p,u,h⟩ := C.lines j hj b x i
  obtain ⟨d,n,q,w,g⟩ := C.lines j hj c y k
  by_contra! bad
  obtain ⟨r,hr,s,hs,z,e,f⟩ := two_agreements bad
  have same (l) (hl : l < 3) (eq : (C.line b j x).at3 l = (C.line c j y).at3 l) :
      C.point j l ((C.line b j x).at3 l) ∈ S.block m ∩ S.block n := by
    refine mem_inter.mpr ⟨h l hl,?_⟩
    rw [eq]
    exact g l hl
  have eq := S.unique (S.subset_complete (v.1 a) p) (S.subset_complete (v.1 d) q)
    (one_lt_card.mpr ⟨_,same _ hr e,_,same _ hs f,C.separate j hj r hr s hs z _ _⟩)
  subst n
  exact ne (C.injective _ _ _ _ i k (v.2.2.1 _ a _ d (m,t)
    (TD.pair_iff.mpr ⟨p,v.2.2.2.1 _ a,u⟩) (TD.pair_iff.mpr ⟨q,v.2.2.2.1 _ d,w⟩)))

include v in
theorem six_lines {r : Rule} (hr : r.valid) (e : C.labels = sheet r) :
    lineTest C.shared C.left C.right r = true := by
  apply each_of_forall
  intro j hj
  have ta (i) (hi : i < 3) : Track (sheet standard) (traceAt standard i) :=
    trace_track (by simp [Rule.valid,standard] : standard.valid) hi
  have tb (i) (hi : i < 3) : Track C.labels (traceAt r i) := e.symm ▸ trace_track hr hi
  simp only [six,Bool.and_eq_true]
  refine ⟨⟨distinct_of_forall _ ?_,distinct_of_forall _ ?_⟩,?_⟩
  · intro i hi m hm n
    rw [← left_trace,← left_trace]
    exact C.bound v hj false _ false _ (ta i hi) (ta m hm) (fun z => trace_ne hi hm n z.2)
  · intro i hi m hm n
    rw [← right_trace,← right_trace]
    exact C.bound v hj true _ true _ (tb i hi) (tb m hm) (fun z => trace_ne hi hm n z.2)
  refine all_of_forall _ _ fun i hi => all_of_forall _ _ fun m hm => decide_eq_true ?_
  rw [← left_trace,← right_trace]
  exact C.bound v hj false _ true _ (ta i hi) (tb m hm) (by simp)

include C v in
theorem diagram : Nonempty Diagram := by
  obtain ⟨r,hr,e⟩ := affine C.latin
  have h : standard.valid := by simp [Rule.valid,standard]
  obtain ⟨i,a,j⟩ := trajectory h C.trackA.1 C.trackA.2
  have t := C.trackB
  rw [e] at t
  obtain ⟨m,b,k⟩ := trajectory hr t.1 t.2
  have f := C.diagonal
  rw [e,by_rule h,by_rule hr] at f
  refine ⟨⟨C.shared,C.left,C.right,r,i,m,C.normal,C.leftSide,C.rightSide,
    hr,f,C.six_lines v hr e,a,b,?_⟩⟩
  refine each_of_forall fun u hu => each_of_forall fun w hw => ?_
  obtain ⟨p,g,q,d,n,x,y⟩ := C.pair u hu w hw
  rw [j,trace_read] at x
  rw [k,trace_read] at y
  simp only [standard,one_mul,third,Tri.at3,Nat.mod_mod] at x y
  simp only [bne_iff_ne,third,Tri.at3]
  intro eq
  rw [eq] at x
  exact disjoint_left.mp (S.apart_complete (v.1 C.member) (mem_union_left _ g)
    (mem_union_left _ d) n) x y

end Chart
end TomarPencil.Mixed
