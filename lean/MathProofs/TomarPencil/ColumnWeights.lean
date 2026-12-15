import MathProofs.TomarPencil.ColumnLabels

/-! The charge read from the three codes counts each zero once for each
of its incident cells. The common label in the first group occurs twice. -/
namespace TomarPencil.Board.Frame
open Finset Patterns Columns
variable {P L : Type*} [DecidableEq P] [DecidableEq L] {B : Board P L} {T : Test}
variable (F : B.Frame T) {x y z : P} {l : L}

theorem readU : (group 0 T.codes.1).Perm (F.U.toList.map F.mark) := by
  rw [F.codes]
  exact F.perm F.u (fun _ h => F.iu h)

theorem readRest : T.rest.Perm (F.V.toList.map F.mark ++ F.W.toList.map F.mark) := by
  rw [Test.rest,F.codes]
  exact (F.perm F.v (fun _ h => F.iv h)).append (F.perm F.w (fun _ h => F.iw h))

theorem readAll : T.marks.Perm
    (F.U.toList.map F.mark ++ (F.V.toList.map F.mark ++ F.W.toList.map F.mark)) :=
  F.readU.append F.readRest

theorem marks {v : Mark} : v ∈ T.marks ↔ ∃ x ∈ B.Z, F.mark x = v := by
  rw [F.readAll.mem_iff,F.h.valid.union_eq F.parts]
  simp only [List.mem_append,List.mem_map,mem_toList,mem_union]
  grind

theorem rest (a : x ∈ B.Z) (b : x ∉ F.U) : F.mark x ∈ T.rest := by
  rw [F.readRest.mem_iff]
  rw [F.h.valid.union_eq F.parts,mem_union,mem_union] at a
  rcases a with (k|k)|k
  · contradiction
  · exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨x,mem_toList.mpr k,rfl⟩))
  exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨x,mem_toList.mpr k,rfl⟩))

theorem two (ht : T ∈ tests) :
    ∃ x ∈ F.U, ∃ y ∈ F.U, x ≠ y ∧ F.mark x = base ∧ F.mark y = base := by
  obtain ⟨a,b,c,i,j,k,e⟩ := card_eq_three.mp (F.h.valid.part _ F.u).1
  have ha : a ∈ F.U := by simp [e]
  have hb : b ∈ F.U := by simp [e]
  have hc : c ∈ F.U := by simp [e]
  have s := (F.h.valid.part _ F.u).2
  have t := decode_mem _ (F.label (s ha)) _ (F.label (s hb)) _ (F.label (s hc))
  have eq : T.codes.1 = (F.mark a).2 + (F.mark b).2 + (F.mark c).2 := by
    rw [F.codes]
    change B.signature (F.p,F.q,F.r) F.U = _
    rw [e,F.signature3 _ _ _ i j k]
  rw [← eq] at t
  have r := double_base _ ht
  have step : ((F.mark a).2 = base.2 ∧ (F.mark b).2 = base.2) ∨
      ((F.mark a).2 = base.2 ∧ (F.mark c).2 = base.2) ∨
      ((F.mark b).2 = base.2 ∧ (F.mark c).2 = base.2) := by
    simp only [shuffles,List.mem_cons,List.not_mem_nil,or_false] at t r
    clear * - t r
    rcases t with t|t|t|t|t|t <;> rw [t] at r <;>
      simp only [Prod.mk.injEq] at r <;> grind
  have same (v) (h : v ∈ F.U) (w : (F.mark v).2 = base.2) : F.mark v = base :=
    Prod.ext (F.iu h) w
  rcases step with ⟨u,v⟩|⟨u,v⟩|⟨u,v⟩
  · exact ⟨a,ha,b,hb,i,same _ ha u,same _ hb v⟩
  · exact ⟨a,ha,c,hc,j,same _ ha u,same _ hc v⟩
  exact ⟨b,hb,c,hc,k,same _ hb u,same _ hc v⟩

theorem free (a : x ∈ F.U) (b : y ∈ F.U) (n : x ≠ y)
    (hx : F.mark x = base) (hy : F.mark y = base)
    (hz : z ∈ B.Z) (i : x ≠ z) (j : y ≠ z) : F.mark z ∈ T.free := by
  rw [Test.free,List.mem_cons]
  by_cases h : z ∈ F.U
  · left
    have e : F.U = {x,y,z} :=
      (eq_of_subset_of_card_le (insert_subset a (insert_subset b (singleton_subset_iff.mpr h)))
        (by rw [(F.h.valid.part _ F.u).1]; simp [n,i,j])).symm
    apply Prod.ext (F.iu h)
    have t : T.codes.1 = base.2 + base.2 + (F.mark z).2 := by
      rw [F.codes]
      change B.signature (F.p,F.q,F.r) F.U = _
      rw [e,F.signature3 _ _ _ n i j,hx,hy]
    change _ = T.codes.1 - 2 * base.2
    omega
  exact Or.inr (F.rest hz h)

def charge (l : L) := ∑ z ∈ B.ends l, T.fee (F.mark z)

theorem total : ∑ l ∈ B.grid F.p, F.charge l = T.mass := by
  let f (a : Mark) := (3 - first a) * T.fee a
  have e : T.mass = ∑ z ∈ B.Z, f (F.mark z) := by
    change (T.marks.map f).sum = _
    rw [(F.readAll.map f).sum_eq,List.map_append,List.map_append,List.sum_append,List.sum_append,
      List.map_map,List.map_map,List.map_map,sum_map_toList,sum_map_toList,sum_map_toList]
    rw [F.h.valid.union_eq F.parts,sum_union (disjoint_union_left.mpr
      ⟨F.h.valid.disj F.u F.w F.apart.2.1,F.h.valid.disj F.v F.w F.apart.2.2⟩),
      sum_union (F.h.valid.disj F.u F.v F.apart.1),add_assoc]
    rfl
  have expand (l) (hl : l ∈ B.grid F.p) :
      F.charge l = ∑ z ∈ B.Z, if z ∈ B.ends l then T.fee (F.mark z) else 0 := by
    rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (F.h.valid.edge _ _ hl).2.1]
    rfl
  rw [e,sum_congr rfl expand,sum_comm]
  apply sum_congr rfl
  intro z hz
  have d := F.h.degree_eq F.p _ hz
  have w : ((B.grid F.p).filter fun l => z ∈ B.ends l).card = 3 - first (F.mark z) := by
    rw [(F.digits hz).1]; unfold degree at d; omega
  rw [← sum_filter,sum_const,w,smul_eq_mul]

/-- A vertex with only one incidence has to use the forced edge. -/
theorem forced (hl : l ∈ B.grid F.p) (a : x ∈ B.ends l) (b : y ∈ B.ends l) (n : x ≠ y)
    (f : T.forced (F.mark x) = true) : first (F.mark y) = 2 := by
  simp only [Test.forced,Bool.and_eq_true,beq_iff_eq,List.any_eq_true,bne_iff_ne] at f
  obtain ⟨k,v,hv,ne,s⟩ := f
  obtain ⟨z,hz,rfl⟩ := F.marks.mp hv
  have u := (F.h.valid.edge _ _ hl).2.1 a
  obtain ⟨S,⟨hs,hx⟩,_⟩ := F.h.valid.split x u
  have t : z ∉ S := fun h => ne (F.constant hs h hx)
  have xy := F.h.valid.ends_eq hl a b n
  rw [(F.digits u).1] at k
  have z2 := (F.digits hz).1.symm.trans s
  obtain ⟨m,hm,c⟩ := F.h.forced hs hx (mem_sdiff.mpr ⟨hz,t⟩)
    (p := F.p) (Or.inr (by rw [k,z2]; decide))
  have h1 : (B.incident x F.p).card ≤ 1 := by
    change degree (B.grid F.p) B.ends x ≤ 1
    have := F.h.degree_eq F.p _ u
    omega
  have eq := card_le_one.mp h1 _ hm l (mem_filter.mpr ⟨hl,a⟩)
  rw [eq,xy,mem_insert,mem_singleton] at c
  rcases c with rfl|rfl
  · contradiction
  exact s

end TomarPencil.Board.Frame
