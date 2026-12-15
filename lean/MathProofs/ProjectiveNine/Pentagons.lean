import MathProofs.ProjectiveNine.Accounts

namespace ProjectiveNine
open Finset
variable {F V : Type} [DecidableEq F] [DecidableEq V] (M : Frame F V)

/-- Each of the three pairs in the star has only one other endpoint. -/
theorem Frame.closedStar (x : V) :
    ∃ t : Finset V, t.card ≤ 4 ∧ x ∈ t ∧ ∀ y, M.Adj x y → y ∈ t := by
  obtain ⟨a,b,c,d,e,h,r⟩ := M.sectors x
  have u : x ∈ M.rim a := M.inc.mp (by simp [r])
  have v : x ∈ M.rim b := M.inc.mp (by simp [r])
  have w : x ∈ M.rim c := M.inc.mp (by simp [r])
  obtain ⟨p,_,i⟩ := M.meet d u v
  obtain ⟨q,_,j⟩ := M.meet e u w
  obtain ⟨s,_,k⟩ := M.meet h v w
  refine ⟨{x,p,q,s},?_,by simp,?_⟩
  · have a₁ := card_insert_le x {p,q,s}
    have a₂ := card_insert_le p {q,s}
    have a₃ := card_insert_le q {s}
    rw [card_singleton] at a₃
    omega
  · rintro y ⟨_,f,g,n,l,m,z,t⟩
    have r₁ := M.inc.mpr l
    have r₂ := M.inc.mpr m
    have h₁ : y ∈ M.rim a → y ∈ M.rim b → y ∈ ({x,p} : Finset V) :=
      fun yf yg => i ▸ mem_inter.mpr ⟨yf,yg⟩
    have h₂ : y ∈ M.rim a → y ∈ M.rim c → y ∈ ({x,q} : Finset V) :=
      fun yf yg => j ▸ mem_inter.mpr ⟨yf,yg⟩
    have h₃ : y ∈ M.rim b → y ∈ M.rim c → y ∈ ({x,s} : Finset V) :=
      fun yf yg => k ▸ mem_inter.mpr ⟨yf,yg⟩
    simp only [r,mem_insert,mem_singleton] at r₁ r₂ h₁ h₂ h₃ ⊢
    grind

variable [Fintype V] [Fintype F]

/-- If all faces are pentagons with four unmarked corners, the two
marked vertices would dominate ten vertices with two closed stars. -/
theorem Labelled.other {U : Finset V} {s : Survey F V} (p : Labelled M U s)
    (euler : Fintype.card V + 2 = 2*Fintype.card F) : ∃ f, s.face f ≠ 4 := by
  by_contra! same
  have size (f : F) : (M.rim f).card = 5 ∧ countU U (M.rim f) = 4 := by
    have t := p.fitsFace f
    rw [same] at t
    exact t.2.1 (by decide)
  have t (v : V) : (s.site v).times 4 = 3 := by
    rw [p.time]
    simp [same,bit,M.cubic]
  have a := p.count 4 (fun _ => 1)
  have b := p.count 4 (fun v => shade U v)
  simp only [t,same,bit,ite_true,mul_one,one_mul,sum_const,nsmul_eq_mul,card_univ,
    (size _).1] at a
  simp only [t,same,bit,ite_true,mul_one,← sum_mul,sum_shade,(size _).2] at b
  simp only [
    countU,univ_inter,sum_const,nsmul_eq_mul,card_univ] at b
  have cv : Fintype.card V = 10 := by omega
  let H := univ \ U
  have ch : H.card = 2 := by
    have k := card_sdiff_of_subset (subset_univ U)
    rw [card_univ] at k
    unfold H
    omega
  have hits (f : F) : ∃ y, y ∈ M.rim f ∧ y ∈ H := by
    have c := card_sdiff_add_card_inter (M.rim f) U
    have b₁ := (size f).1
    have b₂ := (size f).2
    unfold countU at b₂
    obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (M.rim f \ U).card by omega)
    exact ⟨y,(mem_sdiff.mp hy).1,mem_sdiff.mpr ⟨mem_univ y,(mem_sdiff.mp hy).2⟩⟩
  choose w hw wh using hits
  choose K small center ball using M.closedStar
  have cover : univ ⊆ H.biUnion K := by
    intro x _
    obtain ⟨f,u,g,v,ne,z⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
      (show H.card < (M.star x).card by rw [ch,M.cubic]; decide)
      (f := w) (fun f _ => wh f)
    refine mem_biUnion.mpr ⟨w f,wh f,?_⟩
    by_cases eq : w f = x
    · exact eq ▸ center (w f)
    exact ball _ _ ⟨eq,f,g,ne,hw f,z.symm ▸ hw g,M.inc.mp u,M.inc.mp v⟩
  have e := calc
    Fintype.card V = (#(univ : Finset V)) := card_univ.symm
    _ ≤ (H.biUnion K).card := card_le_card cover
    _ ≤ ∑ y ∈ H, (K y).card := card_biUnion_le
    _ ≤ ∑ _y ∈ H, 4 := sum_le_sum fun y _ => small y
    _ = 8 := by simp [ch]
  omega

end ProjectiveNine
