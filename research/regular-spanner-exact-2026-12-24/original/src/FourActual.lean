import DisjointLocal
import FourRoster
open Finset Classical GraphClassRows WindowStructure
namespace ShapeReduction
variable {n:ℕ}
theorem four_positive_actual_impossible (A:Fin n→Fin n→Bool) (Q:Fin n→Fin n→Prop) {k:ℕ}
    (hk:5≤k) (hn:k+4≤n) (hn10:11≤n)
    (hs:∀ x y,A x y=A y x) (_hl:∀ x,A x x=false)
    (hQdeg:∀ x,(univ.filter (Q x)).card=k)
    (hQloop:∀ x,¬Q x x) (hcover:∀ x y,Q x y→stripNear A univ x y)
    (hmin:∀ x,2≤GraphClassRows.d A x)
    (a b c d:Fin n) (hab:a≠b) (hac:a≠c) (had:a≠d)
    (hbc:b≠c) (hbd:b≠d) (hcd:c≠d)
    (h:Fin n→ℕ) (hh:∀ x,h x=GraphClassRows.d A x-2)
    (ha:1≤h a) (hb:1≤h b) (hc:1≤h c) (hd:1≤h d)
    (hAB:h a+h b=k-4) (hCD:h c+h d=k-4)
    (hzero:∀ x∉({a,b,c,d}:Finset (Fin n)),h x=0) : False := by
  let F:Finset (Fin n):={a,b,c,d}
  let U0:=univ.filter (fun x=>h x=0)
  let N:=fun x=>nbr A x
  let P:=U0.image N
  let μ:=fun B:Finset (Fin n)=>(U0.filter (fun x=>N x=B)).card
  let R:Finset (Finset (Fin n)):={{a,b},{c,d},{a,c},{b,d},{a,d},{b,c}}
  have hFcard:F.card=4:=by simp [F,card_insert_of_notMem,hab,hac,had,hbc,hbd,hcd]
  have hFpos:∀ x∈F,1≤h x:=by
    intro x hx
    simp only [F,mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl|rfl|rfl <;> assumption
  have h0eq:U0=univ\F:=by
    ext x
    simp only [U0,mem_filter,mem_univ,true_and,mem_sdiff]
    constructor
    · intro hz hF
      have hp:=hFpos x hF
      omega
    · exact hzero x
  have h0card:U0.card=n-4:=by
    rw [h0eq,card_sdiff_of_subset (subset_univ _),hFcard,card_univ,Fintype.card_fin]
  have hmax:∀ x,h x≤k-5:=by
    intro x
    by_cases hx:x∈F
    · simp only [F,mem_insert,mem_singleton] at hx
      rcases hx with rfl|rfl|rfl|rfl <;> omega
    · have hh:=hzero x hx
      omega
  have hdeg:∀ v,(N v).card=h v+2:=by
    intro v
    dsimp [N]
    rw [nbr_card,hh]
    have hm:=hmin v
    omega
  have hbud:∀ B:Finset (Fin n),0<μ B→k+μ B≤(∑ v∈B,h v)+5:=by
    intro B hB
    obtain ⟨x,hx⟩:=card_pos.mp hB
    have hx0: x∈U0:=(mem_filter.mp hx).1
    have hxB:N x=B:=(mem_filter.mp hx).2
    have h0:h x=0:=(mem_filter.mp hx0).2
    have hcB:B.card=2:=by rw [←hxB,hdeg,h0]
    obtain ⟨v,z,hvz,rfl⟩:=card_eq_two.mp hcB
    have hN:nbr A x∩univ={v,z}:=by simpa [N] using hxB
    have hb:=degree_two_shared_pair_budget A Q univ U0 h x v z hx0 (subset_univ _) hvz (mem_univ _) (mem_univ _)
      hs (hQloop x) (hQdeg x) (fun _ _=>mem_univ _) (hcover x)
      (fun y _=>by simpa [N] using le_of_eq (hdeg y)) hN
    rw [sum_pair hvz]
    have he:(U0.filter (fun y=>nbr A y∩univ={v,z}))=U0.filter (fun y=>N y={v,z}):=by ext y; simp [N]
    dsimp only at hb
    rw [he] at hb
    exact hb
  have hPsub:P⊆R:=by
    intro B hB
    obtain ⟨x,hx,rfl⟩:=mem_image.mp hB
    have hμ:0<μ (N x):=card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,rfl⟩⟩
    have h0:h x=0:=(mem_filter.mp hx).2
    have hcard:(N x).card=2:=by rw [hdeg,h0]
    have hpair:=hbud (N x) hμ
    obtain ⟨v,z,hvz,hpairEq⟩:=card_eq_two.mp hcard
    have hμ':0<μ ({v,z}:Finset (Fin n)):=by rwa [hpairEq] at hμ
    have hvF:v∈F:=by
      by_contra hV
      have hzmax:=hmax z
      have hv0:=hzero v hV
      rw [hpairEq,sum_pair hvz] at hpair
      omega
    have hzF:z∈F:=by
      by_contra hZ
      have hvmax:=hmax v
      have hz0:=hzero z hZ
      rw [hpairEq,sum_pair hvz] at hpair
      omega
    have hsub:N x⊆F:=by
      rw [hpairEq]
      exact insert_subset hvF (singleton_subset_iff.mpr hzF)
    exact four_pair_roster hab hac had hbc hbd hcd hsub hcard
  have hμeq:∑ B∈P,μ B=U0.card:=by
    dsimp [P,μ]
    simpa using (sum_fiberwise_of_maps_to (fun x hx=>mem_image_of_mem N hx) (fun _:Fin n=>(1:ℕ)))
  have hsum:=sum_le_sum_of_subset_of_nonneg hPsub (f:=μ) (fun _ _ _=>Nat.zero_le _)
  rw [hμeq] at hsum
  change U0.card≤∑ B∈({{a,b},{c,d},{a,c},{b,d},{a,d},{b,c}}:Finset (Finset (Fin n))),μ B at hsum
  rw [four_pair_sum μ hab hac had hbc hbd hcd,h0card] at hsum
  have h1:0<μ {a,b}→k+μ {a,b}≤h a+h b+5:=by intro h; simpa [sum_pair hab] using hbud {a,b} h
  have h2:0<μ {c,d}→k+μ {c,d}≤h c+h d+5:=by intro h; simpa [sum_pair hcd] using hbud {c,d} h
  have h3:0<μ {a,c}→k+μ {a,c}≤h a+h c+5:=by intro h; simpa [sum_pair hac] using hbud {a,c} h
  have h4:0<μ {b,d}→k+μ {b,d}≤h b+h d+5:=by intro h; simpa [sum_pair hbd] using hbud {b,d} h
  have h5:0<μ {a,d}→k+μ {a,d}≤h a+h d+5:=by intro h; simpa [sum_pair had] using hbud {a,d} h
  have h6:0<μ {b,c}→k+μ {b,c}≤h b+h c+5:=by intro h; simpa [sum_pair hbc] using hbud {b,c} h
  change n-4≤μ {a,b}+μ {c,d}+μ {a,c}+μ {b,d}+μ {a,d}+μ {b,c} at hsum
  have hcap:=four_positive_card_budget hk ha hb hc hd hAB hCD h1 h2 h3 h4 h5 h6
  omega
#print axioms four_positive_actual_impossible
end ShapeReduction
