import FourActual
open Finset Classical GraphClassRows WindowStructure
namespace ShapeReduction
variable {n:ℕ}
theorem one_large_endpoint_impossible (A:Fin n→Fin n→Bool) (Q:Fin n→Fin n→Prop) {k:ℕ}
    (hk:5≤k) (hn:k+4≤n)
    (hs:∀ x y,A x y=A y x) (hl:∀ x,A x x=false)
    (hQdeg:∀ x,(univ.filter (Q x)).card=k)
    (hQloop:∀ x,¬Q x x) (hcover:∀ x y,Q x y→stripNear A univ x y)
    (hmin:∀ x,2≤GraphClassRows.d A x)
    (a c d:Fin n) (hac:a≠c) (had:a≠d) (hcd:c≠d)
    (h:Fin n→ℕ) (hh:∀ x,h x=GraphClassRows.d A x-2)
    (ha:h a=k-4) (hc:1≤h c) (hd:1≤h d) (hCD:h c+h d=k-4)
    (hzero:∀ x∉({a,c,d}:Finset (Fin n)),h x=0) : False := by
  let U0:=univ.filter (fun x=>h x=0)
  let R:=univ\insert a (nbr A a)
  let μ:=((U0.filter (fun x=>nbr A x={c,d}))).card
  have hdeg:∀ v,(nbr A v).card=h v+2:=by
    intro v
    rw [nbr_card,hh]
    have hm:=hmin v
    omega
  have haN:a∉nbr A a:=by simp [nbr,hl]
  have hRcard:R.card+((h a+2)+1)=n:=by
    have h:=card_sdiff_add_card_eq_card (subset_univ (insert a (nbr A a)))
    change R.card+(insert a (nbr A a)).card=univ.card at h
    rw [card_insert_of_notMem haN,hdeg,card_univ,Fintype.card_fin] at h
    exact h
  have hRbig:5≤R.card:=by omega
  have hmax:∀ v,v≠a→h v≤k-5:=by
    intro v hva
    by_cases hv:v∈({a,c,d}:Finset (Fin n))
    · simp only [mem_insert,mem_singleton] at hv
      rcases hv with he|rfl|rfl
      · contradiction
      · omega
      · omega
    · have hh:=hzero v hv
      omega
  have hloc:∀ v:Fin n,k≤(∑ z∈nbr A v,h z)+2*h v+4:=by
    intro v
    have hh:=U_local_excess A Q univ univ h v (mem_univ _) (mem_univ _) hs hl (hQloop v) (hQdeg v)
      (fun _ _=>mem_univ _) (hcover v)
      (fun y _=>by rw [inter_univ,hdeg]; simp [indicator])
      (by rw [inter_univ,hdeg])
    simpa using hh
  have hRzero:∀ x∈R,h x=0→nbr A x={c,d}:=by
    intro x hx hx0
    have hxa:x≠a:=fun he=>(mem_sdiff.mp hx).2 (mem_insert.mpr (Or.inl he))
    have hAx:a∉nbr A x:=by
      intro hxA
      have hh:x∈nbr A a:=by simp [nbr,hs a x,(mem_filter.mp hxA).2]
      exact (mem_sdiff.mp hx).2 (mem_insert_of_mem hh)
    have hcard:(nbr A x).card=2:=by rw [hdeg,hx0]
    obtain ⟨v,z,hvz,hpair⟩:=card_eq_two.mp hcard
    have hvne:v≠a:=fun he=>hAx (he ▸ (by rw [hpair]; simp : v∈nbr A x))
    have hzne:z≠a:=fun he=>hAx (he ▸ (by rw [hpair]; simp : z∈nbr A x))
    have hsum:=hloc x
    rw [hpair,sum_pair hvz,hx0] at hsum
    have hvmax:=hmax v hvne
    have hzmax:=hmax z hzne
    have hvpos:0<h v:=by omega
    have hzpos:0<h z:=by omega
    have hvF:v∈({a,c,d}:Finset (Fin n)):=by
      by_contra hn
      have :=hzero v hn
      omega
    have hzF:z∈({a,c,d}:Finset (Fin n)):=by
      by_contra hn
      have :=hzero z hn
      omega
    simp only [mem_insert,mem_singleton] at hvF hzF
    rcases hvF with hh|rfl|rfl <;> rcases hzF with hh|rfl|rfl <;> first | contradiction | simpa [pair_comm] using hpair
  have hμ:μ≤1:=by
    by_cases h0:μ=0
    · omega
    · have hp:0<μ:=by omega
      obtain ⟨x,hx⟩:=card_pos.mp hp
      have hx0:x∈U0:=(mem_filter.mp hx).1
      have hxN:nbr A x∩univ={c,d}:=by simpa using (mem_filter.mp hx).2
      have hb:=degree_two_shared_pair_budget A Q univ U0 h x c d hx0 (subset_univ _) hcd (mem_univ _) (mem_univ _) hs (hQloop x) (hQdeg x) (fun _ _=>mem_univ _) (hcover x)
        (fun v _=>by rw [inter_univ,hdeg]) hxN
      simp only [inter_univ] at hb
      change k+μ≤h c+h d+5 at hb
      omega
  have hRsub:R⊆({c,d}:Finset (Fin n))∪U0.filter (fun x=>nbr A x={c,d}):=by
    intro x hx
    by_cases hx0:h x=0
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hx0⟩,hRzero x hx hx0⟩)
    · have hxF:x∈({a,c,d}:Finset (Fin n)):=by
        by_contra hh
        exact hx0 (hzero x hh)
      have hxa:x≠a:=fun he=>(mem_sdiff.mp hx).2 (mem_insert.mpr (Or.inl he))
      exact mem_union_left _ (by simpa [hxa] using hxF)
  have hRle:=card_le_card hRsub
  have hU:=card_union_le (s:=({c,d}:Finset (Fin n))) (t:=U0.filter (fun x=>nbr A x={c,d}))
  rw [card_pair hcd] at hU
  change (({c,d}:Finset (Fin n))∪U0.filter (fun x=>nbr A x={c,d})).card≤2+μ at hU
  omega
#print axioms one_large_endpoint_impossible
end ShapeReduction
