import WindowLowDeg
open HubEndpointCheck
namespace ShapeReduction
set_option maxHeartbeats 2000000 in
theorem stripF_numeric (p δ:ℕ) (hp:3≤p) (hδ:2≤δ) (hδp:δ≤p-3)
 (hpar:(p*(δ+1))%2=0):
 let β:=beta p (p+δ)
 let s:=2*p+δ-β-1
 let h:=δ+1-2*β
 let w:=β*s+β-(p+β)*h
 1≤β ∧ 2*β≤δ ∧ 1≤s ∧ 1≤h ∧ β*s+β≥(p+β)*h ∧
 w%2=0 ∧ w≤2*s-2 ∧ (β=1→w≤s) := by
  dsimp only
  let β:=beta p (p+δ)
  let s:=2*p+δ-β-1
  let h:=δ+1-2*β
  let w:=β*s+β-(p+β)*h
  change 1≤β ∧ 2*β≤δ ∧ 1≤s ∧ 1≤h ∧ β*s+β≥(p+β)*h ∧ w%2=0 ∧ w≤2*s-2 ∧ (β=1→w≤s)
  obtain ⟨hβ,hβp,hB,hmin⟩:=beta_spec (p:=p) (r:=p+δ) hp (by omega)
  let b:ℕ:=(δ+4)/4
  have hb:1≤b:=by dsimp [b]; omega
  have hb2:2*b≤δ:=by dsimp [b]; omega
  have hbB:B p (p+δ) b:=by
    unfold B
    have hbi:0≤4*(b:ℤ)-δ-1:=by
      have hh:δ+1≤4*b:=by dsimp [b]; omega
      have hh':(δ:ℤ)+1≤4*(b:ℤ):=by exact_mod_cast hh
      omega
    have hbi':(1:ℤ)≤b:=by exact_mod_cast hb
    have hpi:0≤(p:ℤ):=by positivity
    push_cast
    nlinarith only [mul_nonneg hpi hbi,mul_nonneg (show (0:ℤ)≤b by omega) (show (0:ℤ)≤(b:ℤ)-1 by omega)]
  have hβb:β≤b:=by by_contra! hh; exact hmin b hb hh hbB
  have hβ2:2*β≤δ:=by omega
  have hs:1≤s:=by dsimp [s]; omega
  have hh:1≤h:=by dsimp [h]; omega
  have hsi:(s:ℤ)=2*(p:ℤ)+δ-β-1:=by
    dsimp [s]
    push_cast [Nat.cast_sub (show β≤2*p+δ by omega),Nat.cast_sub (show 1≤2*p+δ-β by omega)]
    ring
  have hhi:(h:ℤ)=δ+1-2*(β:ℤ):=by
    dsimp [h]
    push_cast [Nat.cast_sub (show 2*β≤δ+1 by omega)]
    rfl
  have hident:((β:ℤ)*s+β)-((p:ℤ)+β)*h=(p:ℤ)*(4*β-δ-1)+(β:ℤ)*(β-1):=by rw [hsi,hhi]; ring
  have hB':0≤(p:ℤ)*(4*β-δ-1)+(β:ℤ)*(β-1):=by
    unfold B at hB
    push_cast at hB
    convert hB using 1; ring
  have hnon:((p+β)*h)≤β*s+β:=by
    have h0:0≤((β:ℤ)*s+β)-((p:ℤ)+β)*h:=hident.symm ▸ hB'
    exact_mod_cast (show ((p:ℤ)+β)*h≤(β:ℤ)*s+β by omega)
  have hwi:(w:ℤ)=(p:ℤ)*(4*β-δ-1)+(β:ℤ)*(β-1):=by
    dsimp [w]
    push_cast [Nat.cast_sub hnon]
    exact hident
  have hwe:w%2=0:=by
    have hw0:(w:ℤ)%2=0:=by
      rw [hwi]
      have hpδ:((p:ℤ)*(δ+1))%2=0:=by exact_mod_cast hpar
      have hββ:((β:ℤ)*(β-1))%2=0:=by
        rw [Int.mul_emod]
        have hbmod:(β:ℤ)%2=0∨(β:ℤ)%2=1:=by omega
        rcases hbmod with h0|h1
        · simp [h0]
        · have h2:((β:ℤ)-1)%2=0:=by omega
          simp [h1,h2]
      have he:((p:ℤ)*(4*β-δ-1)+(β:ℤ)*(β-1))=4*(p*β)-(p:ℤ)*(δ+1)+(β:ℤ)*(β-1):=by ring
      rw [he]
      omega
    exact_mod_cast hw0
  have hsmall (he:β=1):w≤s:=by
    have hi:(w:ℤ)=(p:ℤ)*(3-δ):=by rw [hwi,he]; ring
    have hpδ:(0:ℤ)≤p:=by positivity
    have hdδ:(2:ℤ)≤δ:=by exact_mod_cast hδ
    have hws:(w:ℤ)≤p:=by nlinarith only [hi,mul_nonneg hpδ (show (0:ℤ)≤δ-2 by omega)]
    have hps:p≤s:=by dsimp [s]; omega
    exact le_trans (by exact_mod_cast hws) hps
  have hmax:w≤2*s-2:=by
    by_cases he:β=1
    · have hws:=hsmall he
      have hs2:2≤s:=by dsimp [s]; omega
      omega
    · have hneg:=hmin (β-1) (by omega) (by omega)
      unfold B at hneg
      push Not at hneg
      push_cast [Nat.cast_sub (show 1≤β by omega)] at hneg
      have hneg':(p:ℤ)*(4*((β:ℤ)-1)-δ-1)+((β:ℤ)-1)*((β:ℤ)-2)<0:=by
        convert hneg using 1; ring
      have hww:(w:ℤ)<4*(p:ℤ)+2*(β:ℤ)-2:=by nlinarith only [hwi,hneg']
      have h2b:(2:ℤ)*β≤δ:=by exact_mod_cast hβ2
      have hww':(w:ℤ)≤2*(s:ℤ)-1:=by omega
      have hnat:w≤2*s-1:=by
        have hnat':w+1≤2*s:=by exact_mod_cast (show (w:ℤ)+1≤2*(s:ℤ) by omega)
        omega
      omega
  exact ⟨hβ,hβ2,hs,hh,hnon,hwe,hmax,hsmall⟩
#print axioms stripF_numeric
end ShapeReduction
