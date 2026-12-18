import Lean
namespace PetersenTriangleGeometry

abbrev Vtx := Nat × Nat
def Valid (k : Nat) (u : Vtx) : Prop := u.1 < k ∧ u.2 < 6

inductive Forward (k : Nat) : Vtx → Vtx → Prop
  | spoke {i r} : i < k → r < 3 → Forward k (i,r) (i,r+3)
  | triangle {i r s} : i < k → 3 ≤ r → r < s → s < 6 → Forward k (i,r) (i,s)
  | rail {i r} : i+1 < k → r < 3 → Forward k (i,r) (i+1,r)
  | seam {r} : 0 < k → r < 3 → Forward k (k-1,r) (0,(r+1)%3)

def Adj (k : Nat) (x y : Vtx) : Prop := Forward k x y ∨ Forward k y x

def embed (cut : Nat) (u : Vtx) : Vtx :=
  (if u.1 < cut then u.1 else u.1+4,u.2)

def fresh (cut : Nat) (u : Vtx) : Vtx := (cut+u.1,u.2)

def Crossing (k cut : Nat) (x y : Vtx) : Prop :=
  x.2<3 ∧ x.1+1=cut ∧
  if cut=k then y=(0,(x.2+1)%3) else y=(cut,x.2)

theorem embed_inj (cut : Nat) : Function.Injective (embed cut) := by
  rintro ⟨i,r⟩ ⟨j,s⟩ H
  have hc := congrArg Prod.fst H
  have hr := congrArg Prod.snd H
  change (if i<cut then i else i+4) = (if j<cut then j else j+4) at hc
  change r=s at hr
  have hh : i=j := by split at hc <;> split at hc <;> omega
  exact Prod.ext hh hr

theorem fresh_inj (cut : Nat) : Function.Injective (fresh cut) := by
  rintro ⟨i,r⟩ ⟨j,s⟩ H
  have hc := congrArg Prod.fst H
  have hr := congrArg Prod.snd H
  change cut+i=cut+j at hc
  change r=s at hr
  have : i=j := by omega
  subst i
  subst r
  rfl

theorem fresh_not_old {cut : Nat} {u v : Vtx} (h : v.1 < 4) :
    embed cut u ≠ fresh cut v := by
  intro H
  have hc := congrArg Prod.fst H
  change (if u.1<cut then u.1 else u.1+4) = cut+v.1 at hc
  split at hc <;> omega

theorem embed_valid {k cut : Nat} {u : Vtx} (h : Valid k u) :
    Valid (k+4) (embed cut u) := by
  rcases h with ⟨hi,hr⟩
  refine ⟨?_,hr⟩
  change (if u.1<cut then u.1 else u.1+4) < k+4
  split <;> omega

theorem fresh_valid {k cut : Nat} {u : Vtx} (h : Valid 4 u) (c : cut≤k) :
    Valid (k+4) (fresh cut u) := by
  rcases h with ⟨hi,hr⟩
  refine ⟨?_,hr⟩
  change cut+u.1<k+4
  omega

theorem noncross_preserved {k c : Nat} {x y : Vtx}
    (hc : 0<c) (hle : c≤k) (h : Forward k x y) (H : ¬Crossing k c x y) :
    Forward (k+4) (embed c x) (embed c y) := by
  cases h with
  | @spoke i r hi hr =>
    by_cases t : i<c
    · simpa [embed,t] using (Forward.spoke (k:=k+4) (i:=i) (r:=r) (by omega) hr)
    · simpa [embed,t] using (Forward.spoke (k:=k+4) (i:=i+4) (r:=r) (by omega) hr)
  | @triangle i r s hi hr rs hs =>
    by_cases t : i<c
    · simpa [embed,t] using (Forward.triangle (k:=k+4) (i:=i) (r:=r) (s:=s) (by omega) hr rs hs)
    · simpa [embed,t] using (Forward.triangle (k:=k+4) (i:=i+4) (r:=r) (s:=s) (by omega) hr rs hs)
  | @rail i r hi hr =>
    have N : i+1 ≠ c := by
      intro eq
      apply H
      have t : c ≠ k := by omega
      simp [Crossing,hr,eq,t]
    by_cases t : i<c
    · have w : i+1<c := by omega
      simpa [embed,t,w] using (Forward.rail (k:=k+4) (i:=i) (r:=r) (by omega) hr)
    · have w : ¬i+1<c := by omega
      have hi' : i+4+1<k+4 := by omega
      simpa [embed,t,w,Nat.add_right_comm] using (Forward.rail (k:=k+4) (i:=i+4) (r:=r) hi' hr)
  | @seam r hk hr =>
    have N : c ≠ k := by
      intro eq
      apply H
      have hsub : k-1+1 = k := by omega
      simp [Crossing,hr,eq,hsub]
    have hl : ¬k-1 < c := by omega
    have eq : k-1+4=k+4-1 := by omega
    simpa [embed,hl,hc,eq] using (Forward.seam (k:=k+4) (r:=r) (by omega) hr)

theorem crossing_left {k c : Nat} {u v : Vtx}
    (cpos : 0<c) (cle : c≤k) (h : Crossing k c u v) :
    Forward (k+4) (embed c u) (fresh c (0,u.2)) := by
  rcases u with ⟨i,r⟩
  rcases h with ⟨hr,hi,_⟩
  change i+1=c at hi
  have t : i<c := by omega
  have w : i+1<k+4 := by omega
  simpa [embed,fresh,t,hi] using (Forward.rail (k:=k+4) (i:=i) (r:=r) w hr)

theorem crossing_right {k c : Nat} {u v : Vtx}
    (cpos : 0<c) (cle : c≤k) (h : Crossing k c u v) :
    Forward (k+4) (fresh c (3,u.2)) (embed c v) := by
  rcases h with ⟨hr,hi,h⟩
  by_cases b : c=k
  · have vEq : v=(0,(u.2+1)%3) := by simpa [b] using h
    rw [vEq]
    have eq : c+3=k+4-1 := by omega
    simpa [fresh,embed,cpos,eq] using (Forward.seam (k:=k+4) (r:=u.2) (by omega) hr)
  · have vEq : v=(c,u.2) := by simpa [b] using h
    rw [vEq]
    simpa [fresh,embed,Nat.add_assoc] using (Forward.rail (k:=k+4) (i:=c+3) (r:=u.2) (by omega) hr)

theorem old_or_fresh {k c : Nat} (hc : c≤k) {v : Vtx} (hv : Valid (k+4) v) :
    (∃ u, Valid k u ∧ embed c u = v) ∨
    (∃ u, Valid 4 u ∧ fresh c u = v) := by
  rcases v with ⟨i,r⟩
  rcases hv with ⟨hi,hr⟩
  change i < k+4 at hi
  change r < 6 at hr
  by_cases l : i<c
  · exact Or.inl ⟨(i,r), ⟨by change i<k; omega,hr⟩,by simp [embed,l]⟩
  by_cases m : i<c+4
  · refine Or.inr ⟨(i-c,r),⟨?_,hr⟩,?_⟩
    · change i-c<4; omega
    · have eq : c+(i-c)=i := by omega
      simp [fresh,eq]
  · refine Or.inl ⟨(i-4,r),⟨?_,hr⟩,?_⟩
    · change i-4<k; omega
    · have eq : i-4+4=i := by omega
      have b : ¬i-4<c := by omega
      simp [embed,b,eq]

def SeamAt (k : Nat) (x y : Vtx) : Prop :=
  x.1=k-1 ∧ x.2<3 ∧ y=(0,(x.2+1)%3)

theorem fresh_nonseam {k c : Nat} {x y : Vtx} (hck : c≤k)
    (h : Forward 4 x y) (hn : ¬SeamAt 4 x y) :
    Forward (k+4) (fresh c x) (fresh c y) := by
  cases h with
  | @spoke i r hi hr =>
    exact Forward.spoke (k:=k+4) (i:=c+i) (r:=r) (by omega) hr
  | @triangle i r s hi hr rs hs =>
    exact Forward.triangle (k:=k+4) (i:=c+i) (r:=r) (s:=s) (by omega) hr rs hs
  | @rail i r hi hr =>
    simpa [fresh,Nat.add_assoc] using
      (Forward.rail (k:=k+4) (i:=c+i) (r:=r) (by omega) hr)
  | @seam r hk hr =>
    exact (hn (by simp [SeamAt,hr])).elim

#print axioms embed_inj
#print axioms fresh_not_old
#print axioms old_or_fresh
#print axioms fresh_nonseam

#print axioms noncross_preserved
#print axioms crossing_left
#print axioms crossing_right
end PetersenTriangleGeometry
