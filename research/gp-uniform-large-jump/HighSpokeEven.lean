import Std
namespace HighSpoke
set_option maxHeartbeats 10000000
abbrev K (a b : Int) := 2*a+2*b+2
abbrev R (b : Int) := 2*b+1
abbrev M (a b : Int) := 2*K a b+R b

def At (a b i s x : Int) : Prop :=
  (∃ j : Int, 0 ≤ j ∧ j < a ∧ i=8*j+0 ∧ s=0 ∧ x=K a b-2-2*j) ∨
  (∃ j : Int, 0 ≤ j ∧ j < a ∧ i=8*j+1 ∧ s=1 ∧ x=K a b-2-2*j) ∨
  (∃ j : Int, 0 ≤ j ∧ j < a ∧ i=8*j+2 ∧ s=1 ∧ x=M a b-2-2*j) ∨
  (∃ j : Int, 0 ≤ j ∧ j < a ∧ i=8*j+3 ∧ s=0 ∧ x=M a b-2-2*j) ∨
  (∃ j : Int, 0 ≤ j ∧ j < a ∧ i=8*j+4 ∧ s=0 ∧ x=M a b-3-2*j) ∨
  (∃ j : Int, 0 ≤ j ∧ j < a ∧ i=8*j+5 ∧ s=1 ∧ x=M a b-3-2*j) ∨
  (∃ j : Int, 0 ≤ j ∧ j < a ∧ i=8*j+6 ∧ s=1 ∧ x=K a b-3-2*j) ∨
  (∃ j : Int, 0 ≤ j ∧ j < a ∧ i=8*j+7 ∧ s=0 ∧ x=K a b-3-2*j) ∨
  (∃ j : Int, 0 ≤ j ∧ j < R b ∧ i=8*a+j ∧ s=0 ∧ x=R b-1-j) ∨
  (i=8*a+R b+0 ∧ s=0 ∧ x=M a b-1) ∨
  (i=8*a+R b+1 ∧ s=1 ∧ x=M a b-1) ∨
  (i=8*a+R b+2 ∧ s=1 ∧ x=K a b-1) ∨
  (i=8*a+R b+3 ∧ s=0 ∧ x=K a b-1) ∨
  (i=8*a+R b+4 ∧ s=0 ∧ x=K a b) ∨
  (i=8*a+R b+5 ∧ s=1 ∧ x=K a b) ∨
  (i=8*a+R b+6 ∧ s=1 ∧ x=0) ∨
  (i=8*a+R b+7 ∧ s=1 ∧ x=M a b-K a b) ∨
  (i=8*a+R b+8 ∧ s=0 ∧ x=M a b-K a b) ∨
  (∃ j : Int, 0 ≤ j ∧ j < b ∧ i=8*a+R b+9+10*j+0 ∧ s=0 ∧ x=M a b-K a b-2*j-1) ∨
  (∃ j : Int, 0 ≤ j ∧ j < b ∧ i=8*a+R b+9+10*j+1 ∧ s=1 ∧ x=M a b-K a b-2*j-1) ∨
  (∃ j : Int, 0 ≤ j ∧ j < b ∧ i=8*a+R b+9+10*j+2 ∧ s=1 ∧ x=R b-2*j-1) ∨
  (∃ j : Int, 0 ≤ j ∧ j < b ∧ i=8*a+R b+9+10*j+3 ∧ s=1 ∧ x=M a b-K a b+R b-2*j-1) ∨
  (∃ j : Int, 0 ≤ j ∧ j < b ∧ i=8*a+R b+9+10*j+4 ∧ s=0 ∧ x=M a b-K a b+R b-2*j-1) ∨
  (∃ j : Int, 0 ≤ j ∧ j < b ∧ i=8*a+R b+9+10*j+5 ∧ s=0 ∧ x=M a b-K a b+R b-2*j-2) ∨
  (∃ j : Int, 0 ≤ j ∧ j < b ∧ i=8*a+R b+9+10*j+6 ∧ s=1 ∧ x=M a b-K a b+R b-2*j-2) ∨
  (∃ j : Int, 0 ≤ j ∧ j < b ∧ i=8*a+R b+9+10*j+7 ∧ s=1 ∧ x=R b-2*j-2) ∨
  (∃ j : Int, 0 ≤ j ∧ j < b ∧ i=8*a+R b+9+10*j+8 ∧ s=1 ∧ x=M a b-K a b-2*j-2) ∨
  (∃ j : Int, 0 ≤ j ∧ j < b ∧ i=8*a+R b+9+10*j+9 ∧ s=0 ∧ x=M a b-K a b-2*j-2)
theorem ranges (ha : 0 < a) (hb : 0 ≤ b) (h : At a b i s x) :
    0 ≤ i ∧ i < 2*M a b ∧ (s=0 ∨ s=1) ∧ 0 ≤ x ∧ x < M a b := by
  unfold At at h
  rcases h with ⟨j, hj, hj', hi, hs,hx⟩ | ⟨j, hj, hj', hi, hs,hx⟩ | ⟨j, hj, hj', hi, hs,hx⟩ | ⟨j, hj, hj', hi, hs,hx⟩ | ⟨j, hj, hj', hi, hs,hx⟩ | ⟨j, hj, hj', hi, hs,hx⟩ | ⟨j, hj, hj', hi, hs,hx⟩ | ⟨j, hj, hj', hi, hs,hx⟩ | ⟨j, hj, hj', hi, hs,hx⟩ | ⟨hi,hs,hx⟩ | ⟨hi,hs,hx⟩ | ⟨hi,hs,hx⟩ | ⟨hi,hs,hx⟩ | ⟨hi,hs,hx⟩ | ⟨hi,hs,hx⟩ | ⟨hi,hs,hx⟩ | ⟨hi,hs,hx⟩ | ⟨hi,hs,hx⟩ | ⟨j, hj, hj', hi, hs,hx⟩ | ⟨j, hj, hj', hi, hs,hx⟩ | ⟨j, hj, hj', hi, hs,hx⟩ | ⟨j, hj, hj', hi, hs,hx⟩ | ⟨j, hj, hj', hi, hs,hx⟩ | ⟨j, hj, hj', hi, hs,hx⟩ | ⟨j, hj, hj', hi, hs,hx⟩ | ⟨j, hj, hj', hi, hs,hx⟩ | ⟨j, hj, hj', hi, hs,hx⟩ | ⟨j, hj, hj', hi, hs,hx⟩ <;> simp only [K,R,M] at * <;> omega

theorem functional (h : At a b i s x) (h' : At a b i s' x') (ha : 0 < a) (hb : 0 ≤ b) :
    s = s' ∧ x = x' := by
  unfold At at h
  rcases h with ⟨j, hj, hj', hi, hs,hx⟩ | ⟨j, hj, hj', hi, hs,hx⟩ | ⟨j, hj, hj', hi, hs,hx⟩ | ⟨j, hj, hj', hi, hs,hx⟩ | ⟨j, hj, hj', hi, hs,hx⟩ | ⟨j, hj, hj', hi, hs,hx⟩ | ⟨j, hj, hj', hi, hs,hx⟩ | ⟨j, hj, hj', hi, hs,hx⟩ | ⟨j, hj, hj', hi, hs,hx⟩ | ⟨hi,hs,hx⟩ | ⟨hi,hs,hx⟩ | ⟨hi,hs,hx⟩ | ⟨hi,hs,hx⟩ | ⟨hi,hs,hx⟩ | ⟨hi,hs,hx⟩ | ⟨hi,hs,hx⟩ | ⟨hi,hs,hx⟩ | ⟨hi,hs,hx⟩ | ⟨j, hj, hj', hi, hs,hx⟩ | ⟨j, hj, hj', hi, hs,hx⟩ | ⟨j, hj, hj', hi, hs,hx⟩ | ⟨j, hj, hj', hi, hs,hx⟩ | ⟨j, hj, hj', hi, hs,hx⟩ | ⟨j, hj, hj', hi, hs,hx⟩ | ⟨j, hj, hj', hi, hs,hx⟩ | ⟨j, hj, hj', hi, hs,hx⟩ | ⟨j, hj, hj', hi, hs,hx⟩ | ⟨j, hj, hj', hi, hs,hx⟩ <;>
    unfold At at h' <;> rcases h' with ⟨z,hz,hz',hi',hs',hx'⟩ | ⟨z,hz,hz',hi',hs',hx'⟩ | ⟨z,hz,hz',hi',hs',hx'⟩ | ⟨z,hz,hz',hi',hs',hx'⟩ | ⟨z,hz,hz',hi',hs',hx'⟩ | ⟨z,hz,hz',hi',hs',hx'⟩ | ⟨z,hz,hz',hi',hs',hx'⟩ | ⟨z,hz,hz',hi',hs',hx'⟩ | ⟨z,hz,hz',hi',hs',hx'⟩ | ⟨hi',hs',hx'⟩ | ⟨hi',hs',hx'⟩ | ⟨hi',hs',hx'⟩ | ⟨hi',hs',hx'⟩ | ⟨hi',hs',hx'⟩ | ⟨hi',hs',hx'⟩ | ⟨hi',hs',hx'⟩ | ⟨hi',hs',hx'⟩ | ⟨hi',hs',hx'⟩ | ⟨z,hz,hz',hi',hs',hx'⟩ | ⟨z,hz,hz',hi',hs',hx'⟩ | ⟨z,hz,hz',hi',hs',hx'⟩ | ⟨z,hz,hz',hi',hs',hx'⟩ | ⟨z,hz,hz',hi',hs',hx'⟩ | ⟨z,hz,hz',hi',hs',hx'⟩ | ⟨z,hz,hz',hi',hs',hx'⟩ | ⟨z,hz,hz',hi',hs',hx'⟩ | ⟨z,hz,hz',hi',hs',hx'⟩ | ⟨z,hz,hz',hi',hs',hx'⟩ <;> simp only [K,R,M] at * <;> omega

theorem injective (h : At a b i s x) (h' : At a b j s x) (ha : 0 < a) (hb : 0 ≤ b) : i = j := by
  unfold At at h
  rcases h with ⟨j, hj, hj', hi, hs,hx⟩ | ⟨j, hj, hj', hi, hs,hx⟩ | ⟨j, hj, hj', hi, hs,hx⟩ | ⟨j, hj, hj', hi, hs,hx⟩ | ⟨j, hj, hj', hi, hs,hx⟩ | ⟨j, hj, hj', hi, hs,hx⟩ | ⟨j, hj, hj', hi, hs,hx⟩ | ⟨j, hj, hj', hi, hs,hx⟩ | ⟨j, hj, hj', hi, hs,hx⟩ | ⟨hi,hs,hx⟩ | ⟨hi,hs,hx⟩ | ⟨hi,hs,hx⟩ | ⟨hi,hs,hx⟩ | ⟨hi,hs,hx⟩ | ⟨hi,hs,hx⟩ | ⟨hi,hs,hx⟩ | ⟨hi,hs,hx⟩ | ⟨hi,hs,hx⟩ | ⟨j, hj, hj', hi, hs,hx⟩ | ⟨j, hj, hj', hi, hs,hx⟩ | ⟨j, hj, hj', hi, hs,hx⟩ | ⟨j, hj, hj', hi, hs,hx⟩ | ⟨j, hj, hj', hi, hs,hx⟩ | ⟨j, hj, hj', hi, hs,hx⟩ | ⟨j, hj, hj', hi, hs,hx⟩ | ⟨j, hj, hj', hi, hs,hx⟩ | ⟨j, hj, hj', hi, hs,hx⟩ | ⟨j, hj, hj', hi, hs,hx⟩ <;>
    unfold At at h' <;> rcases h' with ⟨z,hz,hz',hi',hs',hx'⟩ | ⟨z,hz,hz',hi',hs',hx'⟩ | ⟨z,hz,hz',hi',hs',hx'⟩ | ⟨z,hz,hz',hi',hs',hx'⟩ | ⟨z,hz,hz',hi',hs',hx'⟩ | ⟨z,hz,hz',hi',hs',hx'⟩ | ⟨z,hz,hz',hi',hs',hx'⟩ | ⟨z,hz,hz',hi',hs',hx'⟩ | ⟨z,hz,hz',hi',hs',hx'⟩ | ⟨hi',hs',hx'⟩ | ⟨hi',hs',hx'⟩ | ⟨hi',hs',hx'⟩ | ⟨hi',hs',hx'⟩ | ⟨hi',hs',hx'⟩ | ⟨hi',hs',hx'⟩ | ⟨hi',hs',hx'⟩ | ⟨hi',hs',hx'⟩ | ⟨hi',hs',hx'⟩ | ⟨z,hz,hz',hi',hs',hx'⟩ | ⟨z,hz,hz',hi',hs',hx'⟩ | ⟨z,hz,hz',hi',hs',hx'⟩ | ⟨z,hz,hz',hi',hs',hx'⟩ | ⟨z,hz,hz',hi',hs',hx'⟩ | ⟨z,hz,hz',hi',hs',hx'⟩ | ⟨z,hz,hz',hi',hs',hx'⟩ | ⟨z,hz,hz',hi',hs',hx'⟩ | ⟨z,hz,hz',hi',hs',hx'⟩ | ⟨z,hz,hz',hi',hs',hx'⟩ <;> simp only [K,R,M] at * <;> omega

def Adj (a b s x t y : Int) : Prop :=
  (s ≠ t ∧ x=y) ∨
  (s=0 ∧ t=0 ∧ (y=x+1 ∨ x=y+1 ∨ y=x+M a b-1 ∨ x=y+M a b-1)) ∨
  (s=1 ∧ t=1 ∧ (y=x+K a b ∨ x=y+K a b ∨ y=x+M a b-K a b ∨ x=y+M a b-K a b))

theorem consecutive (h : At a b i s x) (h' : At a b (i+1) t y)
    (ha : 0 < a) (hb : 0 ≤ b) : Adj a b s x t y := by
  unfold At at h
  rcases h with ⟨j, hj, hj', hi, hs,hx⟩ | ⟨j, hj, hj', hi, hs,hx⟩ | ⟨j, hj, hj', hi, hs,hx⟩ | ⟨j, hj, hj', hi, hs,hx⟩ | ⟨j, hj, hj', hi, hs,hx⟩ | ⟨j, hj, hj', hi, hs,hx⟩ | ⟨j, hj, hj', hi, hs,hx⟩ | ⟨j, hj, hj', hi, hs,hx⟩ | ⟨j, hj, hj', hi, hs,hx⟩ | ⟨hi,hs,hx⟩ | ⟨hi,hs,hx⟩ | ⟨hi,hs,hx⟩ | ⟨hi,hs,hx⟩ | ⟨hi,hs,hx⟩ | ⟨hi,hs,hx⟩ | ⟨hi,hs,hx⟩ | ⟨hi,hs,hx⟩ | ⟨hi,hs,hx⟩ | ⟨j, hj, hj', hi, hs,hx⟩ | ⟨j, hj, hj', hi, hs,hx⟩ | ⟨j, hj, hj', hi, hs,hx⟩ | ⟨j, hj, hj', hi, hs,hx⟩ | ⟨j, hj, hj', hi, hs,hx⟩ | ⟨j, hj, hj', hi, hs,hx⟩ | ⟨j, hj, hj', hi, hs,hx⟩ | ⟨j, hj, hj', hi, hs,hx⟩ | ⟨j, hj, hj', hi, hs,hx⟩ | ⟨j, hj, hj', hi, hs,hx⟩ <;>
    unfold At at h' <;> rcases h' with ⟨z,hz,hz',hi',hs',hx'⟩ | ⟨z,hz,hz',hi',hs',hx'⟩ | ⟨z,hz,hz',hi',hs',hx'⟩ | ⟨z,hz,hz',hi',hs',hx'⟩ | ⟨z,hz,hz',hi',hs',hx'⟩ | ⟨z,hz,hz',hi',hs',hx'⟩ | ⟨z,hz,hz',hi',hs',hx'⟩ | ⟨z,hz,hz',hi',hs',hx'⟩ | ⟨z,hz,hz',hi',hs',hx'⟩ | ⟨hi',hs',hx'⟩ | ⟨hi',hs',hx'⟩ | ⟨hi',hs',hx'⟩ | ⟨hi',hs',hx'⟩ | ⟨hi',hs',hx'⟩ | ⟨hi',hs',hx'⟩ | ⟨hi',hs',hx'⟩ | ⟨hi',hs',hx'⟩ | ⟨hi',hs',hx'⟩ | ⟨z,hz,hz',hi',hs',hx'⟩ | ⟨z,hz,hz',hi',hs',hx'⟩ | ⟨z,hz,hz',hi',hs',hx'⟩ | ⟨z,hz,hz',hi',hs',hx'⟩ | ⟨z,hz,hz',hi',hs',hx'⟩ | ⟨z,hz,hz',hi',hs',hx'⟩ | ⟨z,hz,hz',hi',hs',hx'⟩ | ⟨z,hz,hz',hi',hs',hx'⟩ | ⟨z,hz,hz',hi',hs',hx'⟩ | ⟨z,hz,hz',hi',hs',hx'⟩ <;> simp only [Adj,K,R,M] at * <;> omega
#print axioms ranges
#print axioms functional
#print axioms injective
#print axioms consecutive
theorem total (ha : 0 < a) (hb : 0 ≤ b) (hi : 0 ≤ i ∧ i < 2*M a b) :
    ∃ s x, At a b i s x := by
  by_cases hA : i < 8*a
  · have hc : i%8=0 ∨ i%8=1 ∨ i%8=2 ∨ i%8=3 ∨ i%8=4 ∨ i%8=5 ∨ i%8=6 ∨ i%8=7 := by simp only [K,R,M] at * <;> omega
    rcases hc with hc | hc | hc | hc | hc | hc | hc | hc
    · exact ⟨0, K a b-2-2*(i/8), Or.inl (⟨i/8, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega⟩)⟩
    · exact ⟨1, K a b-2-2*(i/8), Or.inr (Or.inl (⟨i/8, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega⟩))⟩
    · exact ⟨1, M a b-2-2*(i/8), Or.inr (Or.inr (Or.inl (⟨i/8, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega⟩)))⟩
    · exact ⟨0, M a b-2-2*(i/8), Or.inr (Or.inr (Or.inr (Or.inl (⟨i/8, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega⟩))))⟩
    · exact ⟨0, M a b-3-2*(i/8), Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨i/8, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega⟩)))))⟩
    · exact ⟨1, M a b-3-2*(i/8), Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨i/8, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega⟩))))))⟩
    · exact ⟨1, K a b-3-2*(i/8), Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨i/8, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega⟩)))))))⟩
    · exact ⟨0, K a b-3-2*(i/8), Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨i/8, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega⟩))))))))⟩
  · by_cases hR : i < 8*a+R b
    · exact ⟨0, R b-1-(i-8*a), Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨i-8*a, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega⟩)))))))))⟩
    · by_cases hC : i < 8*a+R b+9
      · have hc : i=8*a+R b+0 ∨ i=8*a+R b+1 ∨ i=8*a+R b+2 ∨ i=8*a+R b+3 ∨ i=8*a+R b+4 ∨ i=8*a+R b+5 ∨ i=8*a+R b+6 ∨ i=8*a+R b+7 ∨ i=8*a+R b+8 := by simp only [K,R,M] at * <;> omega
        rcases hc with hc | hc | hc | hc | hc | hc | hc | hc | hc
        · exact ⟨0, M a b-1, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega⟩))))))))))⟩
        · exact ⟨1, M a b-1, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega⟩)))))))))))⟩
        · exact ⟨1, K a b-1, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega⟩))))))))))))⟩
        · exact ⟨0, K a b-1, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega⟩)))))))))))))⟩
        · exact ⟨0, K a b, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega⟩))))))))))))))⟩
        · exact ⟨1, K a b, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega⟩)))))))))))))))⟩
        · exact ⟨1, 0, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega⟩))))))))))))))))⟩
        · exact ⟨1, M a b-K a b, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega⟩)))))))))))))))))⟩
        · exact ⟨0, M a b-K a b, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega⟩))))))))))))))))))⟩
      · let z := i-8*a-(2*b+1)-9
        have hc : z%10=0 ∨ z%10=1 ∨ z%10=2 ∨ z%10=3 ∨ z%10=4 ∨ z%10=5 ∨ z%10=6 ∨ z%10=7 ∨ z%10=8 ∨ z%10=9 := by simp only [K,R,M] at * <;> omega
        rcases hc with hc | hc | hc | hc | hc | hc | hc | hc | hc | hc
        · exact ⟨0, M a b-K a b-2*(z/10)-1, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨z/10, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega⟩)))))))))))))))))))⟩
        · exact ⟨1, M a b-K a b-2*(z/10)-1, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨z/10, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega⟩))))))))))))))))))))⟩
        · exact ⟨1, R b-2*(z/10)-1, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨z/10, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega⟩)))))))))))))))))))))⟩
        · exact ⟨1, M a b-K a b+R b-2*(z/10)-1, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨z/10, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega⟩))))))))))))))))))))))⟩
        · exact ⟨0, M a b-K a b+R b-2*(z/10)-1, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨z/10, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega⟩)))))))))))))))))))))))⟩
        · exact ⟨0, M a b-K a b+R b-2*(z/10)-2, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨z/10, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega⟩))))))))))))))))))))))))⟩
        · exact ⟨1, M a b-K a b+R b-2*(z/10)-2, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨z/10, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega⟩)))))))))))))))))))))))))⟩
        · exact ⟨1, R b-2*(z/10)-2, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨z/10, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega⟩))))))))))))))))))))))))))⟩
        · exact ⟨1, M a b-K a b-2*(z/10)-2, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨z/10, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega⟩)))))))))))))))))))))))))))⟩
        · exact ⟨0, M a b-K a b-2*(z/10)-2, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨z/10, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega⟩)))))))))))))))))))))))))))⟩
#print axioms total
theorem coverage (ha : 0 < a) (hb : 0 ≤ b) (hs : s=0 ∨ s=1) (hx : 0 ≤ x ∧ x < M a b) :
    ∃ i, At a b i s x := by
  by_cases hside : s=0
  · by_cases h0 : x < R b
    · exact ⟨8*a+(R b-1-x), Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨(R b-1-x), by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega⟩)))))))))⟩
    · by_cases h1 : x < K a b-1
      · by_cases hp : x%2=0
        · exact ⟨8*(((K a b-2-2*0)-x)/2)+0, Or.inl (⟨(((K a b-2-2*0)-x)/2), by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega⟩)⟩
        · exact ⟨8*(((K a b-3-2*0)-x)/2)+7, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨(((K a b-3-2*0)-x)/2), by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega⟩))))))))⟩
      · by_cases h2 : x=K a b-1
        · exact ⟨8*a+R b+3, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega⟩)))))))))))))⟩
        · by_cases h3 : x=K a b
          · exact ⟨8*a+R b+4, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega⟩))))))))))))))⟩
          · by_cases h4 : x=M a b-K a b
            · exact ⟨8*a+R b+8, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega⟩))))))))))))))))))⟩
            · by_cases h5 : x < M a b-K a b
              · by_cases hp : x%2=0
                · exact ⟨8*a+R b+9+10*(((M a b-K a b-2*0-1)-x)/2)+0, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨(((M a b-K a b-2*0-1)-x)/2), by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega⟩)))))))))))))))))))⟩
                · exact ⟨8*a+R b+9+10*(((M a b-K a b-2*0-2)-x)/2)+9, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨(((M a b-K a b-2*0-2)-x)/2), by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega⟩)))))))))))))))))))))))))))⟩
              · by_cases h6 : x < M a b-K a b+R b
                · by_cases hp : x%2=0
                  · exact ⟨8*a+R b+9+10*(((M a b-K a b+R b-2*0-2)-x)/2)+5, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨(((M a b-K a b+R b-2*0-2)-x)/2), by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega⟩))))))))))))))))))))))))⟩
                  · exact ⟨8*a+R b+9+10*(((M a b-K a b+R b-2*0-1)-x)/2)+4, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨(((M a b-K a b+R b-2*0-1)-x)/2), by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega⟩)))))))))))))))))))))))⟩
                · by_cases h7 : x < M a b-1
                  · by_cases hp : x%2=0
                    · exact ⟨8*(((M a b-3-2*0)-x)/2)+4, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨(((M a b-3-2*0)-x)/2), by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega⟩)))))⟩
                    · exact ⟨8*(((M a b-2-2*0)-x)/2)+3, Or.inr (Or.inr (Or.inr (Or.inl (⟨(((M a b-2-2*0)-x)/2), by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega⟩))))⟩
                  · exact ⟨8*a+R b+0, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega⟩))))))))))⟩
  · by_cases h0 : x=0
    · exact ⟨8*a+R b+6, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega⟩))))))))))))))))⟩
    · by_cases h1 : x < R b
      · by_cases hp : x%2=0
        · exact ⟨8*a+R b+9+10*(((R b-2*0-1)-x)/2)+2, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨(((R b-2*0-1)-x)/2), by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega⟩)))))))))))))))))))))⟩
        · exact ⟨8*a+R b+9+10*(((R b-2*0-2)-x)/2)+7, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨(((R b-2*0-2)-x)/2), by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega⟩))))))))))))))))))))))))))⟩
      · by_cases h2 : x < K a b-1
        · by_cases hp : x%2=0
          · exact ⟨8*(((K a b-2-2*0)-x)/2)+1, Or.inr (Or.inl (⟨(((K a b-2-2*0)-x)/2), by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega⟩))⟩
          · exact ⟨8*(((K a b-3-2*0)-x)/2)+6, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨(((K a b-3-2*0)-x)/2), by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega⟩)))))))⟩
        · by_cases h3 : x=K a b-1
          · exact ⟨8*a+R b+2, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega⟩))))))))))))⟩
          · by_cases h4 : x=K a b
            · exact ⟨8*a+R b+5, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega⟩)))))))))))))))⟩
            · by_cases h5 : x=M a b-K a b
              · exact ⟨8*a+R b+7, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega⟩)))))))))))))))))⟩
              · by_cases h6 : x < M a b-K a b
                · by_cases hp : x%2=0
                  · exact ⟨8*a+R b+9+10*(((M a b-K a b-2*0-1)-x)/2)+1, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨(((M a b-K a b-2*0-1)-x)/2), by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega⟩))))))))))))))))))))⟩
                  · exact ⟨8*a+R b+9+10*(((M a b-K a b-2*0-2)-x)/2)+8, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨(((M a b-K a b-2*0-2)-x)/2), by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega⟩)))))))))))))))))))))))))))⟩
                · by_cases h7 : x < M a b-K a b+R b
                  · by_cases hp : x%2=0
                    · exact ⟨8*a+R b+9+10*(((M a b-K a b+R b-2*0-2)-x)/2)+6, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨(((M a b-K a b+R b-2*0-2)-x)/2), by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega⟩)))))))))))))))))))))))))⟩
                    · exact ⟨8*a+R b+9+10*(((M a b-K a b+R b-2*0-1)-x)/2)+3, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨(((M a b-K a b+R b-2*0-1)-x)/2), by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega⟩))))))))))))))))))))))⟩
                  · by_cases h8 : x < M a b-1
                    · by_cases hp : x%2=0
                      · exact ⟨8*(((M a b-3-2*0)-x)/2)+5, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨(((M a b-3-2*0)-x)/2), by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega⟩))))))⟩
                      · exact ⟨8*(((M a b-2-2*0)-x)/2)+2, Or.inr (Or.inr (Or.inl (⟨(((M a b-2-2*0)-x)/2), by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega⟩)))⟩
                    · exact ⟨8*a+R b+1, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega⟩)))))))))))⟩

#print axioms coverage
def SpokeUsed (a b x : Int) : Prop :=
  ∃ i, (At a b i 0 x ∧ At a b (i+1) 1 x) ∨
       (At a b i 1 x ∧ At a b (i+1) 0 x)
theorem all_spokes (ha : 0 < a) (hb : 0 ≤ b) (hx : R b ≤ x ∧ x < M a b) :
  SpokeUsed a b x := by
  obtain ⟨i,h⟩ := coverage (a:=a) (b:=b) (s:=0) (x:=x) ha hb (Or.inl rfl) (by simp only [K,R,M] at * <;> omega)
  unfold At at h
  rcases h with ⟨j,hj,hj',hi,hs,hx'⟩ | ⟨j,hj,hj',hi,hs,hx'⟩ | ⟨j,hj,hj',hi,hs,hx'⟩ | ⟨j,hj,hj',hi,hs,hx'⟩ | ⟨j,hj,hj',hi,hs,hx'⟩ | ⟨j,hj,hj',hi,hs,hx'⟩ | ⟨j,hj,hj',hi,hs,hx'⟩ | ⟨j,hj,hj',hi,hs,hx'⟩ | ⟨j,hj,hj',hi,hs,hx'⟩ | ⟨hi,hs,hx'⟩ | ⟨hi,hs,hx'⟩ | ⟨hi,hs,hx'⟩ | ⟨hi,hs,hx'⟩ | ⟨hi,hs,hx'⟩ | ⟨hi,hs,hx'⟩ | ⟨hi,hs,hx'⟩ | ⟨hi,hs,hx'⟩ | ⟨hi,hs,hx'⟩ | ⟨j,hj,hj',hi,hs,hx'⟩ | ⟨j,hj,hj',hi,hs,hx'⟩ | ⟨j,hj,hj',hi,hs,hx'⟩ | ⟨j,hj,hj',hi,hs,hx'⟩ | ⟨j,hj,hj',hi,hs,hx'⟩ | ⟨j,hj,hj',hi,hs,hx'⟩ | ⟨j,hj,hj',hi,hs,hx'⟩ | ⟨j,hj,hj',hi,hs,hx'⟩ | ⟨j,hj,hj',hi,hs,hx'⟩ | ⟨j,hj,hj',hi,hs,hx'⟩
  · exact ⟨8*j+0, Or.inl ⟨Or.inl (⟨j, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by omega, by simp only [K,R,M] at * <;> omega⟩), Or.inr (Or.inl (⟨j, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by omega, by simp only [K,R,M] at * <;> omega⟩))⟩⟩
  · simp only [K,R,M] at * <;> omega
  · simp only [K,R,M] at * <;> omega
  · exact ⟨8*j+2, Or.inr ⟨Or.inr (Or.inr (Or.inl (⟨j, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by omega, by simp only [K,R,M] at * <;> omega⟩))), Or.inr (Or.inr (Or.inr (Or.inl (⟨j, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by omega, by simp only [K,R,M] at * <;> omega⟩))))⟩⟩
  · exact ⟨8*j+4, Or.inl ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨j, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by omega, by simp only [K,R,M] at * <;> omega⟩))))), Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨j, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by omega, by simp only [K,R,M] at * <;> omega⟩))))))⟩⟩
  · simp only [K,R,M] at * <;> omega
  · simp only [K,R,M] at * <;> omega
  · exact ⟨8*j+6, Or.inr ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨j, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by omega, by simp only [K,R,M] at * <;> omega⟩))))))), Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨j, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by omega, by simp only [K,R,M] at * <;> omega⟩))))))))⟩⟩
  · simp only [K,R,M] at * <;> omega
  · exact ⟨8*a+R b+0, Or.inl ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨by simp only [K,R,M] at * <;> omega, by omega, by simp only [K,R,M] at * <;> omega⟩)))))))))), Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨by simp only [K,R,M] at * <;> omega, by omega, by simp only [K,R,M] at * <;> omega⟩)))))))))))⟩⟩
  · simp only [K,R,M] at * <;> omega
  · simp only [K,R,M] at * <;> omega
  · exact ⟨8*a+R b+2, Or.inr ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨by simp only [K,R,M] at * <;> omega, by omega, by simp only [K,R,M] at * <;> omega⟩)))))))))))), Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨by simp only [K,R,M] at * <;> omega, by omega, by simp only [K,R,M] at * <;> omega⟩)))))))))))))⟩⟩
  · exact ⟨8*a+R b+4, Or.inl ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨by simp only [K,R,M] at * <;> omega, by omega, by simp only [K,R,M] at * <;> omega⟩)))))))))))))), Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨by simp only [K,R,M] at * <;> omega, by omega, by simp only [K,R,M] at * <;> omega⟩)))))))))))))))⟩⟩
  · simp only [K,R,M] at * <;> omega
  · simp only [K,R,M] at * <;> omega
  · simp only [K,R,M] at * <;> omega
  · exact ⟨8*a+R b+7, Or.inr ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨by simp only [K,R,M] at * <;> omega, by omega, by simp only [K,R,M] at * <;> omega⟩))))))))))))))))), Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨by simp only [K,R,M] at * <;> omega, by omega, by simp only [K,R,M] at * <;> omega⟩))))))))))))))))))⟩⟩
  · exact ⟨8*a+R b+9+10*j+0, Or.inl ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨j, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by omega, by simp only [K,R,M] at * <;> omega⟩))))))))))))))))))), Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨j, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by omega, by simp only [K,R,M] at * <;> omega⟩))))))))))))))))))))⟩⟩
  · simp only [K,R,M] at * <;> omega
  · simp only [K,R,M] at * <;> omega
  · simp only [K,R,M] at * <;> omega
  · exact ⟨8*a+R b+9+10*j+3, Or.inr ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨j, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by omega, by simp only [K,R,M] at * <;> omega⟩)))))))))))))))))))))), Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨j, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by omega, by simp only [K,R,M] at * <;> omega⟩)))))))))))))))))))))))⟩⟩
  · exact ⟨8*a+R b+9+10*j+5, Or.inl ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨j, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by omega, by simp only [K,R,M] at * <;> omega⟩)))))))))))))))))))))))), Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨j, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by omega, by simp only [K,R,M] at * <;> omega⟩)))))))))))))))))))))))))⟩⟩
  · simp only [K,R,M] at * <;> omega
  · simp only [K,R,M] at * <;> omega
  · simp only [K,R,M] at * <;> omega
  · exact ⟨8*a+R b+9+10*j+8, Or.inr ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨j, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by omega, by simp only [K,R,M] at * <;> omega⟩))))))))))))))))))))))))))), Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨j, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by omega, by simp only [K,R,M] at * <;> omega⟩)))))))))))))))))))))))))))⟩⟩
#print axioms all_spokes
theorem threshold (ha : 0 < a) (hb : 0 ≤ b) :
    2*M a b-1 ≤ 3*(M a b-R b) := by simp only [K,R,M]; omega
#print axioms threshold

theorem b20_parameters (t : Int) (ht : 0 ≤ t) :
    let z := 31+40*t
    let a := 280*t^2+437*t+240
    let b := 80*t^2+122*t+66
    0<a ∧ 0≤b ∧ M a b=z^2+400 ∧
    20*K a b=9*M a b+z ∧
    K a b ^ 2+1=M a b*(324*t^2+504*t+277) := by
  have ht2 : 0 ≤ t^2 := Int.sq_nonneg t
  simp only [K,R,M]
  constructor
  · grind
  · constructor
    · grind
    · grind
#print axioms b20_parameters

theorem high_path (ha : 0 < a) (hb : 0 ≤ b) :
    (∀ i, 0 ≤ i ∧ i < 2*M a b → ∃ s x, At a b i s x) ∧
    (∀ i s x, At a b i s x → 0 ≤ i ∧ i < 2*M a b ∧ (s=0 ∨ s=1) ∧ 0 ≤ x ∧ x < M a b) ∧
    (∀ i s x s' x', At a b i s x → At a b i s' x' → s=s' ∧ x=x') ∧
    (∀ i j s x, At a b i s x → At a b j s x → i=j) ∧
    (∀ s x, (s=0 ∨ s=1) → 0≤x ∧ x<M a b → ∃ i, At a b i s x) ∧
    (∀ i s x t y, At a b i s x → At a b (i+1) t y → Adj a b s x t y) ∧
    (∀ x, R b≤x ∧ x<M a b → SpokeUsed a b x) ∧
    2*M a b-1 ≤ 3*(M a b-R b) := by
  exact ⟨fun i hi => total ha hb hi,
    fun i s x h => ranges ha hb h,
    fun i s x s' x' h h' => functional h h' ha hb,
    fun i j s x h h' => injective h h' ha hb,
    fun s x hs hx => coverage ha hb hs hx,
    fun i s x t y h h' => consecutive h h' ha hb,
    fun x hx => all_spokes ha hb hx, threshold ha hb⟩
#print axioms high_path

theorem omitted_outer (ha : 0<a) (hb : 0≤b) (hx : x<R b) (h : At a b i 0 x) :
    8*a ≤ i ∧ i < 8*a+R b := by
  unfold At at h
  rcases h with ⟨j,hj,hj',hi,hs,hx'⟩ | ⟨j,hj,hj',hi,hs,hx'⟩ | ⟨j,hj,hj',hi,hs,hx'⟩ | ⟨j,hj,hj',hi,hs,hx'⟩ | ⟨j,hj,hj',hi,hs,hx'⟩ | ⟨j,hj,hj',hi,hs,hx'⟩ | ⟨j,hj,hj',hi,hs,hx'⟩ | ⟨j,hj,hj',hi,hs,hx'⟩ | ⟨j,hj,hj',hi,hs,hx'⟩ | ⟨hi,hs,hx'⟩ | ⟨hi,hs,hx'⟩ | ⟨hi,hs,hx'⟩ | ⟨hi,hs,hx'⟩ | ⟨hi,hs,hx'⟩ | ⟨hi,hs,hx'⟩ | ⟨hi,hs,hx'⟩ | ⟨hi,hs,hx'⟩ | ⟨hi,hs,hx'⟩ | ⟨j,hj,hj',hi,hs,hx'⟩ | ⟨j,hj,hj',hi,hs,hx'⟩ | ⟨j,hj,hj',hi,hs,hx'⟩ | ⟨j,hj,hj',hi,hs,hx'⟩ | ⟨j,hj,hj',hi,hs,hx'⟩ | ⟨j,hj,hj',hi,hs,hx'⟩ | ⟨j,hj,hj',hi,hs,hx'⟩ | ⟨j,hj,hj',hi,hs,hx'⟩ | ⟨j,hj,hj',hi,hs,hx'⟩ | ⟨j,hj,hj',hi,hs,hx'⟩ <;> simp only [K,R,M] at * <;> omega
theorem omitted_inner (ha : 0<a) (hb : 0≤b) (hx : x<R b) (h : At a b i 1 x) :
    8*a+R b+6 ≤ i := by
  unfold At at h
  rcases h with ⟨j,hj,hj',hi,hs,hx'⟩ | ⟨j,hj,hj',hi,hs,hx'⟩ | ⟨j,hj,hj',hi,hs,hx'⟩ | ⟨j,hj,hj',hi,hs,hx'⟩ | ⟨j,hj,hj',hi,hs,hx'⟩ | ⟨j,hj,hj',hi,hs,hx'⟩ | ⟨j,hj,hj',hi,hs,hx'⟩ | ⟨j,hj,hj',hi,hs,hx'⟩ | ⟨j,hj,hj',hi,hs,hx'⟩ | ⟨hi,hs,hx'⟩ | ⟨hi,hs,hx'⟩ | ⟨hi,hs,hx'⟩ | ⟨hi,hs,hx'⟩ | ⟨hi,hs,hx'⟩ | ⟨hi,hs,hx'⟩ | ⟨hi,hs,hx'⟩ | ⟨hi,hs,hx'⟩ | ⟨hi,hs,hx'⟩ | ⟨j,hj,hj',hi,hs,hx'⟩ | ⟨j,hj,hj',hi,hs,hx'⟩ | ⟨j,hj,hj',hi,hs,hx'⟩ | ⟨j,hj,hj',hi,hs,hx'⟩ | ⟨j,hj,hj',hi,hs,hx'⟩ | ⟨j,hj,hj',hi,hs,hx'⟩ | ⟨j,hj,hj',hi,hs,hx'⟩ | ⟨j,hj,hj',hi,hs,hx'⟩ | ⟨j,hj,hj',hi,hs,hx'⟩ | ⟨j,hj,hj',hi,hs,hx'⟩ <;> simp only [K,R,M] at * <;> omega
theorem only_spokes (ha : 0<a) (hb : 0≤b) (h : SpokeUsed a b x) : R b≤x := by
  by_cases hx : R b≤x
  · exact hx
  · have hx' : x<R b := by omega
    obtain ⟨i,h⟩ := h
    rcases h with ⟨h0,h1⟩ | ⟨h1,h0⟩
    · have hO := omitted_outer ha hb hx' h0
      have hI := omitted_inner ha hb hx' h1
      omega
    · have hO := omitted_outer ha hb hx' h0
      have hI := omitted_inner ha hb hx' h1
      omega
#print axioms only_spokes
theorem fair_balance_arithmetic (m s : Int) (hm : 2<m) (hs : 2*m-1≤3*s) :
    0<2*(m-2) ∧ 0≤3*s-2*m+1 ∧
    2*(m-2)*(2*s)+(3*s-2*m+1)*2 =
    2*(m-2)*(2*m-1-s)+(3*s-2*m+1)*(2*m-2) := by
  constructor
  · omega
  · constructor
    · omega
    · grind
#print axioms fair_balance_arithmetic
end HighSpoke
