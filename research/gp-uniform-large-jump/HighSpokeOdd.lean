import Std
namespace HighSpokeOdd
set_option maxHeartbeats 10000000
abbrev K (a b : Int) := 2*a+2*b+1
abbrev R (b : Int) := 2*b+1
abbrev M (a b : Int) := 2*K a b+R b

def At (a b i s x : Int) : Prop :=
  (∃ j : Int, 0 ≤ j ∧ j < a-1 ∧ i=8*j+0 ∧ s=0 ∧ x=R b+1+2*j) ∨
  (∃ j : Int, 0 ≤ j ∧ j < a-1 ∧ i=8*j+1 ∧ s=1 ∧ x=R b+1+2*j) ∨
  (∃ j : Int, 0 ≤ j ∧ j < a-1 ∧ i=8*j+2 ∧ s=1 ∧ x=K a b+2*R b+1+2*j) ∨
  (∃ j : Int, 0 ≤ j ∧ j < a-1 ∧ i=8*j+3 ∧ s=0 ∧ x=K a b+2*R b+1+2*j) ∨
  (∃ j : Int, 0 ≤ j ∧ j < a-1 ∧ i=8*j+4 ∧ s=0 ∧ x=K a b+2*R b+2+2*j) ∨
  (∃ j : Int, 0 ≤ j ∧ j < a-1 ∧ i=8*j+5 ∧ s=1 ∧ x=K a b+2*R b+2+2*j) ∨
  (∃ j : Int, 0 ≤ j ∧ j < a-1 ∧ i=8*j+6 ∧ s=1 ∧ x=R b+2+2*j) ∨
  (∃ j : Int, 0 ≤ j ∧ j < a-1 ∧ i=8*j+7 ∧ s=0 ∧ x=R b+2+2*j) ∨
  (i=8*(a-1)+0 ∧ s=0 ∧ x=K a b-1) ∨
  (i=8*(a-1)+1 ∧ s=1 ∧ x=K a b-1) ∨
  (i=8*(a-1)+2 ∧ s=1 ∧ x=M a b-1) ∨
  (i=8*(a-1)+3 ∧ s=0 ∧ x=M a b-1) ∨
  (∃ j : Int, 0 ≤ j ∧ j < R b ∧ i=8*(a-1)+4+j ∧ s=0 ∧ x=j) ∨
  (i=8*(a-1)+4+R b+0 ∧ s=0 ∧ x=R b) ∨
  (i=8*(a-1)+4+R b+1 ∧ s=1 ∧ x=R b) ∨
  (i=8*(a-1)+4+R b+2 ∧ s=1 ∧ x=K a b+2*R b) ∨
  (i=8*(a-1)+4+R b+3 ∧ s=0 ∧ x=K a b+2*R b) ∨
  (i=8*(a-1)+4+R b+4 ∧ s=0 ∧ x=K a b+2*R b-1) ∨
  (i=8*(a-1)+4+R b+5 ∧ s=1 ∧ x=K a b+2*R b-1) ∨
  (i=8*(a-1)+4+R b+6 ∧ s=1 ∧ x=R b-1) ∨
  (i=8*(a-1)+4+R b+7 ∧ s=1 ∧ x=K a b+R b-1) ∨
  (i=8*(a-1)+4+R b+8 ∧ s=0 ∧ x=K a b+R b-1) ∨
  (∃ j : Int, 0 ≤ j ∧ j < b ∧ i=8*(a-1)+4+R b+9+10*j+0 ∧ s=0 ∧ x=K a b+R b-2-2*j) ∨
  (∃ j : Int, 0 ≤ j ∧ j < b ∧ i=8*(a-1)+4+R b+9+10*j+1 ∧ s=1 ∧ x=K a b+R b-2-2*j) ∨
  (∃ j : Int, 0 ≤ j ∧ j < b ∧ i=8*(a-1)+4+R b+9+10*j+2 ∧ s=1 ∧ x=R b-2-2*j) ∨
  (∃ j : Int, 0 ≤ j ∧ j < b ∧ i=8*(a-1)+4+R b+9+10*j+3 ∧ s=1 ∧ x=K a b+2*R b-2-2*j) ∨
  (∃ j : Int, 0 ≤ j ∧ j < b ∧ i=8*(a-1)+4+R b+9+10*j+4 ∧ s=0 ∧ x=K a b+2*R b-2-2*j) ∨
  (∃ j : Int, 0 ≤ j ∧ j < b ∧ i=8*(a-1)+4+R b+9+10*j+5 ∧ s=0 ∧ x=K a b+2*R b-3-2*j) ∨
  (∃ j : Int, 0 ≤ j ∧ j < b ∧ i=8*(a-1)+4+R b+9+10*j+6 ∧ s=1 ∧ x=K a b+2*R b-3-2*j) ∨
  (∃ j : Int, 0 ≤ j ∧ j < b ∧ i=8*(a-1)+4+R b+9+10*j+7 ∧ s=1 ∧ x=R b-3-2*j) ∨
  (∃ j : Int, 0 ≤ j ∧ j < b ∧ i=8*(a-1)+4+R b+9+10*j+8 ∧ s=1 ∧ x=K a b+R b-3-2*j) ∨
  (∃ j : Int, 0 ≤ j ∧ j < b ∧ i=8*(a-1)+4+R b+9+10*j+9 ∧ s=0 ∧ x=K a b+R b-3-2*j)
theorem ranges (ha : 0 < a) (hb : 0 ≤ b) (h : At a b i s x) :
    0 ≤ i ∧ i < 2*M a b ∧ (s=0 ∨ s=1) ∧ 0 ≤ x ∧ x < M a b := by
  unfold At at h
  rcases h with ⟨j, hj, hj', hi, hs,hx⟩ | ⟨j, hj, hj', hi, hs,hx⟩ | ⟨j, hj, hj', hi, hs,hx⟩ | ⟨j, hj, hj', hi, hs,hx⟩ | ⟨j, hj, hj', hi, hs,hx⟩ | ⟨j, hj, hj', hi, hs,hx⟩ | ⟨j, hj, hj', hi, hs,hx⟩ | ⟨j, hj, hj', hi, hs,hx⟩ | ⟨hi,hs,hx⟩ | ⟨hi,hs,hx⟩ | ⟨hi,hs,hx⟩ | ⟨hi,hs,hx⟩ | ⟨j, hj, hj', hi, hs,hx⟩ | ⟨hi,hs,hx⟩ | ⟨hi,hs,hx⟩ | ⟨hi,hs,hx⟩ | ⟨hi,hs,hx⟩ | ⟨hi,hs,hx⟩ | ⟨hi,hs,hx⟩ | ⟨hi,hs,hx⟩ | ⟨hi,hs,hx⟩ | ⟨hi,hs,hx⟩ | ⟨j, hj, hj', hi, hs,hx⟩ | ⟨j, hj, hj', hi, hs,hx⟩ | ⟨j, hj, hj', hi, hs,hx⟩ | ⟨j, hj, hj', hi, hs,hx⟩ | ⟨j, hj, hj', hi, hs,hx⟩ | ⟨j, hj, hj', hi, hs,hx⟩ | ⟨j, hj, hj', hi, hs,hx⟩ | ⟨j, hj, hj', hi, hs,hx⟩ | ⟨j, hj, hj', hi, hs,hx⟩ | ⟨j, hj, hj', hi, hs,hx⟩ <;> simp only [K,R,M] at * <;> omega

theorem functional (h : At a b i s x) (h' : At a b i s' x') (ha : 0 < a) (hb : 0 ≤ b) :
    s = s' ∧ x = x' := by
  unfold At at h
  rcases h with ⟨j, hj, hj', hi, hs,hx⟩ | ⟨j, hj, hj', hi, hs,hx⟩ | ⟨j, hj, hj', hi, hs,hx⟩ | ⟨j, hj, hj', hi, hs,hx⟩ | ⟨j, hj, hj', hi, hs,hx⟩ | ⟨j, hj, hj', hi, hs,hx⟩ | ⟨j, hj, hj', hi, hs,hx⟩ | ⟨j, hj, hj', hi, hs,hx⟩ | ⟨hi,hs,hx⟩ | ⟨hi,hs,hx⟩ | ⟨hi,hs,hx⟩ | ⟨hi,hs,hx⟩ | ⟨j, hj, hj', hi, hs,hx⟩ | ⟨hi,hs,hx⟩ | ⟨hi,hs,hx⟩ | ⟨hi,hs,hx⟩ | ⟨hi,hs,hx⟩ | ⟨hi,hs,hx⟩ | ⟨hi,hs,hx⟩ | ⟨hi,hs,hx⟩ | ⟨hi,hs,hx⟩ | ⟨hi,hs,hx⟩ | ⟨j, hj, hj', hi, hs,hx⟩ | ⟨j, hj, hj', hi, hs,hx⟩ | ⟨j, hj, hj', hi, hs,hx⟩ | ⟨j, hj, hj', hi, hs,hx⟩ | ⟨j, hj, hj', hi, hs,hx⟩ | ⟨j, hj, hj', hi, hs,hx⟩ | ⟨j, hj, hj', hi, hs,hx⟩ | ⟨j, hj, hj', hi, hs,hx⟩ | ⟨j, hj, hj', hi, hs,hx⟩ | ⟨j, hj, hj', hi, hs,hx⟩ <;>
    unfold At at h' <;> rcases h' with ⟨z,hz,hz',hi',hs',hx'⟩ | ⟨z,hz,hz',hi',hs',hx'⟩ | ⟨z,hz,hz',hi',hs',hx'⟩ | ⟨z,hz,hz',hi',hs',hx'⟩ | ⟨z,hz,hz',hi',hs',hx'⟩ | ⟨z,hz,hz',hi',hs',hx'⟩ | ⟨z,hz,hz',hi',hs',hx'⟩ | ⟨z,hz,hz',hi',hs',hx'⟩ | ⟨hi',hs',hx'⟩ | ⟨hi',hs',hx'⟩ | ⟨hi',hs',hx'⟩ | ⟨hi',hs',hx'⟩ | ⟨z,hz,hz',hi',hs',hx'⟩ | ⟨hi',hs',hx'⟩ | ⟨hi',hs',hx'⟩ | ⟨hi',hs',hx'⟩ | ⟨hi',hs',hx'⟩ | ⟨hi',hs',hx'⟩ | ⟨hi',hs',hx'⟩ | ⟨hi',hs',hx'⟩ | ⟨hi',hs',hx'⟩ | ⟨hi',hs',hx'⟩ | ⟨z,hz,hz',hi',hs',hx'⟩ | ⟨z,hz,hz',hi',hs',hx'⟩ | ⟨z,hz,hz',hi',hs',hx'⟩ | ⟨z,hz,hz',hi',hs',hx'⟩ | ⟨z,hz,hz',hi',hs',hx'⟩ | ⟨z,hz,hz',hi',hs',hx'⟩ | ⟨z,hz,hz',hi',hs',hx'⟩ | ⟨z,hz,hz',hi',hs',hx'⟩ | ⟨z,hz,hz',hi',hs',hx'⟩ | ⟨z,hz,hz',hi',hs',hx'⟩ <;> simp only [K,R,M] at * <;> omega

theorem injective (h : At a b i s x) (h' : At a b j s x) (ha : 0 < a) (hb : 0 ≤ b) : i = j := by
  unfold At at h
  rcases h with ⟨j, hj, hj', hi, hs,hx⟩ | ⟨j, hj, hj', hi, hs,hx⟩ | ⟨j, hj, hj', hi, hs,hx⟩ | ⟨j, hj, hj', hi, hs,hx⟩ | ⟨j, hj, hj', hi, hs,hx⟩ | ⟨j, hj, hj', hi, hs,hx⟩ | ⟨j, hj, hj', hi, hs,hx⟩ | ⟨j, hj, hj', hi, hs,hx⟩ | ⟨hi,hs,hx⟩ | ⟨hi,hs,hx⟩ | ⟨hi,hs,hx⟩ | ⟨hi,hs,hx⟩ | ⟨j, hj, hj', hi, hs,hx⟩ | ⟨hi,hs,hx⟩ | ⟨hi,hs,hx⟩ | ⟨hi,hs,hx⟩ | ⟨hi,hs,hx⟩ | ⟨hi,hs,hx⟩ | ⟨hi,hs,hx⟩ | ⟨hi,hs,hx⟩ | ⟨hi,hs,hx⟩ | ⟨hi,hs,hx⟩ | ⟨j, hj, hj', hi, hs,hx⟩ | ⟨j, hj, hj', hi, hs,hx⟩ | ⟨j, hj, hj', hi, hs,hx⟩ | ⟨j, hj, hj', hi, hs,hx⟩ | ⟨j, hj, hj', hi, hs,hx⟩ | ⟨j, hj, hj', hi, hs,hx⟩ | ⟨j, hj, hj', hi, hs,hx⟩ | ⟨j, hj, hj', hi, hs,hx⟩ | ⟨j, hj, hj', hi, hs,hx⟩ | ⟨j, hj, hj', hi, hs,hx⟩ <;>
    unfold At at h' <;> rcases h' with ⟨z,hz,hz',hi',hs',hx'⟩ | ⟨z,hz,hz',hi',hs',hx'⟩ | ⟨z,hz,hz',hi',hs',hx'⟩ | ⟨z,hz,hz',hi',hs',hx'⟩ | ⟨z,hz,hz',hi',hs',hx'⟩ | ⟨z,hz,hz',hi',hs',hx'⟩ | ⟨z,hz,hz',hi',hs',hx'⟩ | ⟨z,hz,hz',hi',hs',hx'⟩ | ⟨hi',hs',hx'⟩ | ⟨hi',hs',hx'⟩ | ⟨hi',hs',hx'⟩ | ⟨hi',hs',hx'⟩ | ⟨z,hz,hz',hi',hs',hx'⟩ | ⟨hi',hs',hx'⟩ | ⟨hi',hs',hx'⟩ | ⟨hi',hs',hx'⟩ | ⟨hi',hs',hx'⟩ | ⟨hi',hs',hx'⟩ | ⟨hi',hs',hx'⟩ | ⟨hi',hs',hx'⟩ | ⟨hi',hs',hx'⟩ | ⟨hi',hs',hx'⟩ | ⟨z,hz,hz',hi',hs',hx'⟩ | ⟨z,hz,hz',hi',hs',hx'⟩ | ⟨z,hz,hz',hi',hs',hx'⟩ | ⟨z,hz,hz',hi',hs',hx'⟩ | ⟨z,hz,hz',hi',hs',hx'⟩ | ⟨z,hz,hz',hi',hs',hx'⟩ | ⟨z,hz,hz',hi',hs',hx'⟩ | ⟨z,hz,hz',hi',hs',hx'⟩ | ⟨z,hz,hz',hi',hs',hx'⟩ | ⟨z,hz,hz',hi',hs',hx'⟩ <;> simp only [K,R,M] at * <;> omega

def Adj (a b s x t y : Int) : Prop :=
  (s ≠ t ∧ x=y) ∨
  (s=0 ∧ t=0 ∧ (y=x+1 ∨ x=y+1 ∨ y=x+M a b-1 ∨ x=y+M a b-1)) ∨
  (s=1 ∧ t=1 ∧ (y=x+K a b ∨ x=y+K a b ∨ y=x+M a b-K a b ∨ x=y+M a b-K a b))

theorem consecutive (h : At a b i s x) (h' : At a b (i+1) t y)
    (ha : 0 < a) (hb : 0 ≤ b) : Adj a b s x t y := by
  unfold At at h
  rcases h with ⟨j, hj, hj', hi, hs,hx⟩ | ⟨j, hj, hj', hi, hs,hx⟩ | ⟨j, hj, hj', hi, hs,hx⟩ | ⟨j, hj, hj', hi, hs,hx⟩ | ⟨j, hj, hj', hi, hs,hx⟩ | ⟨j, hj, hj', hi, hs,hx⟩ | ⟨j, hj, hj', hi, hs,hx⟩ | ⟨j, hj, hj', hi, hs,hx⟩ | ⟨hi,hs,hx⟩ | ⟨hi,hs,hx⟩ | ⟨hi,hs,hx⟩ | ⟨hi,hs,hx⟩ | ⟨j, hj, hj', hi, hs,hx⟩ | ⟨hi,hs,hx⟩ | ⟨hi,hs,hx⟩ | ⟨hi,hs,hx⟩ | ⟨hi,hs,hx⟩ | ⟨hi,hs,hx⟩ | ⟨hi,hs,hx⟩ | ⟨hi,hs,hx⟩ | ⟨hi,hs,hx⟩ | ⟨hi,hs,hx⟩ | ⟨j, hj, hj', hi, hs,hx⟩ | ⟨j, hj, hj', hi, hs,hx⟩ | ⟨j, hj, hj', hi, hs,hx⟩ | ⟨j, hj, hj', hi, hs,hx⟩ | ⟨j, hj, hj', hi, hs,hx⟩ | ⟨j, hj, hj', hi, hs,hx⟩ | ⟨j, hj, hj', hi, hs,hx⟩ | ⟨j, hj, hj', hi, hs,hx⟩ | ⟨j, hj, hj', hi, hs,hx⟩ | ⟨j, hj, hj', hi, hs,hx⟩ <;>
    unfold At at h' <;> rcases h' with ⟨z,hz,hz',hi',hs',hx'⟩ | ⟨z,hz,hz',hi',hs',hx'⟩ | ⟨z,hz,hz',hi',hs',hx'⟩ | ⟨z,hz,hz',hi',hs',hx'⟩ | ⟨z,hz,hz',hi',hs',hx'⟩ | ⟨z,hz,hz',hi',hs',hx'⟩ | ⟨z,hz,hz',hi',hs',hx'⟩ | ⟨z,hz,hz',hi',hs',hx'⟩ | ⟨hi',hs',hx'⟩ | ⟨hi',hs',hx'⟩ | ⟨hi',hs',hx'⟩ | ⟨hi',hs',hx'⟩ | ⟨z,hz,hz',hi',hs',hx'⟩ | ⟨hi',hs',hx'⟩ | ⟨hi',hs',hx'⟩ | ⟨hi',hs',hx'⟩ | ⟨hi',hs',hx'⟩ | ⟨hi',hs',hx'⟩ | ⟨hi',hs',hx'⟩ | ⟨hi',hs',hx'⟩ | ⟨hi',hs',hx'⟩ | ⟨hi',hs',hx'⟩ | ⟨z,hz,hz',hi',hs',hx'⟩ | ⟨z,hz,hz',hi',hs',hx'⟩ | ⟨z,hz,hz',hi',hs',hx'⟩ | ⟨z,hz,hz',hi',hs',hx'⟩ | ⟨z,hz,hz',hi',hs',hx'⟩ | ⟨z,hz,hz',hi',hs',hx'⟩ | ⟨z,hz,hz',hi',hs',hx'⟩ | ⟨z,hz,hz',hi',hs',hx'⟩ | ⟨z,hz,hz',hi',hs',hx'⟩ | ⟨z,hz,hz',hi',hs',hx'⟩ <;> simp only [Adj,K,R,M] at * <;> omega
#print axioms ranges
#print axioms functional
#print axioms injective
#print axioms consecutive
theorem total (ha : 0 < a) (hb : 0 ≤ b) (hi : 0 ≤ i ∧ i < 2*M a b) :
    ∃ s x, At a b i s x := by
  by_cases hA : i < 8*(a-1)
  · have hc : i%8=0 ∨ i%8=1 ∨ i%8=2 ∨ i%8=3 ∨ i%8=4 ∨ i%8=5 ∨ i%8=6 ∨ i%8=7 := by omega
    rcases hc with hc | hc | hc | hc | hc | hc | hc | hc
    · exact ⟨0, R b+1+2*(i/8), Or.inl (⟨(i/8), by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega⟩)⟩
    · exact ⟨1, R b+1+2*(i/8), Or.inr (Or.inl (⟨(i/8), by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega⟩))⟩
    · exact ⟨1, K a b+2*R b+1+2*(i/8), Or.inr (Or.inr (Or.inl (⟨(i/8), by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega⟩)))⟩
    · exact ⟨0, K a b+2*R b+1+2*(i/8), Or.inr (Or.inr (Or.inr (Or.inl (⟨(i/8), by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega⟩))))⟩
    · exact ⟨0, K a b+2*R b+2+2*(i/8), Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨(i/8), by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega⟩)))))⟩
    · exact ⟨1, K a b+2*R b+2+2*(i/8), Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨(i/8), by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega⟩))))))⟩
    · exact ⟨1, R b+2+2*(i/8), Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨(i/8), by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega⟩)))))))⟩
    · exact ⟨0, R b+2+2*(i/8), Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨(i/8), by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega⟩))))))))⟩
  · by_cases hF : i < 8*(a-1)+4
    · have hc : i=8*(a-1)+0 ∨ i=8*(a-1)+1 ∨ i=8*(a-1)+2 ∨ i=8*(a-1)+3 := by omega
      rcases hc with hc | hc | hc | hc
      · exact ⟨0, K a b-1, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega⟩)))))))))⟩
      · exact ⟨1, K a b-1, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega⟩))))))))))⟩
      · exact ⟨1, M a b-1, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega⟩)))))))))))⟩
      · exact ⟨0, M a b-1, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega⟩))))))))))))⟩
    · by_cases hR : i < 8*(a-1)+4+R b
      · exact ⟨0, (i-8*(a-1)-4), Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨(i-8*(a-1)-4), by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega⟩)))))))))))))⟩
      · by_cases hC : i < 8*(a-1)+4+R b+9
        · have hc : i=8*(a-1)+4+R b+0 ∨ i=8*(a-1)+4+R b+1 ∨ i=8*(a-1)+4+R b+2 ∨ i=8*(a-1)+4+R b+3 ∨ i=8*(a-1)+4+R b+4 ∨ i=8*(a-1)+4+R b+5 ∨ i=8*(a-1)+4+R b+6 ∨ i=8*(a-1)+4+R b+7 ∨ i=8*(a-1)+4+R b+8 := by omega
          rcases hc with hc | hc | hc | hc | hc | hc | hc | hc | hc
          · exact ⟨0, R b, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega⟩))))))))))))))⟩
          · exact ⟨1, R b, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega⟩)))))))))))))))⟩
          · exact ⟨1, K a b+2*R b, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega⟩))))))))))))))))⟩
          · exact ⟨0, K a b+2*R b, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega⟩)))))))))))))))))⟩
          · exact ⟨0, K a b+2*R b-1, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega⟩))))))))))))))))))⟩
          · exact ⟨1, K a b+2*R b-1, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega⟩)))))))))))))))))))⟩
          · exact ⟨1, R b-1, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega⟩))))))))))))))))))))⟩
          · exact ⟨1, K a b+R b-1, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega⟩)))))))))))))))))))))⟩
          · exact ⟨0, K a b+R b-1, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega⟩))))))))))))))))))))))⟩
        · let z := i-8*(a-1)-4-(2*b+1)-9
          have hc : z%10=0 ∨ z%10=1 ∨ z%10=2 ∨ z%10=3 ∨ z%10=4 ∨ z%10=5 ∨ z%10=6 ∨ z%10=7 ∨ z%10=8 ∨ z%10=9 := by omega
          rcases hc with hc | hc | hc | hc | hc | hc | hc | hc | hc | hc
          · exact ⟨0, K a b+R b-2-2*(z/10), Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨(z/10), by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega⟩)))))))))))))))))))))))⟩
          · exact ⟨1, K a b+R b-2-2*(z/10), Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨(z/10), by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega⟩))))))))))))))))))))))))⟩
          · exact ⟨1, R b-2-2*(z/10), Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨(z/10), by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega⟩)))))))))))))))))))))))))⟩
          · exact ⟨1, K a b+2*R b-2-2*(z/10), Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨(z/10), by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega⟩))))))))))))))))))))))))))⟩
          · exact ⟨0, K a b+2*R b-2-2*(z/10), Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨(z/10), by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega⟩)))))))))))))))))))))))))))⟩
          · exact ⟨0, K a b+2*R b-3-2*(z/10), Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨(z/10), by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega⟩))))))))))))))))))))))))))))⟩
          · exact ⟨1, K a b+2*R b-3-2*(z/10), Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨(z/10), by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega⟩)))))))))))))))))))))))))))))⟩
          · exact ⟨1, R b-3-2*(z/10), Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨(z/10), by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega⟩))))))))))))))))))))))))))))))⟩
          · exact ⟨1, K a b+R b-3-2*(z/10), Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨(z/10), by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega⟩)))))))))))))))))))))))))))))))⟩
          · exact ⟨0, K a b+R b-3-2*(z/10), Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨(z/10), by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega⟩)))))))))))))))))))))))))))))))⟩
#print axioms total
theorem coverage (ha : 0 < a) (hb : 0 ≤ b) (hs : s=0 ∨ s=1) (hx : 0 ≤ x ∧ x < M a b) :
    ∃ i, At a b i s x := by
  by_cases hside : s=0
  · by_cases h0 : x<R b
    · exact ⟨8*(a-1)+4+(x), Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨(x), by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega⟩)))))))))))))⟩
    · by_cases h1 : x=R b
      · exact ⟨8*(a-1)+4+R b+0, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega⟩))))))))))))))⟩
      · by_cases h2 : x<K a b-1
        · by_cases hp : x%2=0
          · exact ⟨8*((x-(R b+1+2*0))/2)+0, Or.inl (⟨((x-(R b+1+2*0))/2), by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega⟩)⟩
          · exact ⟨8*((x-(R b+2+2*0))/2)+7, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨((x-(R b+2+2*0))/2), by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega⟩))))))))⟩
        · by_cases h3 : x=K a b-1
          · exact ⟨8*(a-1)+0, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega⟩)))))))))⟩
          · by_cases h4 : x<K a b+R b-1
            · by_cases hp : x%2=0
              · exact ⟨8*(a-1)+4+R b+9+10*(((K a b+R b-2-2*0)-x)/2)+0, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨(((K a b+R b-2-2*0)-x)/2), by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega⟩)))))))))))))))))))))))⟩
              · exact ⟨8*(a-1)+4+R b+9+10*(((K a b+R b-3-2*0)-x)/2)+9, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨(((K a b+R b-3-2*0)-x)/2), by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega⟩)))))))))))))))))))))))))))))))⟩
            · by_cases h5 : x=K a b+R b-1
              · exact ⟨8*(a-1)+4+R b+8, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega⟩))))))))))))))))))))))⟩
              · by_cases h6 : x<K a b+2*R b-1
                · by_cases hp : x%2=0
                  · exact ⟨8*(a-1)+4+R b+9+10*(((K a b+2*R b-3-2*0)-x)/2)+5, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨(((K a b+2*R b-3-2*0)-x)/2), by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega⟩))))))))))))))))))))))))))))⟩
                  · exact ⟨8*(a-1)+4+R b+9+10*(((K a b+2*R b-2-2*0)-x)/2)+4, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨(((K a b+2*R b-2-2*0)-x)/2), by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega⟩)))))))))))))))))))))))))))⟩
                · by_cases h7 : x=K a b+2*R b-1
                  · exact ⟨8*(a-1)+4+R b+4, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega⟩))))))))))))))))))⟩
                  · by_cases h8 : x=K a b+2*R b
                    · exact ⟨8*(a-1)+4+R b+3, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega⟩)))))))))))))))))⟩
                    · by_cases h9 : x<M a b-1
                      · by_cases hp : x%2=0
                        · exact ⟨8*((x-(K a b+2*R b+1+2*0))/2)+3, Or.inr (Or.inr (Or.inr (Or.inl (⟨((x-(K a b+2*R b+1+2*0))/2), by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega⟩))))⟩
                        · exact ⟨8*((x-(K a b+2*R b+2+2*0))/2)+4, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨((x-(K a b+2*R b+2+2*0))/2), by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega⟩)))))⟩
                      · exact ⟨8*(a-1)+3, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega⟩))))))))))))⟩
  · by_cases h0 : x<R b-1
    · by_cases hp : x%2=0
      · exact ⟨8*(a-1)+4+R b+9+10*(((R b-3-2*0)-x)/2)+7, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨(((R b-3-2*0)-x)/2), by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega⟩))))))))))))))))))))))))))))))⟩
      · exact ⟨8*(a-1)+4+R b+9+10*(((R b-2-2*0)-x)/2)+2, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨(((R b-2-2*0)-x)/2), by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega⟩)))))))))))))))))))))))))⟩
    · by_cases h1 : x=R b-1
      · exact ⟨8*(a-1)+4+R b+6, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega⟩))))))))))))))))))))⟩
      · by_cases h2 : x=R b
        · exact ⟨8*(a-1)+4+R b+1, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega⟩)))))))))))))))⟩
        · by_cases h3 : x<K a b-1
          · by_cases hp : x%2=0
            · exact ⟨8*((x-(R b+1+2*0))/2)+1, Or.inr (Or.inl (⟨((x-(R b+1+2*0))/2), by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega⟩))⟩
            · exact ⟨8*((x-(R b+2+2*0))/2)+6, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨((x-(R b+2+2*0))/2), by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega⟩)))))))⟩
          · by_cases h4 : x=K a b-1
            · exact ⟨8*(a-1)+1, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega⟩))))))))))⟩
            · by_cases h5 : x<K a b+R b-1
              · by_cases hp : x%2=0
                · exact ⟨8*(a-1)+4+R b+9+10*(((K a b+R b-2-2*0)-x)/2)+1, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨(((K a b+R b-2-2*0)-x)/2), by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega⟩))))))))))))))))))))))))⟩
                · exact ⟨8*(a-1)+4+R b+9+10*(((K a b+R b-3-2*0)-x)/2)+8, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨(((K a b+R b-3-2*0)-x)/2), by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega⟩)))))))))))))))))))))))))))))))⟩
              · by_cases h6 : x=K a b+R b-1
                · exact ⟨8*(a-1)+4+R b+7, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega⟩)))))))))))))))))))))⟩
                · by_cases h7 : x<K a b+2*R b-1
                  · by_cases hp : x%2=0
                    · exact ⟨8*(a-1)+4+R b+9+10*(((K a b+2*R b-3-2*0)-x)/2)+6, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨(((K a b+2*R b-3-2*0)-x)/2), by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega⟩)))))))))))))))))))))))))))))⟩
                    · exact ⟨8*(a-1)+4+R b+9+10*(((K a b+2*R b-2-2*0)-x)/2)+3, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨(((K a b+2*R b-2-2*0)-x)/2), by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega⟩))))))))))))))))))))))))))⟩
                  · by_cases h8 : x=K a b+2*R b-1
                    · exact ⟨8*(a-1)+4+R b+5, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega⟩)))))))))))))))))))⟩
                    · by_cases h9 : x=K a b+2*R b
                      · exact ⟨8*(a-1)+4+R b+2, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega⟩))))))))))))))))⟩
                      · by_cases h10 : x<M a b-1
                        · by_cases hp : x%2=0
                          · exact ⟨8*((x-(K a b+2*R b+1+2*0))/2)+2, Or.inr (Or.inr (Or.inl (⟨((x-(K a b+2*R b+1+2*0))/2), by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega⟩)))⟩
                          · exact ⟨8*((x-(K a b+2*R b+2+2*0))/2)+5, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨((x-(K a b+2*R b+2+2*0))/2), by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega⟩))))))⟩
                        · exact ⟨8*(a-1)+2, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega⟩)))))))))))⟩

#print axioms coverage
def SpokeUsed (a b x : Int) : Prop :=
  ∃ i, (At a b i 0 x ∧ At a b (i+1) 1 x) ∨
       (At a b i 1 x ∧ At a b (i+1) 0 x)
theorem all_spokes (ha : 0 < a) (hb : 0 ≤ b) (hx : R b ≤ x ∧ x < M a b) :
  SpokeUsed a b x := by
  obtain ⟨i,h⟩ := coverage (a:=a) (b:=b) (s:=0) (x:=x) ha hb (Or.inl rfl) (by simp only [K,R,M] at * <;> omega)
  unfold At at h
  rcases h with ⟨j,hj,hj',hi,hs,hx'⟩ | ⟨j,hj,hj',hi,hs,hx'⟩ | ⟨j,hj,hj',hi,hs,hx'⟩ | ⟨j,hj,hj',hi,hs,hx'⟩ | ⟨j,hj,hj',hi,hs,hx'⟩ | ⟨j,hj,hj',hi,hs,hx'⟩ | ⟨j,hj,hj',hi,hs,hx'⟩ | ⟨j,hj,hj',hi,hs,hx'⟩ | ⟨hi,hs,hx'⟩ | ⟨hi,hs,hx'⟩ | ⟨hi,hs,hx'⟩ | ⟨hi,hs,hx'⟩ | ⟨j,hj,hj',hi,hs,hx'⟩ | ⟨hi,hs,hx'⟩ | ⟨hi,hs,hx'⟩ | ⟨hi,hs,hx'⟩ | ⟨hi,hs,hx'⟩ | ⟨hi,hs,hx'⟩ | ⟨hi,hs,hx'⟩ | ⟨hi,hs,hx'⟩ | ⟨hi,hs,hx'⟩ | ⟨hi,hs,hx'⟩ | ⟨j,hj,hj',hi,hs,hx'⟩ | ⟨j,hj,hj',hi,hs,hx'⟩ | ⟨j,hj,hj',hi,hs,hx'⟩ | ⟨j,hj,hj',hi,hs,hx'⟩ | ⟨j,hj,hj',hi,hs,hx'⟩ | ⟨j,hj,hj',hi,hs,hx'⟩ | ⟨j,hj,hj',hi,hs,hx'⟩ | ⟨j,hj,hj',hi,hs,hx'⟩ | ⟨j,hj,hj',hi,hs,hx'⟩ | ⟨j,hj,hj',hi,hs,hx'⟩
  · exact ⟨8*j+0, Or.inl ⟨Or.inl (⟨(j), by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega⟩), Or.inr (Or.inl (⟨(j), by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega⟩))⟩⟩
  · simp only [K,R,M] at * <;> omega
  · simp only [K,R,M] at * <;> omega
  · exact ⟨8*j+2, Or.inr ⟨Or.inr (Or.inr (Or.inl (⟨(j), by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega⟩))), Or.inr (Or.inr (Or.inr (Or.inl (⟨(j), by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega⟩))))⟩⟩
  · exact ⟨8*j+4, Or.inl ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨(j), by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega⟩))))), Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨(j), by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega⟩))))))⟩⟩
  · simp only [K,R,M] at * <;> omega
  · simp only [K,R,M] at * <;> omega
  · exact ⟨8*j+6, Or.inr ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨(j), by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega⟩))))))), Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨(j), by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega⟩))))))))⟩⟩
  · exact ⟨8*(a-1)+0, Or.inl ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega⟩))))))))), Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega⟩))))))))))⟩⟩
  · simp only [K,R,M] at * <;> omega
  · simp only [K,R,M] at * <;> omega
  · exact ⟨8*(a-1)+2, Or.inr ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega⟩))))))))))), Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega⟩))))))))))))⟩⟩
  · simp only [K,R,M] at * <;> omega
  · exact ⟨8*(a-1)+4+R b+0, Or.inl ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega⟩)))))))))))))), Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega⟩)))))))))))))))⟩⟩
  · simp only [K,R,M] at * <;> omega
  · simp only [K,R,M] at * <;> omega
  · exact ⟨8*(a-1)+4+R b+2, Or.inr ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega⟩)))))))))))))))), Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega⟩)))))))))))))))))⟩⟩
  · exact ⟨8*(a-1)+4+R b+4, Or.inl ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega⟩)))))))))))))))))), Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega⟩)))))))))))))))))))⟩⟩
  · simp only [K,R,M] at * <;> omega
  · simp only [K,R,M] at * <;> omega
  · simp only [K,R,M] at * <;> omega
  · exact ⟨8*(a-1)+4+R b+7, Or.inr ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega⟩))))))))))))))))))))), Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega⟩))))))))))))))))))))))⟩⟩
  · exact ⟨8*(a-1)+4+R b+9+10*j+0, Or.inl ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨(j), by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega⟩))))))))))))))))))))))), Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨(j), by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega⟩))))))))))))))))))))))))⟩⟩
  · simp only [K,R,M] at * <;> omega
  · simp only [K,R,M] at * <;> omega
  · simp only [K,R,M] at * <;> omega
  · exact ⟨8*(a-1)+4+R b+9+10*j+3, Or.inr ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨(j), by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega⟩)))))))))))))))))))))))))), Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨(j), by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega⟩)))))))))))))))))))))))))))⟩⟩
  · exact ⟨8*(a-1)+4+R b+9+10*j+5, Or.inl ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨(j), by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega⟩)))))))))))))))))))))))))))), Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨(j), by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega⟩)))))))))))))))))))))))))))))⟩⟩
  · simp only [K,R,M] at * <;> omega
  · simp only [K,R,M] at * <;> omega
  · simp only [K,R,M] at * <;> omega
  · exact ⟨8*(a-1)+4+R b+9+10*j+8, Or.inr ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨(j), by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega⟩))))))))))))))))))))))))))))))), Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨(j), by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega, by simp only [K,R,M] at * <;> omega⟩)))))))))))))))))))))))))))))))⟩⟩
#print axioms all_spokes
theorem threshold (ha : 0 < a) (hb : 0 ≤ b) :
    2*M a b-1 ≤ 3*(M a b-R b) := by simp only [K,R,M]; omega
#print axioms threshold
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
    8*(a-1)+4 ≤ i ∧ i < 8*(a-1)+4+R b := by
  unfold At at h
  rcases h with ⟨j,hj,hj',hi,hs,hx'⟩ | ⟨j,hj,hj',hi,hs,hx'⟩ | ⟨j,hj,hj',hi,hs,hx'⟩ | ⟨j,hj,hj',hi,hs,hx'⟩ | ⟨j,hj,hj',hi,hs,hx'⟩ | ⟨j,hj,hj',hi,hs,hx'⟩ | ⟨j,hj,hj',hi,hs,hx'⟩ | ⟨j,hj,hj',hi,hs,hx'⟩ | ⟨hi,hs,hx'⟩ | ⟨hi,hs,hx'⟩ | ⟨hi,hs,hx'⟩ | ⟨hi,hs,hx'⟩ | ⟨j,hj,hj',hi,hs,hx'⟩ | ⟨hi,hs,hx'⟩ | ⟨hi,hs,hx'⟩ | ⟨hi,hs,hx'⟩ | ⟨hi,hs,hx'⟩ | ⟨hi,hs,hx'⟩ | ⟨hi,hs,hx'⟩ | ⟨hi,hs,hx'⟩ | ⟨hi,hs,hx'⟩ | ⟨hi,hs,hx'⟩ | ⟨j,hj,hj',hi,hs,hx'⟩ | ⟨j,hj,hj',hi,hs,hx'⟩ | ⟨j,hj,hj',hi,hs,hx'⟩ | ⟨j,hj,hj',hi,hs,hx'⟩ | ⟨j,hj,hj',hi,hs,hx'⟩ | ⟨j,hj,hj',hi,hs,hx'⟩ | ⟨j,hj,hj',hi,hs,hx'⟩ | ⟨j,hj,hj',hi,hs,hx'⟩ | ⟨j,hj,hj',hi,hs,hx'⟩ | ⟨j,hj,hj',hi,hs,hx'⟩ <;> simp only [K,R,M] at * <;> omega
theorem omitted_inner (ha : 0<a) (hb : 0≤b) (hx : x<R b) (h : At a b i 1 x) :
    8*(a-1)+4+R b+6 ≤ i := by
  unfold At at h
  rcases h with ⟨j,hj,hj',hi,hs,hx'⟩ | ⟨j,hj,hj',hi,hs,hx'⟩ | ⟨j,hj,hj',hi,hs,hx'⟩ | ⟨j,hj,hj',hi,hs,hx'⟩ | ⟨j,hj,hj',hi,hs,hx'⟩ | ⟨j,hj,hj',hi,hs,hx'⟩ | ⟨j,hj,hj',hi,hs,hx'⟩ | ⟨j,hj,hj',hi,hs,hx'⟩ | ⟨hi,hs,hx'⟩ | ⟨hi,hs,hx'⟩ | ⟨hi,hs,hx'⟩ | ⟨hi,hs,hx'⟩ | ⟨j,hj,hj',hi,hs,hx'⟩ | ⟨hi,hs,hx'⟩ | ⟨hi,hs,hx'⟩ | ⟨hi,hs,hx'⟩ | ⟨hi,hs,hx'⟩ | ⟨hi,hs,hx'⟩ | ⟨hi,hs,hx'⟩ | ⟨hi,hs,hx'⟩ | ⟨hi,hs,hx'⟩ | ⟨hi,hs,hx'⟩ | ⟨j,hj,hj',hi,hs,hx'⟩ | ⟨j,hj,hj',hi,hs,hx'⟩ | ⟨j,hj,hj',hi,hs,hx'⟩ | ⟨j,hj,hj',hi,hs,hx'⟩ | ⟨j,hj,hj',hi,hs,hx'⟩ | ⟨j,hj,hj',hi,hs,hx'⟩ | ⟨j,hj,hj',hi,hs,hx'⟩ | ⟨j,hj,hj',hi,hs,hx'⟩ | ⟨j,hj,hj',hi,hs,hx'⟩ | ⟨j,hj,hj',hi,hs,hx'⟩ <;> simp only [K,R,M] at * <;> omega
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

abbrev Position (a b : Int) := {i : Int // 0≤i ∧ i<2*M a b}

theorem exists_pair (ha : 0<a) (hb : 0≤b) (i : Position a b) :
    ∃ p : Int × Int, At a b i.val p.1 p.2 := by
  obtain ⟨s,x,h⟩ := total ha hb i.property
  exact ⟨(s,x),h⟩

noncomputable def pathFn (ha : 0<a) (hb : 0≤b) (i : Position a b) : Int × Int :=
  Classical.choose (exists_pair ha hb i)

theorem pathFn_spec (ha : 0<a) (hb : 0≤b) (i : Position a b) :
    At a b i.val (pathFn ha hb i).1 (pathFn ha hb i).2 :=
  Classical.choose_spec (exists_pair ha hb i)

theorem pathFn_vertex (ha : 0<a) (hb : 0≤b) (i : Position a b) :
    ((pathFn ha hb i).1=0 ∨ (pathFn ha hb i).1=1) ∧
     0≤(pathFn ha hb i).2 ∧ (pathFn ha hb i).2<M a b := by
  have h := ranges ha hb (pathFn_spec ha hb i)
  exact h.2.2

theorem pathFn_injective (ha : 0<a) (hb : 0≤b) (i j : Position a b)
    (h : pathFn ha hb i=pathFn ha hb j) : i=j := by
  have hi := pathFn_spec ha hb i
  have hj := pathFn_spec ha hb j
  rw [h] at hi
  exact Subtype.ext (injective hi hj ha hb)

theorem pathFn_surjective (ha : 0<a) (hb : 0≤b) (hs : s=0 ∨ s=1)
    (hx : 0≤x ∧ x<M a b) : ∃ i : Position a b, pathFn ha hb i=(s,x) := by
  obtain ⟨i,h⟩ := coverage ha hb hs hx
  have hr := ranges ha hb h
  let j : Position a b := ⟨i,hr.1,hr.2.1⟩
  have hj := pathFn_spec ha hb j
  have hf := functional hj h ha hb
  exact ⟨j, Prod.ext hf.1 hf.2⟩

theorem pathFn_adjacent (ha : 0<a) (hb : 0≤b) (i j : Position a b)
    (h : j.val=i.val+1) :
    Adj a b (pathFn ha hb i).1 (pathFn ha hb i).2 (pathFn ha hb j).1 (pathFn ha hb j).2 := by
  have hi := pathFn_spec ha hb i
  have hj := pathFn_spec ha hb j
  rw [h] at hj
  exact consecutive hi hj ha hb

theorem pathFn_spoke (ha : 0<a) (hb : 0≤b) (hx : R b≤x ∧ x<M a b) :
    ∃ i j : Position a b, j.val=i.val+1 ∧
     ((pathFn ha hb i=(0,x) ∧ pathFn ha hb j=(1,x)) ∨
      (pathFn ha hb i=(1,x) ∧ pathFn ha hb j=(0,x))) := by
  obtain ⟨i,h⟩ := all_spokes ha hb hx
  rcases h with ⟨h0,h1⟩ | ⟨h1,h0⟩
  · have hr0 := ranges ha hb h0
    have hr1 := ranges ha hb h1
    let p : Position a b := ⟨i,hr0.1,hr0.2.1⟩
    let q : Position a b := ⟨i+1,hr1.1,hr1.2.1⟩
    have hp := functional (pathFn_spec ha hb p) h0 ha hb
    have hq := functional (pathFn_spec ha hb q) h1 ha hb
    exact ⟨p,q,rfl,Or.inl ⟨Prod.ext hp.1 hp.2,Prod.ext hq.1 hq.2⟩⟩
  · have hr1 := ranges ha hb h1
    have hr0 := ranges ha hb h0
    let p : Position a b := ⟨i,hr1.1,hr1.2.1⟩
    let q : Position a b := ⟨i+1,hr0.1,hr0.2.1⟩
    have hp := functional (pathFn_spec ha hb p) h1 ha hb
    have hq := functional (pathFn_spec ha hb q) h0 ha hb
    exact ⟨p,q,rfl,Or.inr ⟨Prod.ext hp.1 hp.2,Prod.ext hq.1 hq.2⟩⟩
#print axioms pathFn_vertex
#print axioms pathFn_injective
#print axioms pathFn_surjective
#print axioms pathFn_adjacent
#print axioms pathFn_spoke
end HighSpokeOdd
