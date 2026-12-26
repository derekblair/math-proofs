import Tile6
open Finset
namespace ThreeColLower

theorem no_onehole7 (A : Finset ℕ) (D b : ℕ) (hD : 20≤D)
  (hb : 1≤b ∧ b≤6) (hsize : A.card*3=D+7) (hbound : ∀ a∈A,a≤D)
  (uniq : ∀ a∈A, ∀ c∈({0,b,7}:Finset ℕ), ∀ a'∈A, ∀ c'∈({0,b,7}:Finset ℕ),
    a+c=a'+c' → a=a' ∧ c=c') : False := by
  let B : Finset ℕ := {0,b,7}
  let S := (A ×ˢ B).image (fun p : ℕ×ℕ => p.1+p.2)
  have hB : B.card=3 := by
    have h1 : (0:ℕ)≠b := by omega
    have h2 : b≠7 := by omega
    simp [B,h1,h2]
  have hs : S.card=D+7 := by
    have hi : Set.InjOn (fun p : ℕ×ℕ => p.1+p.2) ↑(A ×ˢ B) := by
      intro p hp t ht he
      rcases mem_product.mp hp with ⟨hp1,hp2⟩
      rcases mem_product.mp ht with ⟨ht1,ht2⟩
      have h := uniq p.1 hp1 p.2 hp2 t.1 ht1 t.2 ht2 he
      exact Prod.ext h.1 h.2
    rw [show S.card=(A ×ˢ B).card from card_image_of_injOn hi,card_product,hB,hsize]
  have hBbound (z : ℕ) (hz : z∈B) : z≤7 := by
    simp [B] at hz
    rcases hz with h|h|h <;> omega
  have hSbound : S⊆range (D+8) := by
    intro x hx
    rcases mem_image.mp hx with ⟨p,hp,rfl⟩
    rcases mem_product.mp hp with ⟨hp1,hp2⟩
    exact mem_range.mpr (by have h1 := hbound _ hp1; have h2 := hBbound _ hp2; omega)
  have hfirst : ∃ n<10,n∉S := by
    by_contra hn
    push Not at hn
    apply no_tile7 A b hb _ uniq
    intro n hn'
    rcases mem_image.mp (hn n hn') with ⟨p,hp,he⟩
    rcases mem_product.mp hp with ⟨h1,h2⟩
    exact ⟨p.1,h1,p.2,h2,he⟩
  let Ar := A.image (fun a => D-a)
  let Br : Finset ℕ := {0,7-b,7}
  have hrB (c : ℕ) (hc : c∈B) : 7-c∈Br := by
    simp [B] at hc
    rcases hc with h|h|h <;> subst c <;> simp [Br]
  have hbB (c : ℕ) (hc : c∈Br) : 7-c∈B := by
    simp [Br] at hc
    rcases hc with h|h|h
    · subst c; simp [B]
    · rw [h,show 7-(7-b)=b by omega]; simp [B]
    · subst c; simp [B]
  have hbr (c : ℕ) (hc : c∈Br) : c≤7 := by
    simp [Br] at hc
    rcases hc with h|h|h <;> omega
  have huniq' : ∀ a∈Ar, ∀ c∈Br, ∀ a'∈Ar, ∀ c'∈Br,
    a+c=a'+c' → a=a' ∧ c=c' := by
    intro a ha c hc a' ha' c' hc' he
    rcases mem_image.mp ha with ⟨x,hx,rfl⟩
    rcases mem_image.mp ha' with ⟨y,hy,rfl⟩
    have h1 := hbound x hx
    have h2 := hbound y hy
    have h3 := hbr c hc
    have h4 := hbr c' hc'
    have h := uniq x hx (7-c) (hbB c hc) y hy (7-c') (hbB c' hc') (by omega)
    exact ⟨by rw [h.1],by omega⟩
  have hlast : ∃ n<10,D+7-n∉S := by
    by_contra hn
    push Not at hn
    apply no_tile7 Ar (7-b) (by omega) _ huniq'
    intro n hn'
    rcases mem_image.mp (hn n hn') with ⟨p,hp,he⟩
    rcases mem_product.mp hp with ⟨h1,h2⟩
    have hx := hbound p.1 h1
    have hy := hBbound p.2 h2
    exact ⟨D-p.1,mem_image.mpr ⟨p.1,h1,rfl⟩,7-p.2,hrB p.2 h2,by change p.1+p.2=D+7-n at he; omega⟩
  obtain ⟨n,hnt,hn⟩ := hfirst
  obtain ⟨m,hmt,hm⟩ := hlast
  let r := D+7-m
  have hne : n≠r := by dsimp [r]; omega
  have hrnot : r∉S := hm
  have hnr : n∉insert r S := by simp [hne,hn]
  have hs' : (insert n (insert r S)).card=D+9 := by
    rw [card_insert_of_notMem hnr,card_insert_of_notMem hrnot,hs]
  have hsub : insert n (insert r S)⊆range (D+8) := by
    intro x hx
    simp only [mem_insert] at hx
    rcases hx with h|h|h
    · subst x; exact mem_range.mpr (by omega)
    · subst x; exact mem_range.mpr (by dsimp [r]; omega)
    · exact hSbound h
  have h := card_le_card hsub
  rw [card_range,hs'] at h
  omega
end ThreeColLower
#print axioms ThreeColLower.no_onehole7
