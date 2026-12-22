import MathProofs.C10StrongClique.Stages
import MathProofs.C10StrongClique.Split

/-! From actual matched edges to the short list of scaffold shapes. -/

namespace C10Profile.Scaffold

open C8Skeleton (InjectiveOnPrefix Realized adj)
variable {V : Type} {G H : SimpleGraph V} {spoke : ℕ → V}

theorem labels {k : ℕ} (e : Fin k → Bool → V)
    (inj : Function.Injective (fun p : Fin k × Bool => e p.1 p.2))
    (edges : ∀ i, H.Adj (e i false) (e i true)) (pos : 0 < k) :
    ∃ s : ℕ → V, InjectiveOnPrefix s (2*k) ∧
      ∀ j, j < k → H.Adj (s (2*j)) (s (2*j+1)) := by
  let pair (i : ℕ) : Fin k × Bool := (⟨(i/2)%k,Nat.mod_lt _ pos⟩,decide (i%2=1))
  let s (i : ℕ) := e (pair i).1 (pair i).2
  refine ⟨s,?_,?_⟩
  · intro i j hi hj h
    have he : pair i = pair j := inj h
    have p := congrArg (fun x : Fin k × Bool => x.1.val) he
    have b := congrArg Prod.snd he
    change (i/2)%k = (j/2)%k at p
    change decide (i%2=1) = decide (j%2=1) at b
    rw [Nat.mod_eq_of_lt (by omega : i/2<k),Nat.mod_eq_of_lt (by omega : j/2<k)] at p
    by_cases ai : i%2=1 <;> by_cases aj : j%2=1
    · omega
    · simp [ai,aj] at b
    · simp [ai,aj] at b
    · omega
  · intro j hj
    have a : 2*j/2=j := by omega
    have b : (2*j+1)/2=j := by omega
    have c : (2*j)%2=0 := by omega
    have d : (2*j+1)%2=1 := by omega
    simpa [s,pair,a,b,c,d,Nat.mod_eq_of_lt hj] using edges ⟨j,hj⟩

def Paired (H : SimpleGraph V) (s : ℕ → V) (m : ℕ) :=
  InjectiveOnPrefix s (2*m) ∧ ∀ j, j < m → H.Adj (s (2*j)) (s (2*j+1))

theorem Paired.lower {m n} (p : Paired H spoke m) (h : n ≤ m) : Paired H spoke n :=
  ⟨fun i j hi hj => p.1 i j (by omega) (by omega),fun j hj => p.2 j (by omega)⟩

theorem five (sub : H ≤ G) (strong : StrongEdges G H) (free : Free G)
    (p : Paired H spoke 5) : Occurs G spoke 5 bank5 := by
  have s1 := p.lower (show 1 ≤ 5 by decide)
  have r1 : Occurs G spoke 1 bank1 :=
    ⟨_,List.mem_cons_self,⟨C8Skeleton.startOne spoke s1.1 (sub (s1.2 0 (by decide)))⟩⟩
  have s2 := p.lower (show 2 ≤ 5 by decide)
  have r2 := advance r1 s2.1 s2.2 sub strong free stage2
  have s3 := p.lower (show 3 ≤ 5 by decide)
  have r3 := advance r2 s3.1 s3.2 sub strong free stage3
  have s4 := p.lower (show 4 ≤ 5 by decide)
  have r4 := advance r3 s4.1 s4.2 sub strong free stage4
  have s5 := p.lower (show 5 ≤ 5 by decide)
  have r5 := advance r4 s5.1 s5.2 sub strong free stage5
  exact r5

theorem six (sub : H ≤ G) (strong : StrongEdges G H) (free : Free G)
    (p : Paired H spoke 6) : Occurs G spoke 6 bank6 :=
  advance (five sub strong free (p.lower (by decide))) p.1 p.2 sub strong free stage6

theorem seven (sub : H ≤ G) (strong : StrongEdges G H) (free : Free G)
    (p : Paired H spoke 7) : Occurs G spoke 7 bank7 :=
  advance (six sub strong free (p.lower (by decide))) p.1 p.2 sub strong free stage7

theorem eight (sub : H ≤ G) (strong : StrongEdges G H) (free : Free G)
    (p : Paired H spoke 8) : Occurs G spoke 8 bank8 :=
  advance (seven sub strong free (p.lower (by decide))) p.1 p.2 sub strong free stage8

/-- The nine-pair normal form is also checked, independently of the
fact that the eight-pair upper bound already applies to larger matchings. -/
theorem nine (sub : H ≤ G) (strong : StrongEdges G H) (free : Free G)
    (p : Paired H spoke 9) : Occurs G spoke 9 bank9 :=
  advance (eight sub strong free (p.lower (by decide))) p.1 p.2 sub strong free stage9

private theorem shape : ∀ g ∈ bank8,
    (∀ i j : Fin 7, i ≠ j → adj g (2*i.val) (2*j.val) = true) ∧
    (∀ i : Fin 7, adj g 14 (2*i.val) = true ∨ adj g 15 (2*i.val) = true) :=
  by decide +kernel

theorem split_of_eight (sub : H ≤ G) (strong : StrongEdges G H) (free : Free G)
    (p : Paired H spoke 8) : Nonempty (Split G H) := by
  obtain ⟨g,hg,⟨r⟩⟩ := eight sub strong free p
  obtain ⟨cl,span⟩ := shape g hg
  have size := r.size
  let c : Fin 7 ↪ V := ⟨fun i => r.lab (2*i.val),by
    intro i j e
    have eq := r.injective (2*i.val) (2*j.val) (by omega) (by omega) e
    exact Fin.ext (by omega)⟩
  let l : Fin 7 ↪ V := ⟨fun i => r.lab (2*i.val+1),by
    intro i j e
    have eq := r.injective (2*i.val+1) (2*j.val+1) (by omega) (by omega) e
    exact Fin.ext (by omega)⟩
  have ne (a b : ℕ) (ha : a < 16) (hb : b < 16) (h : a ≠ b) : r.lab a ≠ r.lab b :=
    fun e => h (r.injective a b (by omega) (by omega) e)
  let F : Fan G H 7 := {
    c := c, l := l
    sep := fun i j => ne (2*i.val) (2*j.val+1) (by omega) (by omega) (by omega)
    clique := fun i j h => r.edge _ _ (by omega) (by omega) (cl i j h)
    spoke := fun i => r.before_adj p.2 (k := i.val) (by omega) }
  refine ⟨⟨F,r.lab 14,r.lab 15,?_,?_,?_,?_,r.before_adj p.2 (k := 7) (by decide),?_⟩⟩
  · exact fun i => ne 14 (2*i.val) (by decide) (by omega) (by omega)
  · exact fun i => ne 15 (2*i.val) (by decide) (by omega) (by omega)
  · exact fun i => ne 14 (2*i.val+1) (by decide) (by omega) (by omega)
  · exact fun i => ne 15 (2*i.val+1) (by decide) (by omega) (by omega)
  · intro i
    exact (span i).imp (r.edge 14 (2*i.val) (by omega) (by omega))
      (r.edge 15 (2*i.val) (by omega) (by omega))

theorem large_matching [Fintype V] [DecidableRel G.Adj] [DecidableRel H.Adj]
    (sub : H ≤ G) (strong : StrongEdges G H) (free : Free G)
    {d : ℕ} (cap : ∀ v, G.degree v ≤ d)
    {k : ℕ} (e : Fin k → Bool → V)
    (inj : Function.Injective (fun p : Fin k × Bool => e p.1 p.2))
    (edges : ∀ i, H.Adj (e i false) (e i true)) (hk : 8 ≤ k) :
    8 ≤ d ∧ H.edgeFinset.card ≤ target d := by
  obtain ⟨s,hi,he⟩ := labels e inj edges (by omega)
  have p : Paired H s k := ⟨hi,he⟩
  obtain ⟨S⟩ := split_of_eight sub strong free (p.lower hk)
  exact S.upper sub strong free cap

end C10Profile.Scaffold
