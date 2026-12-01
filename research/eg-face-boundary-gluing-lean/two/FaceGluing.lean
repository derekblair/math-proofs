
import TriangleLiftGraph

namespace TriangleLift

variable {V : Type*}

def pathWord (u v : V) (P : List V) : List V :=
  u :: (P ++ [v])

def outerWord (u v : V) (P Q : List V) : List V :=
  pathWord u v P ++ Q.reverse

def IsPathWord (G : SimpleGraph V) (u v : V) (P : List V) : Prop :=
  (pathWord u v P).Nodup ∧ (pathWord u v P).IsChain G.Adj

theorem pathWord_reverse (u v : V) (Q : List V) :
    (pathWord u v Q).reverse = pathWord v u Q.reverse := by
  simp [pathWord,List.reverse_cons,List.reverse_append]

theorem outer_cycle (G : SimpleGraph V) {u v : V} {P Q : List V}
    (hP : IsPathWord G u v P) (hQ : IsPathWord G u v Q)
    (hdis : P.Disjoint Q) (hsize : 0 < P.length+Q.length) :
    CycleWord G.Adj (outerWord u v P Q) := by
  obtain ⟨hpN,hpC⟩ := hP
  obtain ⟨hqN,hqC⟩ := hQ
  have hqRev : (pathWord v u Q.reverse).IsChain G.Adj := by
    rw [← pathWord_reverse, List.isChain_reverse]
    exact hqC.imp (fun {_ _} h => h.symm)
  have hqTail := List.isChain_cons.mp hqRev
  have hC : (outerWord u v P Q ++ [u]).IsChain G.Adj := by
    change ((pathWord u v P ++ Q.reverse) ++ [u]).IsChain G.Adj
    rw [List.append_assoc,List.isChain_append]
    refine ⟨hpC,hqTail.2,?_⟩
    intro x hx y hy
    have e : (pathWord u v P).getLast? = some v := by
      change ((u :: P) ++ [v]).getLast? = some v
      exact List.getLast?_concat
    rw [e] at hx
    have ex : v = x := by simpa using hx
    subst x
    exact hqTail.1 y hy
  have hN : (outerWord u v P Q).Nodup := by
    have hqData : u ∉ Q ∧ Q.Nodup ∧ ∀ w ∈ Q, w ≠ v := by
      obtain ⟨hu,hn⟩ := List.nodup_cons.mp hqN
      obtain ⟨hqn,_,he⟩ := List.nodup_append.mp hn
      exact ⟨fun hm => hu (List.mem_append_left _ hm),hqn,fun w hw => he w hw v (by simp)⟩
    obtain ⟨hQu,hQN,hQv⟩ := hqData
    refine List.nodup_append.mpr ⟨hpN,List.nodup_reverse.mpr hQN,?_⟩
    intro a ha b hb e
    subst b
    have hh : a ∈ Q := List.mem_reverse.mp hb
    change a ∈ u :: (P ++ [v]) at ha
    rcases List.mem_cons.mp ha with he | ha
    · exact hQu (he ▸ hh)
    · rcases List.mem_append.mp ha with ha | ha
      · exact List.disjoint_left.mp hdis ha hh
      · simp only [List.mem_singleton] at ha
        exact hQv a hh ha
  obtain ⟨hc,_,hclose⟩ := List.isChain_append.mp hC
  refine ⟨by simp [outerWord,pathWord]; omega,hN,hc,?_⟩
  intro a ha b hb
  have e : (outerWord u v P Q).head? = some u := rfl
  rw [e] at hb
  exact hclose a ha b hb

theorem outerLength (u v : V) (P Q : List V) :
    (outerWord u v P Q).length = P.length + Q.length + 2 := by
  simp [outerWord,pathWord]
  omega

theorem outerMarks (M : V → Bool) (u v : V) (P Q : List V) :
    (outerWord u v P Q).countP M =
      P.countP M + Q.countP M + (if M u then 1 else 0) + (if M v then 1 else 0) := by
  simp [outerWord,pathWord,List.countP_append, List.countP_cons]
  omega

/-- The P path is the entire interface; Q and R are the complementary boundary paths.
The two input boundaries and their outer boundary are simple cycles. -/
theorem two_face_gluing (G : SimpleGraph V) (M : V → Bool) {u v : V}
    {P Q R : List V}
    (hP : IsPathWord G u v P) (hQ : IsPathWord G u v Q) (hR : IsPathWord G u v R)
    (hPQ : P.Disjoint Q) (hPR : P.Disjoint R) (hQR : Q.Disjoint R)
    (hsize₁ : 0 < P.length+Q.length) (hsize₂ : 0 < P.length+R.length)
    (hsize₃ : 0 < Q.length+R.length) :
    let C₁ := outerWord u v P Q
    let C₂ := outerWord u v P R
    let C := outerWord u v Q R
    CycleWord G.Adj C₁ ∧ CycleWord G.Adj C₂ ∧ CycleWord G.Adj C ∧
      C.length + 2*(P.length+1) = C₁.length + C₂.length ∧
      C.countP M + 2*P.countP M + (if M u then 1 else 0) + (if M v then 1 else 0) =
        C₁.countP M + C₂.countP M := by
  dsimp only
  refine ⟨outer_cycle G hP hQ hPQ hsize₁,outer_cycle G hP hR hPR hsize₂,
    outer_cycle G hQ hR hQR hsize₃,?_,?_⟩
  · simp only [outerLength]
    omega
  · simp only [outerMarks]
    omega

#print axioms two_face_gluing
end TriangleLift

