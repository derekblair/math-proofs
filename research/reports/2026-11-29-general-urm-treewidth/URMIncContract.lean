import URMIncLocal

namespace URMForestLift.Reduction.Incidence
open Finset
variable {E V U W : Type} [LinearOrder E] [LinearOrder V] [LinearOrder W]
    {g : Tree E V} {x y : V} {i : E} {f : V → U} {s : E → Prop} {w : E → W}
    {G : Net U W} {B ok : U → Prop} {t : W → Prop} {c : Paint U}

omit [LinearOrder W] in
/-- If the strong neighbor is blocked, the deleted vertex has at
most one remaining constraint. The same holds when the other half
has been opened. Otherwise the contracted edge forces agreement. -/
theorem extend_color (inj : Function.Injective f)
    (hi : i ∈ g.edges) (ends : g.ends i = (x,y) ∨ g.ends i = (y,x))
    (size : (incident g x).card ≤ 2)
    (h : Legal (part (contract g i hi x y ends) w s f) ok t c) :
    ∃ d, Legal (part g w s f) ok t d ∧ ∀ u, u ≠ f x → d u = c u := by
  classical
  have mem : i ∈ incident g x := mem_filter.mpr ⟨hi,by rcases ends with a|a <;> simp [a]⟩
  have right : other g x i = y := by
    have d := distinct g i hi
    rcases ends with a|a <;> rw [a] at d
    · simp [other,a]
    · change y ≠ x at d
      simp [other,a,d]
  let need := fun j => j ∈ incident g x ∧ s j ∧ t (w j) ∧ ok (f (other g x j))
  have matchY (a : need i) (j) (b : need j) : c (f (other g x j)) = c (f y) := by
    by_cases eq : j = i
    · rw [eq,right]
    have use := legal_net.mp h j ⟨mem_erase.mpr ⟨eq,(mem_filter.mp b.1).1⟩,b.2.1⟩
    have yes : ok (f y) := right ▸ a.2.2.2
    rcases around b.1 with z|z <;>
      simp only [contract,z,squash,if_pos rfl,if_neg (away b.1)] at use
    · exact (use yes b.2.2.2 b.2.2.1).symm
    · exact use b.2.2.2 yes b.2.2.1
  obtain ⟨k,hk⟩ : ∃ k : Fin 3, ∀ j, need j → c (f (other g x j)) = k := by
    by_cases a : need i
    · exact ⟨c (f y),matchY a⟩
    by_cases someNeed : ∃ j, need j
    · obtain ⟨j,hj⟩ := someNeed
      refine ⟨c (f (other g x j)),fun l hl => ?_⟩
      rw [onlyOther size mem hj.1 (fun e => a (e ▸ hj)) hl.1 (fun e => a (e ▸ hl))]
    · exact ⟨0,fun l hl => (someNeed ⟨l,hl⟩).elim⟩
  let d : Paint U := fun u => if u = f x then k else c u
  have fix (z) (ne : z ≠ x) : d (f z) = c (f z) := if_neg (inj.ne ne)
  have here : d (f x) = k := if_pos rfl
  refine ⟨d,legal_net.mpr ?_,fun u ne => if_neg ne⟩
  intro j hj a b q
  by_cases inc : (g.ends j).1 = x ∨ (g.ends j).2 = x
  · have m : j ∈ incident g x := mem_filter.mpr ⟨hj.1,inc⟩
    have use := fix _ (away m)
    rcases around m with u|u <;> rw [u] at a b ⊢
    · exact here.trans ((hk j ⟨m,hj.2,q,b⟩).symm.trans use.symm)
    · exact use.trans ((hk j ⟨m,hj.2,q,a⟩).trans here.symm)
  · obtain ⟨u,v⟩ := not_or.mp inc
    have ne : j ≠ i := by intro e; exact inc (by rw [e]; exact (mem_filter.mp mem).2)
    have use := legal_net.mp h j ⟨mem_erase.mpr ⟨ne,hj.1⟩,hj.2⟩
    simp only [contract,squash,if_neg u,if_neg v] at use
    rw [fix _ u,fix _ v]
    exact use a b q

theorem drop_one (inj : Function.Injective f) (out : Free G (f x)) (nb : ¬ B (f x))
    (hi : i ∈ g.edges) (ends : g.ends i = (x,y) ∨ g.ends i = (y,x))
    (keep : s i) (size : (incident g x).card ≤ 2)
    (best : ∀ j ∈ incident g x, w j ≤ w i) :
    Related B (plus (part g w s f) G)
      (plus (part (contract g i hi x y ends) w s f) G) := by
  intro S stable
  have hidden : ¬ S (f x) := by
    intro hx
    rcases stable with a|a
    · exact thin inj out size ((a _ hx).resolve_left nb)
    · have free : Free (part (contract g i hi x y ends) w s f) (f x) :=
        part_free (fun _ hv => inj.ne (mem_erase.mp hv).1)
      exact (free.plus out).no_fork ((a _ hx).resolve_left nb)
  intro ok ho t ht c
  constructor
  · rintro ⟨d,h,eq⟩
    obtain ⟨law,ext⟩ := legal_plus.mp h
    exact ⟨d,legal_plus.mpr ⟨project_color hi ends keep best (ho _ hidden) ht law,ext⟩,eq⟩
  · rintro ⟨d,h,eq⟩
    obtain ⟨law,ext⟩ := legal_plus.mp h
    obtain ⟨e,h₁,h₂⟩ := extend_color inj hi ends size law
    refine ⟨e,legal_plus.mpr ⟨h₁,ext.edit out h₂⟩,fun u hu => ?_⟩
    exact (h₂ u (by rintro rfl; exact hidden hu)).trans (eq u hu)

end URMForestLift.Reduction.Incidence
#print axioms URMForestLift.Reduction.Incidence.extend_color
#print axioms URMForestLift.Reduction.Incidence.drop_one
