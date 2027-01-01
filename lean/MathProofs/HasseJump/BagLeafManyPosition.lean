import MathProofs.HasseJump.BagLeafManyJoin
import MathProofs.HasseJump.BagLeafWeaveLimits

/-! # A common projection with the minimum mask prices -/

namespace HasseJump.Frontier.Detour.Leaf.Port.Many.Converse
open Finset Guide Interior Interior.Weave Slack Discovery

open Select

variable {m n : ℕ} {c : Scan m n} {g : GuideTree n}
  {p q : Fin m → Slot n} {W : Area n}

def volumeAt (K : ℕ) (D S W : Area n) := majority K W D S

def targetAt (k : ℕ) (D S : Area n) (g : GuideTree n) :=
  profile S (volumeAt (k+1) D S) g

def incoming (c : Scan m n) (g : GuideTree n) (i : Fin m) :=
  targetAt c.k (c.site.side i) (c.site.adh i) g

def outgoing (c : Scan m n) (g : GuideTree n) :=
  targetAt c.k c.site.total c.site.out g

def Priced (c : Scan m n) := c.price = Price.price c.graph c.site.total c.site.out

def Answers (c : Scan m n) (g : GuideTree n) :=
  ∀ p, (∀ i, Matches (p i) (incoming c g i)) →
    Result c (g.bag ∩ c.site.area) (g.names ∩ c.site.area) p (outgoing c g)

theorem pays (prices : Priced c) (linked : OpenLinked c.graph g.bag)
    (size : g.bag.card ≤ c.k+1) (ma : ∀ i, Matches (p i) (incoming c g i)) :
    FitsAt c (g.bag ∩ c.site.area) (g.names ∩ c.site.area) p (load (some (outgoing c g))) := by
  have h (i) := view_match (show c.site.adh i ⊆ c.site.area from inter_subset_right) (ma i)
  have le (i) : load (p i) ≤ majority (c.k+1) g.bag (c.site.side i)
      (c.site.area ∩ c.site.side i) := by
    rw [inter_comm c.site.area]
    exact (h i).2.2
  have st := Many.step linked size c.site.apart c.site.sub le
  have eq := restrict_mask g.bag c.site.sub
  refine ⟨fun i => ⟨(h i).1,(h i).2.1⟩,?_,?_⟩
  · have t := card_sdiff_add_card_inter (g.bag ∩ c.site.area) c.site.out
    rw [eq] at t
    have b := st.fits
    unfold amount at b
    omega
  rw [outgoing,targetAt,(profile_top _ _ _).2,eq,show c.price = _ from prices]
  exact st.upper

theorem repeat_position (valid : Leaf.Valid c.graph univ g)
    (fit : FitsAt c (g.bag ∩ c.site.area) (g.names ∩ c.site.area) p
      (load (some (outgoing c g))))
    (co : ∀ i, Copies (p i) (incoming c g i) (q i))
    (ih : Result c (g.bag ∩ c.site.area) (g.names ∩ c.site.area) q (outgoing c g)) :
    Result c (g.bag ∩ c.site.area) (g.names ∩ c.site.area) p (outgoing c g) := by
  obtain ⟨x,hx,hB,hF,hp,up⟩ := ih
  have e : (outgoing c g).mask = (g.bag ∩ c.site.area) ∩ c.site.out :=
    (profile_top _ _ _).1.trans (restrict_mask _ c.site.sub).symm
  have a := restrict_allow c.site.area (child_valid valid.1 valid.2.1 inter_subset_left valid.2.2).2
  have sx := sends c (g.bag ∩ c.site.area) up
  rw [hF,restrict_prune (g := g) c.site.sub] at sx
  refine joint_step (profile_padded _ _ _) e fit inter_subset_right inter_subset_right
    ?_ ?_ (by simp [allows,zero]) (by simp [zero]) ?_ hx.1 (zero_packed c) hx.2.one
    sx (sent_zero _ _) ?_
  · rw [hF]
    simp [zero,union_eq_right.mpr (inter_subset_inter g.bag_subset_names (subset_refl c.site.area))]
  · rw [hB,hF]; exact a
  · rw [hp]; exact fun i => (co i).2.2
  rw [e,restrict_mask _ c.site.sub]
  exact copy_out (profile_top _ _ _).1 (live_profile _ _ _)

end HasseJump.Frontier.Detour.Leaf.Port.Many.Converse
