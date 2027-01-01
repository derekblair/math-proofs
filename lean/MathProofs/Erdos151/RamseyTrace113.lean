import MathProofs.Erdos151.RamseyIncidence113
import MathProofs.Erdos151.RamseyRowMasks

/-! Retain the four marked indices with each numbered graph. The audit
checks the incidences on all fifteen records. Coverage is a hypothesis. -/
open Finset
namespace Erdos151.Trace113
open ActiveCuts.RowMasks Placed112

def support (n mask : ℕ) := (range n).filter fun i => mask.testBit i = true

def cost (g : List ℕ) (mask : ℕ) :=
  ∑ i ∈ support g.length mask, (support g.length (g.getD i 0)).card

def records : List (List ℕ × ℕ) :=
[
    ([10486464, 13762820, 19136546, 1315088, 12651016, 8487940, 16852993, 21024769, 19415050, 18358289, 4347936, 3703888, 8922248, 53824, 8660352, 141472, 1704048, 19235842, 4866060, 334592, 33622538, 33687813, 33817746, 33574963, 33686468, 32505856], 25430016),
    ([11010184, 13762628, 19136546, 17891345, 12632584, 8415236, 18912258, 20984065, 8490112, 3681296, 279360, 4330272, 8718528, 197280, 1705008, 1835344, 536840, 19163138, 4363268, 16892417, 33604106, 33686085, 33818770, 33558835, 34209996, 32505856], 25428480),
    ([11010184, 20054084, 12845090, 21037073, 9486856, 1075204, 12620802, 17838337, 6392960, 17312784, 1327936, 135968, 2427072, 2294432, 17433648, 786768, 8925448, 12871682, 16946180, 115201, 33555634, 33566979, 33685836, 33751125, 33833610, 32505856], 25166112),
    ([12058760, 12714052, 19136546, 21037073, 1098248, 9463812, 17863682, 20984065, 1150080, 535568, 8667968, 6427424, 329920, 2294432, 2753584, 9175376, 8925448, 17065986, 168964, 21086721, 33554801, 33581061, 34080906, 33653795, 34209996, 32505856], 25167888),
    ([12058760, 17956932, 12845090, 21037073, 8438280, 18900996, 10523650, 20984065, 101504, 2632720, 5522240, 8524576, 1378496, 8585888, 656432, 1835344, 2633992, 288770, 16946180, 21086721, 33592323, 33620577, 34079884, 33564757, 34341034, 32505856], 25232384),
    ([12583616, 21102852, 11796514, 2363664, 9505288, 21070852, 16852993, 17879041, 1589258, 19406865, 1202208, 6849616, 8922248, 53824, 8660352, 141472, 2752624, 8750082, 21643276, 334592, 33555860, 33622540, 33818659, 33706005, 33817314, 32505856], 25168128),
    ([13107336, 10616900, 21233698, 19988497, 12632584, 9463812, 17863682, 1061121, 101504, 1584144, 6570816, 16913184, 2427072, 16974496, 656432, 2883920, 13119752, 288770, 8557572, 16892417, 33555176, 33592330, 33621013, 33882163, 34089036, 32505856], 25166976),
    ([13107336, 21102660, 11796514, 18939921, 9486856, 20998148, 1086466, 17838337, 8490112, 6827024, 279360, 1184544, 8718528, 197280, 2753584, 2883920, 536840, 8677378, 21140484, 16892417, 33556692, 33604108, 33817123, 33689877, 34341034, 32505856], 25166400),
    ([14680768, 9568516, 21233698, 8655120, 2165256, 10528772, 17911809, 17925121, 19415050, 18358289, 30848, 5899312, 2655304, 4392480, 8684864, 4346016, 8921296, 17082370, 671756, 334592, 33557186, 33558833, 33597445, 33636395, 33686468, 32505856], 25171968),
    ([17828992, 23069504, 16802848, 18913296, 4268296, 2232836, 9641986, 8441857, 9830418, 9994274, 11075589, 12861449, 6029480, 2883668, 592004, 4588168, 17056848, 17334624, 112896, 161280, 33559361, 33563690, 33593362, 33558464, 33751055, 32505856], 25178112),
    ([18350216, 21102660, 11796514, 12648465, 18924040, 20998148, 8426498, 10498305, 5344384, 8924176, 2376512, 135968, 1378496, 1245856, 9045040, 786768, 17314056, 2385922, 21140484, 115201, 33566981, 33686676, 33816874, 33571532, 33882163, 32505856], 25297152),
    ([19398792, 10616900, 18087970, 13697041, 18924040, 12609540, 21009410, 8401153, 4295808, 535568, 8667968, 3281696, 329920, 1245856, 1705008, 9175376, 19411208, 17065986, 168964, 4309505, 33581068, 33622035, 34079080, 33588394, 33751125, 32505856], 25692160),
    ([22020992, 18877504, 16848928, 17966096, 4456744, 1573396, 8593410, 10653697, 11026449, 10764321, 13172746, 9732102, 1335428, 6852680, 16945920, 92288, 296004, 4735176, 17373712, 402720, 33560617, 33563522, 33694737, 33558464, 33832975, 32505856], 25174048),
    ([22023296, 18875200, 1074208, 4233232, 17899784, 16912900, 8593410, 10539009, 12976146, 9994274, 11075589, 10764297, 1835176, 7077972, 17369220, 17171080, 4473936, 557408, 112896, 161280, 33559061, 33565826, 33628425, 33558464, 33603635, 32505856], 25178112),
    ([23069376, 17957124, 12845090, 17043728, 2165256, 18973700, 9512961, 9490433, 11026442, 9969681, 5396512, 558160, 2630792, 16831040, 271744, 4335776, 4849776, 8750082, 671756, 17111808, 33556162, 33558833, 33653765, 33686468, 34086955, 32505856], 25166864)]

set_option maxHeartbeats 2000000 in
theorem checked : records.all (fun r => decide (26 ≤ cost r.1 r.2)) = true := by
  decide +kernel

noncomputable section
open scoped Classical
variable {V : Type} {G : SimpleGraph V} {T M : Finset V} {g : List ℕ} {f : ℕ → V} {mask : ℕ}

theorem image (r : Layout G T g f) (sub : M ⊆ T) (c : Codes f g.length mask M) :
    (support g.length mask).image f = M := by
  ext x
  constructor
  · intro i
    obtain ⟨j,v,rfl⟩ := mem_image.mp i
    exact (c j (mem_range.mp (mem_filter.mp v).1)).mp (mem_filter.mp v).2
  intro i
  obtain ⟨j,v,eq⟩ := r.onto x (sub i)
  exact mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_range.mpr v,(c j v).mpr (eq.symm ▸ i)⟩,eq⟩

theorem size_eq (r : Layout G T g f) (sub : M ⊆ T) (c : Codes f g.length mask M) :
    (support g.length mask).card = M.card := by
  have inj : Set.InjOn f ↑(support g.length mask) :=
    fun i a j b => r.inj i (mem_range.mp (mem_filter.mp a).1) j (mem_range.mp (mem_filter.mp b).1)
  rw [← image r sub c,card_image_of_injOn inj]

theorem cost_eq (r : Layout G T g f) (sub : M ⊆ T) (c : Codes f g.length mask M) :
    cost g mask = links G M T := by
  have inj (m) : Set.InjOn f ↑(support g.length m) :=
    fun i a j b => r.inj i (mem_range.mp (mem_filter.mp a).1) j (mem_range.mp (mem_filter.mp b).1)
  rw [links,← image r sub c,sum_image (inj mask)]
  apply sum_congr rfl
  intro i a
  have code : Codes f g.length (g.getD i 0) (neighborsIn G T (f i)) := by
    intro j b
    rw [r.edge i (mem_range.mp (mem_filter.mp a).1) j b,mem_neighbors]
    exact ⟨fun e => ⟨r.point j b,e⟩,And.right⟩
  rw [← image r (show neighborsIn G T (f i) ⊆ T from filter_subset _ _) code,card_image_of_injOn (inj _)]

def Cover (n e : ℕ) (rs : List (List ℕ × ℕ)) : Prop :=
  ∀ {G : SimpleGraph W} {T M : Finset W}, Thin G T 7 → T.card = n → mass G T = 2*e →
    M ⊆ T → M.card = 4 → Independent G M →
    ((T \ M).filter fun x => neighborsIn G M x = ∅).card = 2 →
    ∃ g mask f, (g,mask) ∈ rs ∧ Layout G T g f ∧ Codes f g.length mask M

theorem low (cover : Cover 25 66 []) : Bound 25 66 := by
  intro G T M thin order edges sub four ind two
  obtain ⟨g,m,_,i,_⟩ := cover thin order edges sub four ind two
  exact (List.not_mem_nil i).elim

theorem high (cover : Cover 26 76 records) : Bound 26 76 := by
  intro G T M thin order edges sub four ind two
  obtain ⟨g,m,f,i,r,c⟩ := cover thin order edges sub four ind two
  have lo : 26 ≤ cost g m := of_decide_eq_true (List.all_eq_true.mp checked (g,m) i)
  rw [cost_eq r sub c] at lo
  omega

end
end Erdos151.Trace113
