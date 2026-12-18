
namespace AgrawalIV1
open Real
noncomputable def poissonDev (y m : ℝ) : ℝ := y * log (y / m) - y + m
noncomputable def poissonMode (k : ℕ) : ℝ :=
  (k:ℝ)^k/(k.factorial:ℝ)*exp (-(k:ℝ))
noncomputable def poissonSignedWeight (q a : ℝ) (k : ℕ) : ℝ :=
  poissonMode k*(exp (-a*poissonDev (k:ℝ) q)-exp (-poissonDev (k:ℝ) q))
def signedScale : ℕ := 2^56
noncomputable def poissonSignedLeft (q a : ℝ) (k : ℕ) : ℝ :=
  if (k:ℝ)< q then poissonSignedWeight q a k else 0
noncomputable def poissonSignedRight (q a : ℝ) (k : ℕ) : ℝ :=
  if q<(k:ℝ) then poissonSignedWeight q a k else 0
def adReplayRates : List (ℕ×ℕ×ℕ) := [(1,169,776284703538394915),(1,144,703251571921150552),(1,100,571223995292872201),(1,64,444939024366401192),(1,49,385023098352960356),(1,36,319199868643507704),(1,25,253084791819480337),(1,16,190146430612183756),(1,12,157998389788168369),(1,9,126582181306747646),(1,6,91452489906114168),(1,4,62770842659786716),(3,8,39546429451761557),(1,2,26189648279040016),(5,8,16813438608849851),(3,4,9806523989735040),(7,8,4053239664633446)]

end AgrawalIV1
