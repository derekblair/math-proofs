namespace AgrawalIV1.JointCover

def piLo : ℚ := 3141592653/10^9
def piHi : ℚ := 3141592654/10^9
def log2Lo : ℚ := 693147/10^6
def rateCap : ℚ := 40824830/10^8
def kernelCap : ℚ := 29/50
def kernelScale : ℚ := 797884562/10^9
def halfRootLo : ℚ := 707106781/10^9
def halfRootHi : ℚ := 707106782/10^9
def meshCap : ℚ := 590818/10^6

def rootLo (q : ℚ) : ℚ :=
  ((Nat.sqrt ((q.num.toNat*10^18)/q.den)):ℚ)/10^9

def recipRootHi (q : ℚ) : ℚ := (rootLo q)⁻¹

def hRat (n : ℕ) : ℚ :=
  let edge0 := recipRootHi (1-1/(2*(n:ℚ)))
  let edge1 := recipRootHi (1-1/(n:ℚ))
  let p1 := (3*halfRootHi+1)/4
  let p2 := (2*halfRootHi+2)/4
  let p3 := (halfRootHi+3)/4
  let interior := recipRootHi (1-p1^2/n) + recipRootHi (1-p2^2/n) + recipRootHi (1-p3^2/n)
  min meshCap (kernelScale*(1-halfRootLo)*(edge0+edge1+2*interior)/4)

def exactMoments : Array ℚ := #[1,
  127/286,
  24131325839053/77301679455000,
  5232205064235147490201/21007675351183641120000,
  9324032102523715368533014485089/44202896816353179465881239920000,
  862140343091192250971340146760591070067/4661144828632397783393624555364009600000,
  15385450517874539996966316053356966798993566203/92733049496664274821694197720781140803750400000,
  49077893103604271660791014307742411726322314161130835616297/324547879355835971944407548706663335839882859791104000000000,
  609318558456291014207441547853115319022866005708360012086819820129/4368740707885274636482522721280025873723176335033064847296000000000]

def coeffCache (j : ℕ) : ℚ := exactMoments[j]?.getD 0

def kernelPoly (z : ℚ) : ℚ :=
  ∑ j ∈ Finset.range 9, (-1:ℚ)^j*z^j*coeffCache j/(j.factorial:ℚ)

def lRat (l r : ℚ) : ℚ :=
  if 3/2 ≤ l then kernelCap
  else min kernelCap (kernelScale*r*kernelPoly (l^2))

def expRecip (z : ℚ) : ℚ :=
  (∑ j ∈ Finset.range 13, z^j/(j.factorial:ℚ))⁻¹

def eOne (T r : ℚ) : ℚ := expRecip (r^2+r^4/(6*T^2)+2*r^6/(45*T^4))

def tLo (b : Box) : ℚ := 2*(b.rl+b.sl)/piHi
def tHi (b : Box) : ℚ := 2*(b.rh+b.sh)/piLo
def nLow (b : Box) : ℕ := max 2 (⌈(6*(tLo b)^2:ℚ)⌉.toNat)
def aBound (b : Box) : ℚ := min rateCap (tHi b/rootLo (nLow b:ℚ))

def eRat (b : Box) : ℚ :=
  if tHi b = 0 then 2
  else min (max 1 (2*expRecip (log2Lo*(tLo b)^2))) (eOne (tHi b) b.rl+eOne (tHi b) b.sl)

def upper (b : Box) : ℚ :=
  lRat b.rl b.rh+lRat b.sl b.sh+aBound b*(1+hRat (nLow b)+eRat b)

def leafCheck (b : Box) : Bool := decide (upper b < 2)

end AgrawalIV1.JointCover
