# Exact obstruction in the unchanged 0.2221 dispatcher

This certificate exhibits a rational exponent profile in the failure set of the both-top dispatcher. It does not exhibit an integer pair. The two unresolved cells are not artifacts of floating point, a node cap, or the McCormick approximation.

Set the aggregate exponents to a=535/3072, b=679/4096, and c=417/2560, the upper corner of the small cell shared by cases 2 and 4. They satisfy 3a+4b+5c=2. Set t=336699427/3061841920 and take
    (x3,x4,x5,y3,y4,y5)=(a−1/3+3t,b−t,c−t,1/3−3t,t,t).
Both weighted endpoint sizes are 1. The largest left exponent is at class 3, and the largest right exponents tie classes 4 and 5, so both targeted endpoint cases apply. All initial success choices fail. In every modular orientation, the failure disjunct for fixing all other variables applies. The smallest such cost is m−x3−t for m=a+b+c.

For (3,4) and (3,5), class 3 is left-large and the other class right-large, strictly beyond the orientation event threshold even without its dyadic slack. Select the nonminimal high possibility, whose cost for pair (3,q) is
    f+h+[3(x3−h)+q(yq−h)]/(6q+3),  where h=(9/8)vg.
This is unaffected by either top continuation, which only handles minimal contact. For (4,5) take the low-fallback possibility, with cost a+h+[4(b−h)+5(c−h)]/68. All use exact h, agreeing with either McCormick plane at this shared corner. The special (3,4) contact cap does not apply since a+b>1/3+1/1000.

On this fixed aggregate slice with y4=y5=t, the selected (3,5) cost increases with slope 14/33, and the smallest modular fixing cost decreases with slope −4. The stated t is their exact intersection. The other selected rates are strictly greater than the common value R*=510095767/2296381440 (approximately 0.2221302429), and hence above 0.2221. This is sharp for these selected failure constraints on the slice; it is not a global optimum of the relaxed feasible set. No smaller spatial subdivisions or exact evaluation of the product alone can rule out this explicit profile using unchanged success conditions. Moving below it needs a stronger nonminimal-high, low-fallback, or joint arithmetic argument. This is not a lower bound on the exact listing problem or a claim of existence.

Run `python3 obstruction.py | cmp - REPLAY.log` to check the rational certificate.
