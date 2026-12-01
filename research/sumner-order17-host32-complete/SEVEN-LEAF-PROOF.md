New cap32 at ℓ7: the weighted Dross–Havet certificate from #249 gives
n+ℓ−1+floor((n+ℓ−2−W)/2), with its exact antidirected special calculation.
For n17, ell7 and a directed path x→y→z, W≥3: if maximum length is ≥3
immediate; otherwise x starts a longest directed path, so x is a source.
If its outdegree≥2 the first up-edge weight is 2, and if outdegree one x
is an underlying leaf so J(x)≥1. The cap is 23+floor((22−3)/2)=32.
For antidirected orientations the two root minima sum to 20; unless
both equal 10, one is ≤9 and the result follows. Exact minima from the
star formulas in #249 give f=32−3s+ℓ_s, where s counts sinks and ℓ_s is
their underlying leaf count. Thus only (s,ℓ_s)=(8,2) and (9,5) need checks.
They are each other's reversals and the finite driver processes the
1,297 underlying skeletons supporting those choices, using rootless
proper-cap direct and actual-width adaptive median checks at host32.
1,090 direct, 190/9/8 adaptive at h4/5/6, 1,777 model checks, no residue.
No self-use of a B17/32 cap.
