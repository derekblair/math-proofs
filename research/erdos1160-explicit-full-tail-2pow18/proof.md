# Erdős #1160 full explicit tail at a ≥ 2^18

For all integers a≥262144 the previously verified group and rank allocations, with the sharpened inequalities below, imply g(3·2^a)<g(2^(a+2)). This improves the explicit 2^20 benchmark by a factor of four. The eventual statement itself is due to [Li–Qiao v3](https://arxiv.org/html/2610.14509v3). No intervening finite range or Lean claim is made.

Use the sealed 2^20 full proof (SHA 67469721d0ab036b5a37c86c330bed5b54d8232830e2083b0478551b0481db95) with its 2^22/marked-rank dependencies. Carry over the structural partition, fixed-subgroup relative theorem, count of charts and multiplier marks, no-split rank receiver, old-four and split-marker allocations, and high-defect bound. This changes only BNV error constants, the short/long receiver funding thresholds, and the middle boundary to ρ₀=27/2000; all inherited group premises apply because a≥240, k≥79, and c>4a/5−1≥6^6.

## Unweighted dyadic bounds

In the small-head BNV block estimate from 2^22, write x=R/m≤3/5 and h=121/72. The previous error is at most m^(8/3) f(x), where f(x)=x^(2/3)[x²+h(1−x)²]. Its derivative for x>0 has the sign of 4(1+h)x²−5hx+h, positive because its discriminant is h(9h−16)<0. Thus f(x)≤f(3/5)<9/20, checked by cubing. Keep the earlier cubic cap 9/125; the R<8 exceptional error still fits within the separately charged m². For large head R≥3m/5, the square-root block proof bounds the error by R²√R+(3√R+2)VW/2 with V≤W≤2m/5. This is at most (1+6/25)m^(5/2)+(4/25)m²≤(5/4)m^(5/2) at m≥256. Keep its earlier cubic cap 2/27. The same +9m² presentation and abelian extra-bit accounting applies.

## Middle band

For ρ=r/a∈[27/2000,1/10], the earlier cubic comparison loses D(ρ)=ρ(4/9−20ρ/9+325ρ²/108), increasing throughout this interval. At its lower endpoint D=7171077/1280000000>28/5000. With u=c/a≤973/1000, the small-head error net of its cubic saving is bounded by (9/(20·64))u²−(7/3375)u³, increasing for u∈[0,1] and at most 512580855367/108000000000000<24/5000. The large-head error is at most (5/(4·512))a³<24a³/5000. Including the inherited lower-order terms and summing all middle categories, the log upper is (2/27−4/5000)a³+11a². The range ρ≤ρ₀ is handled below, and r≥k/10 by the unchanged high-defect theorem.

## Low band and shared ranks

Use the exact inherited mark formula r²(b+j*)+jb+2r²d+r³/4+2r²+d+3+2log₂(a+1), with j≤j*≤min(b,2r²) and b=a−2r; and the per-base supply log lower r d²−2lb−l²−3, l=2r+2, when the receiver’s elementary conditions hold. For a≥2^18 one has log₂(a+1)≤a/16 (check endpoint and derivative, or use dyadic interval growth).

Short band 2≤r≤2√a: the first three terms total ≤6r²a, and the last terms are bounded by (ρ₀/4+2/a+9/32+3/(4a))r²a<r²a/2. Fund when d²≥max(8ra,32a). For r≥4, 2lb≤(5/4)r²a; for r=2,3, use 2lb≤3r²a and the 32a threshold. Since l²≤9r², these margins against the mark bound (13/2)r²a exceed a≥log₂(a+2). For unfunded ranks, d/a≤1/√32<9/50, using both thresholds at a≥2^18, so the raw pure rank count is at most (369/5000)a³. The added mark is at most 26a².

Long band 2√a≤r≤ρ₀a: using jb≤a²≤r²a/4 and the exact remaining error <r²a/20 gives mark at most (23/10)r²a+2r²d. Fund when d²≥(27/10)ra. The real boundary d₀ satisfies d₀/a≤191/1000 and d₀≥r. Since rd²−2r²d increases past d₀, and the loss 2lb+l²+3 is at most (5/r+10/a)r²a<r²a/100, the surplus is at least r²a/125>a. For unfunded ranks put y=√((27/10)ρ), v=b/a=1−(20/27)y². Replacing d/a by y increases the raw count because d/a≤y≤191/1000≤v/2. The function y·v·(v−y)/2 is increasing in y in this range: twice its derivative is v²−2vy+v'(2vy−y²), at least (973/1000)²−2(191/1000)−(80/27)(191/1000)²>0. Hence its endpoint cap is (191/1000)(973/1000)(782/1000)/2. Add mark at most (23/10+2·191/1000)ρ₀²a³. Both unfunded totals, after the inherited 2log₂(a+1)+1≤2a+1 overhead, are below (37/500)a³, checked at 2^18.

In both bands every funded d satisfies d²≥32a, so the earlier good-form existence and no-split target bounds are valid (as n−e≥15a≥l+2 and (d−2)(l−2)≥5). Old-four surplus and rank sharing therefore follow exactly as in 2^20. The clean lower remains (2/27)a³−a−3. Each of the four absolute remainders (middle, low, old-four absolute, high defect) lies at least a² below it; divide by a² and check the exact lower endpoint, with the resulting positive-slope linear plus inverse terms increasing afterwards. The maximum of the rank-wise factored supply bounds suffices for the sum without assuming disjoint targets in one rank. Split-marker targets are disjoint, and the cyclic target remains unused, giving strictness.

The companion arithmetic replay checks the exact rational inequalities. It is not a group enumeration or a Lean formalization.
