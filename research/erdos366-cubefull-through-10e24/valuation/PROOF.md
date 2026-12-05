# Forced exponent divisibility for 3-full neighbors of powers of two

The issue is the consecutive 3-full variant of [Erdős, printed p. 31](https://www.renyi.hu/~p_erdos/1976-39.pdf#page=7). For e≥3, the endpoint 2^e is itself 3-full. This packet constrains when either neighbor can be 3-full. It does not decide the variant for arbitrary 3-full endpoints.

## Transfer rule, valid for unbounded exponents

For an odd prime p and integer w congruent to 1 modulo p, v_p(w^u−1)=v_p(w−1)+v_p(u) for u≥1. The prime-to-p step follows from the geometric series being congruent to u modulo p. For u=p the leading binomial term has valuation v_p(w−1)+1, and all other terms have larger valuation; iterating gives the result.

For a lower neighbor, take d=ord_p(2) and a=v_p(2^d−1). Whenever d divides e, the valuation is a+v_p(e) since d divides p−1. If a∈{1,2}, requiring the neighbor to be 3-full forces p^(3−a) to divide e. For the upper neighbor, use even order 2d, a=v_p(2^d+1), and require e/d odd, equivalently d divides e and v₂(d)=v₂(e). Apply the same valuation proof to w=−2^d, or note v_p(2^(2d)−1)=v_p(2^d+1). Again p^(3−a) must divide e. In both cases only small-modulus residue computations modulo p² and p³ are needed, never the full large neighbor.

Start with a seed known to divide e (2 or 3 for a lower neighbor, 2^k with fixed v₂(e)=k for an upper neighbor). Every rule whose d divides the currently forced integer adds a required prime power via lcm. All conclusions hold for every e in the given class, not merely for enumerated exponent values. Since each rule uses only the base residue modulo p^(a+1), the same proof even applies to any base x≡2 modulo the product of these prime powers across the selected trace, for x>1.

## Exact finite witness graphs, unbounded divisibility

Generate every relevant odd prime p≤2,000,000 by an elementary Eratosthenes sieve, compute its order by removing prime divisors of p−1, and certify a exactly as above if a<3. Include M127=2^127−1 as one additional lower witness; its deterministic full-prime certificate is embedded in the script. The resulting closures are exact forced integer divisors, not successful candidate exponents:

| Class | Digits of required divisor | Forced steps | Decimal SHA-256 |
|---|---:|---:|---|
| lower, even e | 3,863 | 354 | 459ea38b8554da7c147305ad5e02cfb9f7cbed3e3f6f4567edf2577e0288dddb |
| lower, e divisible by 3 | 262 | 20 | 288a82921862d26ebe6c4ed53a32d19701651c23bad8cd8f6f3a1438433d75fe |
| upper, odd e | 72 | 9 | 4d3ad639fd09070143f6631ca73ad06d4dc4470f4b2405392615ad541bf08d18 |
| upper, v₂(e)=1 | 405 | 41 | e4cebdde98faf75615da4b0b0ed3adb938b4e80e0014bd2063b5fa2602a3871a |
| upper, v₂(e)=2 | 47 | 5 | 5f7054fdfa8a5c6e5114cdb508a420d50179fda657c281bda2f9aa931f39921e |

For example, 3|e and a 3-full lower neighbor first force 7²|e, then 127²|e, then M127²|e. For an odd upper exponent, the first forced factors are 3² and 19² (since 2^9+1=3³·19); the full closure extends them. These are separate tractable restrictions beyond the old fixed smooth-exponent/exceptional-support cut.

## All upper neighbors excluded below exponent 2^20

For fixed k=v₂(e) with 0≤k≤19, the code verifies one prime factor p exactly to exponent one in the Fermat number 2^(2^k)+1. The table of candidate factors comes from the [historical Fermat factor records](https://www.fermatsearch.org/factors/faclist.php); replay proves primality and the valuations by modular calculations, not by trusting the table. Thus 2^k p² divides e. For k≤2 the preceding closure is stronger. The only bottleneck below 2^20 from the first-stage bounds is k=3: 8·257²=528,392. Here two additional explicit primes 4,227,137 and 638,297,537 each divide 2^528392+1 to exponent one; their exact congruences and primality are checked, so the forced divisor becomes 3,846,761,117,994,611,598,366,098,717,038,178,312. Every k≤19 now forces a divisor ≥2^20. For k≥20 the exponent itself is already ≥2^20. Therefore no 2^e has a 3-full upper neighbor for 3≤e<2^20. This statement neither excludes all upper neighbors nor covers all odd lower exponents.

The primality controls use trial division for small witnesses and recursive complete-factor witnesses for larger ones. For a verified factorization of N−1, a unit a with a^(N−1)=1 mod N and gcd(a^((N−1)/q)−1,N)=1 for each prime q dividing N−1 has order N−1 modulo every prime divisor of N; hence any such divisor is ≥N and N is prime. Everything replays in standard Python with no external database or big integer factoring at replay time. No priority claim is made for the individual factors or for the broad conjecture. This is not an end-to-end Lean result.
