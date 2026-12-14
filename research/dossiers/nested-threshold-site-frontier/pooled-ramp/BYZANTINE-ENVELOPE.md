# Exact Byzantine/erasure limits with verifiable pooled replies

**Conditional research result.** The existing 130-site, 160-capsule
pooled layout admits an honest-sender envelope whose authorized decoder
rejects false site replies and still recovers in the exact attainable
joint fault region:
```
  no wholly unavailable credential domain:  up to 8 physical fault sites;
  one wholly unavailable credential domain:  up to 6 physical fault sites.
```
A physical fault site in this count can be crashed, withholding, or
sending arbitrary replies. Count their **union**, not separate full
quotas. The frontier is exact for the existing linear code: the next
site already permits an information-theoretic erasure failure. This
does not protect availability against every one of the 63 sites
permitted by the separate confidentiality budget withholding at once.

This is not a new encryption primitive, no malicious-sender PVSS
proof, and no implementation or deployment. Per-share commitments
and one-time verification-key binding are existing ideas; the
contribution is the program of exact topology/rank, honest-sender
Byzantine recovery, and guarded adaptive confidentiality in one
matched model. See [modern PVSS constructions](https://www.sciencedirect.com/science/article/pii/S0920548925001199)
for the stronger goal of proving consistency of encrypted shares
from a potentially dishonest dealer.

## 1. Public commitment, private opening

Use the [active envelope](ACTIVE-ENVELOPE.md) and attach to each
ordered slot a public commitment to its 32-byte ramp share z_i.
Include the commitment vector in the full signed body.
Encrypt (z_i, its opening randomness) instead of only z_i in that
slot's existing verification-key-labelled authenticated wrapper.
On a trusted private authenticated reply channel the decoder accepts
a slot reply only when it opens that exact slot commitment to a
canonical field symbol. Ignore invalid or missing replies. For an
honest sender every accepted value is the original z_i except on
a commitment-binding failure. Honest parties need not use fresh
randomness when replying; they return the opening already sent
to them. Endpoints verify the canonical signed body before opening.
No honest raw partial decryption output is made available to the
attacker by the chosen-ciphertext oracle.

One concrete **conditional** commitment option uses a shared uniform
binary matrix A in authenticated public parameters and a quantum-secure
PRG G with a kappa-bit seed. To commit to a d-bit symbol z, transmit
```
                  C = G(s) xor A z,
```
where s is independently uniform and A has M rows and d columns.
Open by disclosing (z,s). This is a vector version of the PRG-shift
idea in [Naor's bit commitment](https://doi.org/10.1007/BF00196774);
no novelty is claimed for the transform. It is a CRS model, not a
plain-model claim and not an approved recipe for production.
Hiding for one unopened commitment is exactly a PRG hybrid: replace
G(s) by uniform, which is unchanged by xor with Az.

For binding, any two distinct z,z' at the same commitment force
A(z xor z')=G(s) xor G(s'). For every fixed nonzero difference
and seed pair, uniform A makes the left side uniform in M bits.
A union bound over fewer than 2^d differences and 2^(2kappa)
seed pairs gives probability at most 2^(d+2kappa−M) that the
**entire CRS** permits two different messages under any commitment.
This is one bad-CRS term, not multiplied by number of users,
commitments, opened slots, or forged replies. It does not require
the PRG to be injective in the seed. Equal symbol with a second
seed would not affect correctness. Never let a sender or a site
substitute a chosen matrix for the authenticated CRS.

## 2. The exact joint fault frontier

The four rosters contain 40 slots each and two rosters overlap at
exactly five physical sites. Private sites and each pair's shared
sites are disjoint. After a loss L_i in a remaining roster, its
available rank is
```
                rho_i=max(0,min(2,7−L_i)).
```
The designated decoder recovers precisely when total rank is at least five.
For smaller rank the available **symbol vector alone** does not determine
the secret, because the Moore/ramp code gives exact privacy for that
vector. The negative statement is about this code and response interface,
not information-theoretic secrecy of the full computational envelope or
impossibility for arbitrary alternative encodings.

With one whole credential domain unavailable, the three other
domains start at total rank six. A failure needs a loss of at
least two ranks. Either one roster loses seven sites, or two
rosters each lose at least six. The latter requires at least
6+6−5=7 distinct physical sites. Thus six physical fault sites
are always tolerable. Seven private sites in one surviving
roster already cause failure. With no whole-domain loss, rank
starts at eight. A failure needs loss of at least four ranks.
The only minimal rank-loss patterns are:
* (2,2): two rosters each lose seven sites, needing at least
  7+7−5=9 physical sites.
* (2,1,1): at least 7+6+6=19 local lost slots, needing at least
  ten physical sites because a site affects at most two rosters.
* (1,1,1,1): at least 24 local losses, needing at least twelve.

Thus eight faults always recover. Nine can fail: erase all five
sites shared by two domains and two private sites in each.
With two whole domains unavailable, total rank is at most four
even before any site loss. A single Byzantine domain can be handled
as the one lost domain, provided no other whole domain is absent
and the remaining bad/crashed sites fit the corresponding cap.

This is a worst-case liveness statement about an honest signed
envelope and private/authenticated honest replies; it allows every
Byzantine location to withhold. It assumes the decoder receives
the other replies within the relevant availability model. It
does not guarantee network latency, no side-channel leakage,
or a separate budget for compromised hosts affecting more
credentials than specified by the roster.

## 3. Extend the active confidentiality proof

Use exactly the prior active model plus arbitrary reply
substitution at slots controlled by the allowed disclosed domains
and sites. Their raw keys/openings are already within the disclosure
budget. Those controls count in the witness guard whether or not
the adversary explicitly requests the keys. Unsupported loss
masks fail normally. The exact challenge ciphertext remains
prohibited under **every** response overlay and mask, and the
trusted decoder returns only plaintext or generic failure.

The prior signature hybrid and topology guard/thinning are unchanged.
In the real bound the hidden witness changes no reply before it
intersects the corruption set. A substituted witness reply from
a corrupted site is impossible on a retained transcript. Carry
out the native KEM hybrids, wrapping integrity suppression and one-use
confidentiality hybrids as before. The wrapper dummy now has the
length of a full (symbol, opening) record; it does not need to open
the commitment, because all query uses of that challenge native
capsule at witness slots have already been made unavailable. A
simulator knows all challenged share values while performing these
hybrids, and can verify any attacker-supplied opening with public
parameters. It exposes no authentic witness opening.

Next replace G(s_i) in each witness commitment by uniform. This is
one PRG hybrid per commitment per challenge bit: the seed never
appears anywhere else in the hybrid, and independent seeds for
non-witness commitments are sampled by the reduction. Hence the
public witness commitments can be uniform strings independent of
the secret. The whole signature is generated on the hybrid body
as needed. Commitment verification on other oracle inputs is a
public computation; it gives no extra oracle on the PRG seed.
This proves the hybrid even if opening/corruption choices outside
W are adaptive, without claiming unrestricted selective-opening
security for the primitive. Non-witness symbols and their opening
randomness are jointly independent of the secret by the same
normalized share shift plus independently sampled coins. As before
the outer AEAD confidentiality closes the proof. In the previous
advantage bound, add at most 2s e_prg/lambda for s≤19. The same
separate OTS term, topology loss, QPT/classical interfaces, and
prior sampling qualifiers hold. The statistical binding event
only affects the correctness claim; the indistinguishability
hybrids do not condition on a good CRS.

## 4. Matched framing and reproducibility

With d=kappa=256 and M=896, the bad-CRS probability is at
most 2^-128, the commitment adds 112 bytes and the encrypted
seed opening 32 bytes per slot. The public matrix has 28,672
bytes once for the suite, before identifiers. This is a size
illustration conditional on an appropriate PRG, not a bit-strength
claim. With [FIPS 203 ML-KEM-768](https://csrc.nist.gov/pubs/fips/203/final)
1,088-byte capsules, a 32-byte field symbol, and 16-byte internal
tag, the new total is 204,800 bytes for the 160 slots and
208,640 bytes for 163 under the same framing, before the OTS,
outer ciphertext or response traffic. Compared to the previous
active envelope it adds 23,040 slot-record bytes, not counting
CRS provisioning. It trades wire cost for correctness under
incorrect endpoint replies in a bounded fault union. It does not
beat standard single-recipient encryption or improve standard
KEM cryptanalytic assumptions. The existing 104-reply optimization
only applies to an identified honest survivor mask; the verifier
may need to request more responses while locating faults.

The exact finite replay below checked 90,662 grouped physical
erasures with zero or one complete domain unavailable and finds
the first rank failures at nine and seven sites. No new Lean or
independent proof review, no security test, and no priority claim.
```js
const types=[...Array.from({length:4},(_,i)=>[i]),[0,1],[0,2],[0,3],[1,2],[1,3],[2,3]];
const loss=[0,0,0,0],first=[Infinity,Infinity];let profiles=0;
function go(i,k){
 if(i===types.length){profiles++;for(let d=-1;d<4;d++){
  const rank=loss.reduce((s,l,j)=>s+(j===d?0:Math.max(0,Math.min(2,7-l))),0);
  if(rank<5)first[Number(d>=0)]=Math.min(first[Number(d>=0)],k);
 }return}
 for(let y=0;y<=Math.min(i<4?25:5,9-k);y++){
  types[i].forEach(j=>loss[j]+=y);go(i+1,k+y);types[i].forEach(j=>loss[j]-=y);
 }
}
go(0,0);
if(first[0]!==9||first[1]!==7)throw Error("erasure frontier");
const d=256,s=256,tau=128,M=d+2*s+tau;
if(M!==896||160*(1088+32+16+s/8+M/8)!==204800||163*1280!==208640)throw Error("size");
console.log({profiles,first,noDomainMax:8,oneDomainMax:6});
```
