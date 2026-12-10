# Kernel certificate: nine physical grid profiles

Exact durable readback of all 21 source inputs reassembled 557,523 UTF-8 bytes, SHA256 499569edb6c3de154ecb4b9f3bef5498c053c1096cb6c93eade8625d0d0b1546. Entry point tokushige-d34-grid-full-assemble.py. Extract `grid-lean-source.tar.gz` from this directory, change into the resulting `source` directory, then run:
    set -o pipefail
    python3 tokushige-d34-grid-full-assemble.py | lean -j 1 -M 3000 --stdin
This writes no source or build artifact and uses serial, 3GB-bounded verification. Tested Lean 4.34.1 commit 5045d0056413266e57c625dcd7c365b10e377c52, exit 0, 253.72 seconds, 2,739,324 KiB peak. Final theorem uses propext, Classical.choice, Quot.sound only; no new axioms, sorry, or native_decide. There is no separate namespace rewrite: the glue explicitly calls WeightedNatLaw.scoreLaw to avoid the previously local rank4 scoreLaw name. The source archive contains the exact verified assembly inputs. Existing frozen rows and numerical modules are unchanged.

Exact named theorem:
    Tokushige34.Grid.nine_physical_grid_profiles
      (a b : Nat) (ha : a ∈ hues) (hb : b ∈ hues)
      (center : Nat → Word) (hc : ∀ r, valid (center r)) :
      ∃ w ∈ pool,
        (∀ r ∈ hues, ∀ h ∈ hues, inBand (r+1) (wordPrefixCount (atCell w) a b r h)) ∧
        (∀ r, 4 ≤ r → ∀ h ∈ hues, inBand r (countHue (center r) w h))

In the normalized nine-type grid there is one short size-2 slot at (a,b), and the other eight slots each have size 4. The theorem ranges over all nine short locations and arbitrary legal ternary suffix centers. It has no bank-coverage or numerical-budget hypotheses. The witness is a literal tester in the physical nine-slot Cartesian pool. Prefix truth is checked for every tester; suffix counts are exact physical difference counts. The two row-bank coverage theorems and four axiom-free roster identity lemmas connect physical laws to both numerical certificates. Rank 4 uses the certified adaptive bound 20,465,273,736; ranks 5–22 use certified one-hue bounds and a joint union, all larger ranks are automatically safe. Aggregate bad-mass upper 46,237,787,550, pool mass 46,438,023,168. This does not formalize the earlier 118,030,176-profile atlas or claim a theorem for all profiles without it.

Input SHA256 roster (all read back verbatim):
4c683a0558bde89a94a6a6efc59c116aaaf0865ae750b9a3927a084db3e3817e  tokushige-d34-bank10-generator-1.lean
6f6988bcfa57e512653d6fa5e498e82d80a601886de145d248c2837717e14d43  tokushige-d34-bank10-generator-2.lean
c0519b9cca66f1f643e9c65450f2f5ea751b47381b75197173b91bc333b7e37e  tokushige-d34-bank10-generator-3.lean
baab8d1d47b9bb53b06080c9f88d765fbad3ddbe46569966ea8d9fcdc15feaa0  tokushige-d34-bank12-generator-1.lean
6d2a4c28e4f89ba37ffc7594b96c4ce01bd6294749a1cdd3149254e0de135cf1  tokushige-d34-bank12-generator-2.lean
60e97d67580604d04019fc573335a461d0e49fe31a5348c50fd792e20f3931dd  tokushige-d34-tail17-integrated-1.lean
222df3cfe402abe97e3f4aef8f44299a02c1105c86305c5cf90e04ce99dbafda  tokushige-d34-tail17-integrated-2.lean
60d3449433202b5bdb91461b34918f0863abf24cccbb14b5f510fef6995875ac  tokushige-d34-tail17-integrated-3.lean
672a10dc53fb471e0bd3b45f584205c0b15b8d0cc8d8a7a4457d1fad8b98aa0c  tokushige-d34-tail17-integrated-4.lean
e70e0d80564aa46c9cb00627ce96d2838f0eae3d18301a2124a4e95dd2e4895e  tokushige-d34-tail17-integrated-5.lean
d3fa0ba48994035bab41600deb83da18dab760ca108c28dae46971469fdd597d  tokushige-d34-tail17-integrated-6.lean
6f67f60acd48acddc2ffb0d3d6b6b73360c46becab0fe3d195d0c323a613559f  tokushige-d34-rank4-exceptional-full-1.lean
09ce432cb06f9ecbdebdc7272a4ce747a55c636f5ddd246cd9717ea51d3f850c  tokushige-d34-rank4-exceptional-full-2.lean
8aef1dc5e50d33498377de76af8ec950fd0a2a7acb3a7f13f94b87b48121dddd  tokushige-d34-rank4-exceptional-full-3.lean
0e21c17462a33fe1733c30ed09263b5a7a827d38264bd83f7dfaf5d98da09d50  tokushige-d34-rank4-ordinary-full-1.lean
9b52d197b4bc2721519a19fa218e6d97e373c9ab6bfa68c8a5c8bc1f7a2eb475  tokushige-d34-rank4-ordinary-full-2.lean
f7f60cdea668cf4cf6eeafe6cbacbe730a2a82c763a1bf854fce405cbc7a2fd2  TokushigeWeightedNatLaw.lean
5f64b1409cacd3c9001501889618771bf1e7e3338bff4736722c801c26cead8d  tokushige-d34-grid-physical-shell-1.lean
8e13248c5e816ddd64ef9c530c3e66c252bb8d3df5b33eb380b1c09f2b83867c  tokushige-d34-grid-prefix-used.lean
3506ab5d4b42f0d3eca3b661e517a1acdac9d02841a50ab940953dc533590532  tokushige-d34-grid-physical-shell-2.lean
a3442c7508a887bdcf5894befcc248838518d88bdc2a292906f17679813d148f  tokushige-d34-grid-concrete-glue.lean
