# Actual middle windows for a mixed core

The proof chooses the center at middle position 2a−1 inside a real maximum-forward order. Independently allocating representatives in the predecessor suffixes and successor prefixes fixes the two arm embeddings and their physical rank deadlines. The ranks do not need to be sorted by their images.

For a left arm x at middle position ℓ, all selected left ranks below floor((2a−1−ℓ)/2) are physically later than x. Thus at most floor(ℓ/2) left arms occur before x; the analogous argument bounds later right arms. The small ranks suffice for prioritized crossing allocation after relabeling source arms. This is the geometry input, not the complete pool assembly or embedding.

Run `lake build Mathproofs.Combinatorics.TournamentDiameterFourMixedDeadlines` from the Lean project.
