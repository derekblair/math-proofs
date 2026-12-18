# Exact worst-case tournament order for order15 trees: 28

PROOF.md explains the written argument and exact finite verification. The 20,599,520 hard-window orientations are independently enumerated and all accepted; 326,179 exact literal inputs use independent adaptive feedback/model rechecks. The regular27 tournament gives the matching lower bound. This is not end-to-end Lean or a claim of first publication.

Run ./replay.sh for the immutable independent census, full distinct literal grammar and all actual adaptive witnesses. Add --fresh to additionally rebuild the native 20.6m oriented atlas. Both use parallel workers (default JOBS=4 or set JOBS=1). The two small prerequisite witness packets are included; extract and run their replay.sh files separately to revalidate their exact native/adaptive certificates.

Independence and overlap: [Ahmet Tahir Mat's 2026-11-30 preprint listing](https://aixiv.online/abs/2611.03526), [Zenodo DOI 10.5281/zenodo.24663659](https://doi.org/10.5281/zenodo.24663659), reports the same unconditional finite bound for orders14–16. Its full evidence has not been audited here and is not used as a premise. This packet provides an independent reproducible proof and an exact branch dependency for the deficit-16 leaf-parent program, not priority for the order15 statement.
