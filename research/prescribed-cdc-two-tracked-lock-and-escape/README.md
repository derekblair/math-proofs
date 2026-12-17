# An actual two-branch double-palette lock, and a two-switch escape

This literal control tests the global Kempe cycle criterion on two tracked stems. It does not contradict the six-mark flow theorem: the supplied original tree has a valid six-mark flow.

The JSON lists a proper colouring of the five-mark tree after collapsing the two pair-supported central literal cherries. Selected stems both have colour 1. For each of four disjoint outward comb tails, its listed leaves carry all five merged labels and at least two occurrences of merged label 0. In reconstructing the original tree, relabel the last such occurrence per tail by label 5, and expand each selected leaf into a cherry labelled 0,5. Each tail now carries all six labels. The independent checker reconstructs the full-support common core, finds exactly two branch vertices at the named corridor ends, and confirms the selected central edges and anchoring. Full tails also certify every marked cut has size at least four.

In the displayed balanced merged colouring, the colour-(1,2) endpoint multigraph has distinct tracked path-edges which form a 2-cut in their own component, while in palette (1,3) the selected leaves are the two ends of one path. Thus a single palette switch preserving balanced marks cannot distinguish the tracked stems in this particular colouring, even with all of the actual B=2 anchors present. A switch using (2,3) cannot affect stems of colour 1. This is not a universal lock.

The script computes actual physical paths, searches simple cycles in their endpoint multigraphs, and produces a sequence of two valid switches that leaves the selected stems coloured 2,1. It independently checks properness at every internal vertex and exact XOR-zero at every mark after each action. With the final stems distinct, it enumerates the four combinations of literal cherry load choices and finds exactly one that balances the six marked loads of the specified original tree.

Run `python3 check.py`. The witness is completely literal and no generator or randomized replay is needed.
