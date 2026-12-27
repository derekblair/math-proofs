# Exact thresholds and rigidity for three-column Sidon sets

The paper is in conventional LaTeX format (paper.tex and paper.pdf). See EVIDENCE.md for precise statement, source packet hashes, verification results, novelty limitations and AI contribution disclosure. The same-set general extremal problem remains open.

## Reproduce

The certificates use Lean 4.34.1 and a pinned, existing Mathlib checkout at d13f23b723b8a846827a245b89c10fc7d3f11612. The bundled modules, source hashes, expected logs and prior certificates are the authoritative proof artifacts. The C++ and Python files in the Q8 packet are certificate-generation aids; they are not trusted or needed for verification.

To replay the original exact packets on a supported verification machine, use bash replay-all.sh MEMORY_MIB. A fresh build directory is created per packet, and no dependency is installed or downloaded. Each original packet has a manifest and independent receipts are separate. The historical author README files in each original packet document the stage before independent review; consult EVIDENCE.md for the updated results. Do not replay in the same directories twice without first moving the generated build directories out of the way.

The public-facing mathematical proof is independent of host labels. The replay scripts are configured for the three authorized verification hosts and their required memory limits. No artificial low-memory caps are used. To check on another machine, use the same pinned Lean/Mathlib and exact source/module order with appropriate memory resources; the mathematical theorem does not depend on machine name. The original packets are preserved unchanged.

No prior publication priority, general solution of Nathanson's question, human referee review or external publication is claimed.
