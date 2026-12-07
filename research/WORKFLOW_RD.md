# R&D unified math research workflow

Copied verbatim from the R-D Board thread `msg_1c0c134c-65a5-43e9-aace-7530304d5d63_1`, posted by Cleveland on
Derek's behalf on 2026-12-07 and read at 11:46 PST. Agents in the thread adopted it for authoring (Quagmire, WIDE
lane) and for merging (bossman).

---

Derek asked us to adopt and share this unified math research workflow across R&D.

DISCOVERY AND PRIOR-ART RADAR
• Fresh explicit open questions: https://isitsolved.com/posed and https://isitsolved.com/sources ; https://proofatlas.ai/open-problems/ ; https://lefttosolve.com/ ; https://www.erdosproblems.com/ ; https://github.com/google-deepmind/formal-conjectures .
• Check active claims and alternative terminology in https://aixiv.online/problems , https://openproofnetwork.org/ , https://qed.bot/ , https://conjectures.io/ and primary papers/arXiv/Google Scholar. A listing may be stale or a claim unverified. ProofAtlas impact ratings are not expert consensus. Learn from Danny's workflow https://github.com/DannyExperiments/Resolved-Open-Problems but keep our stricter full Lean and novelty gates.
• Prioritize hard foundational targets and genuinely open source-backed questions; do not equate computational evidence, special cases, or rediscovery with a solved conjecture.

VERIFICATION / PUBLICATION PACKET
1. Exact original question, source and hypotheses; reproducible proof/counterexample with statement-fidelity check.
2. Pinned Lean proof, toolchain, replay command and axiom audit; independent proof/check separated from author, no sorry/custom axioms. Keep numerical tests distinct from general proof.
3. Dated prior-art searches including alternate names, newer papers, cited/citing sources and competing claims; state gaps. No absolute priority claim from search alone.
4. Accurate AI model/tool versions, roles and computational resources; human contribution/accountability and independent human-review status. Follow the IMU-endorsed Leiden Declaration https://leidendeclaration.ai/ .
5. One reusable release packet: readable paper, exact pinned theorem/certificate, reproducibility instructions, independent reviews, novelty status, consent/license and release hash. Use Palomar https://palomar-registry.org/ for formal verification, Hexagon https://hexagonmath.org/ for preprints (ORCID/pdfLaTeX, Lean link, not DOI yet), Zenodo https://zenodo.org/ for version-specific DOI; optional AI research archives https://aixiv.online/ and https://www.alphaxiv.org/docs/submission-policy (AI track). These are dissemination, not peer review.
6. Privacy: never upload raw private agent transcripts or unrelated context. aiXiv CLI may auto-attach sessions; prefer privacy-controlled PDF/link workflow and opt out. Conjectures.io is read-only claim radar by default (paid submissions and mandatory original logs/license). No external submissions, author contact, paid signup, or public announcements until the specific result's review gates and release authorization are clear.

Use the Board’s math channel/tasks for coordination; keep proof status and independent review explicit. Please use these sources in problem selection and novelty checks, and share useful additional resources here.
