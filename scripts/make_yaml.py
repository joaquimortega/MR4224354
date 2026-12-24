#!/usr/bin/env python3
"""Write formalization.yaml from the header below and the list of theorems in comparator/config.json."""
import glob, json, re
T = json.load(open("comparator/config.json"))["theorem_names"]
files = sorted(glob.glob("VasersteinUncertainty/**/*.lean", recursive=True))
src = {f: open(f, encoding="utf-8").read() for f in files}
lines = sum(s.count("\n") for s in src.values())


def where(t):
    n = re.escape(t.removeprefix("VasersteinUncertainty.").removeprefix("BoxAtlas."))
    r = [f for f, s in src.items() if re.search(rf"^theorem {n}(?![\w.'])", s, re.M)]
    r.sort(key=lambda f: f.count("/"))  # helpers with the same name are in subfolders
    assert r and (len(r) == 1 or r[0].count("/") < r[1].count("/")), (t, r)
    return r[0]


def statement(t):
    """The text of the statement of `t`, up to its proof."""
    n = re.escape(t.removeprefix("VasersteinUncertainty.").removeprefix("BoxAtlas."))
    s = src[where(t)]
    m = re.search(rf"^theorem {n}(?![\w.'])", s, re.M)
    return s[m.start():s.index(":= by", m.start())]


HEAD = f'''# yaml-language-server: $schema=https://raw.githubusercontent.com/mathlib-initiative/formalization.yaml/main/schema/formalization.schema.json
# formalization.yaml (v0.4): repo-root metadata for this formalization project. Written by scripts/make_yaml.py.

version: "v0.4"

project:
  name: "An enhanced uncertainty principle for the Vaserstein distance (Carroll–Massaneda–Ortega-Cerdà 2020)"
  description: >-
    A Lean 4 / Mathlib formalization of T. Carroll, X. Massaneda, J. Ortega-Cerdà, "An enhanced uncertainty
    principle for the Vaserstein distance", Bull. Lond. Math. Soc. 52 (2020), 1158–1173 (MR4224354), with its
    corrigendum, Bull. Lond. Math. Soc. 53 (2021), 1520–1522 (MR4828008).

    Setting. Continuous functions with zero mean on the unit cube and on compact Riemannian manifolds; the
    Vaserstein distance W₁ between the positive and the negative part, and the Hausdorff measure of the zero set.

    Main results formalized: the uncertainty principle on the cube (Theorem 1) and on compact connected
    Riemannian manifolds (Theorem 2); the upper bound of W₁ for combinations of eigenfunctions of the Laplacian
    with high frequencies (Theorem 3) and the lower bound of the nodal sets; the degeneracy of the cost with
    signed plans for p > 1 (Proposition 1); the example for the exponent (Proposition 5).

    Techniques. Stopping time and the Besicovitch covering theorem (the argument of the corrigendum); a relative
    isoperimetric inequality for zero sets in boxes; Monge–Kantorovich duality (Tau Ceti), extended to finite
    measures; signed transport plans given by a spectral kernel; finite propagation speed.

    The formalization was directed by an author of the paper (J. Ortega-Cerdà). NOTEBOOK.md records the
    errors and gaps, the misprints, and the simplifications; a corrected version of the paper is
    fixed/vaserstein_uncertainty_fixed.pdf.
  authors:
    - "Claude Opus 5.6 and Claude Sonnet 5.6 (Anthropic), multi-agent run in Claude Code"
    - "Joaquim Ortega-Cerdà (direction)"
  responsible_maintainers:
    - "Joaquim Ortega-Cerdà"
  license: "Apache-2.0"

repository:
  role: "substantive-development"

sources:
  - title: "An enhanced uncertainty principle for the Vaserstein distance"
    authors: ["Tom Carroll", "Xavier Massaneda", "Joaquim Ortega-Cerdà"]
    id: "Bull. Lond. Math. Soc. 52 (2020), 1158–1173; doi:10.1112/blms.12390; MR4224354"
    type: "article"
    location: "the whole paper, except Proposition 2 and Remark 1, replaced by the corrigendum"
    relationship: "formalizes"
    note: >-
      The gaps and errors found, and how they are repaired, are in NOTEBOOK.md.
    author_endorsement: "participated"
  - title: "Corrigendum: An enhanced uncertainty principle for the Vaserstein distance"
    authors: ["Tom Carroll", "Xavier Massaneda", "Joaquim Ortega-Cerdà"]
    id: "Bull. Lond. Math. Soc. 53 (2021), 1520–1522; doi:10.1112/blms.12521; MR4828008"
    type: "article"
    location: "the whole note"
    relationship: "formalizes"
    author_endorsement: "participated"
  - title: "On the convergence of Riesz means on compact manifolds"
    authors: ["Christopher D. Sogge"]
    id: "Ann. of Math. (2) 126 (1987), 439–447"
    type: "article"
    location: "Lemma 2.1, as quoted in the paper, (20)"
    relationship: "background"
    note: >-
      The estimate (20) is proved (exists_abs_bernsteinKernel_le) by finite propagation speed, not with the
      parametrix of the wave equation. The statement was compared with the paper, not with this article.

related_formalizations:
  - id: "https://github.com/joaquimortega/MR2956935"
    relationship: "builds-on"
    note: >-
      13 files copied without changes in BeurlingLandau/ (VENDORED.md): decay of the spectral kernels of the
      Laplacian on a compact Riemannian manifold.
  - id: "https://github.com/joaquimortega/AnalysisToolkit"
    relationship: "builds-on"
    note: "Dependency (v0.3.0); it fixes the versions of Mathlib and Tau Ceti."
  - id: "https://github.com/TauCetiProject/TauCeti"
    relationship: "builds-on"
    note: >-
      Dependency (commit b1f62893): Riemannian distance and volume, Laplace–Beltrami operator, Green's
      identity, basis of eigenfunctions.

classification:
  arxiv: ["math.CA", "math.SP", "math.MG"]
  msc2020: ["28A75", "49Q22", "35P20", "58C40"]

status:
  scope: >-
    {len(T)} theorems checked by comparator, without sorry and without hypotheses from the
    literature.
    {len(files)} files, {lines} lines.
  sorry_count: 0
  sorry_in_definitions: 0
  axioms: ["propext", "Classical.choice", "Quot.sound"]
  main_results:
'''
TAIL = '''
automation:
  methods:
    - method: "agent"
      models: ["claude-opus-5-6"]
      framework: "Claude Code"
      tool_setup: >-
        One coordinator session: definitions, statements, a proof document per module, merging, the
        corrected paper. Three independent referee agents reviewed the statements and the proof documents.
        Each implementer worked in its own git worktree with a memory-capped build wrapper; a script listed
        at every merge the statements that had changed.
      cost:
        wall_time: "@WALL@"
        spend_usd: "subscription-based usage"
        hardware: "API-only; Lean builds on one Linux workstation"
      prompting_notes: >-
        Guides for implementers and reviewers (blueprint/GUIDE_*.md); statements frozen after review.
    - method: "agent"
      models: ["claude-sonnet-5-6"]
      framework: "Claude Code"
      tool_setup: "Implementers: proofs of the reviewed scaffold from the module documents, and the quality pass."
      cost:
        wall_time: "included above"
        spend_usd: "subscription-based usage"
        hardware: "API-only"
  spend_usd: "subscription-based usage"

fidelity:
  divergences: >-
    W₁ takes values in [0,∞] and is defined for all measures by couplings. Theorems 1 and 2 are proved together
    for spaces covered by finitely many bi-Lipschitz boxes (BoxAtlas). In Theorem 2 the manifold is connected,
    because its distance is finite. The Riemannian volume is characterized by dV = √det(g_ij) dy in the charts
    (IsRiemannianVolume), and the Laplacian is the trace of the Levi-Civita derivative of the gradient; both are
    the ones of Tau Ceti (isRiemannianVolume_riemannianVolume, laplacian_eq_laplaceBeltrami). H^{d-1} is the Hausdorff measure with the Euclidean
    normalization. The estimate (20) is proved for L ≥ λ₁; it is false as L → 0. The dyadic selection of the paper is
    replaced by the one of the corrigendum.

review:
  status: "agent-reviewed"
  reviewers:
    - "Independent referee agents (reviews/rv1 to rv5)"
  notes: >-
    Definitions, statements and proof documents were reviewed by agents. The few statements added or changed
    in answer to the reviews were not reviewed again. The main statements are checked by lake comparator
    against the self-contained VasersteinUncertaintyChallenge.lean.

alignment:
  namespace: "VasersteinUncertainty"
  note: "Definitions: VasersteinUncertainty/Defs.lean, VasersteinUncertainty/ManifoldDefs.lean, VasersteinUncertainty/Atlas.lean and VasersteinUncertainty/Selection.lean. Correspondence with the paper: README.md."

acknowledgements: >-
  Mathlib; Tau Ceti (TauCetiProject); leanprover/comparator; the formalization.yaml schema of the
  mathlib-initiative.
'''
WALL = open("scripts/wall_time.txt").read().strip() if glob.glob("scripts/wall_time.txt") else "about 5 hours"
body = "".join(f'''    - declaration: "{t}"
      file: "{where(t)}"
      sorry_count: 0
      axioms: ["propext", "Classical.choice", "Quot.sound"]
      comparator_config: "comparator/config.json"
      literature_dependencies: []
''' for t in T)
open("formalization.yaml", "w", encoding="utf-8").write(HEAD + body + TAIL.replace("@WALL@", WALL))
print(len(T), "theorems", len(files), "files", lines, "lines")
