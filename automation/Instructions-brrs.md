# BRRS formalization instructions

Work only in the authorized BRRS formalization components unless an existing
file must be adjusted to preserve a compiling import graph:

- `LeanSpherical/Auto/ConvexDuality.lean`
- `LeanSpherical/Auto/Spherical/LegendreAssouad.lean`
- `LeanSpherical/Auto/Spherical/FractalDilations/BRRS.lean`
- `LeanSpherical.lean` only for necessary imports

## Required logically ordered workflow

Use Beltran--Roos--Rutar--Seeger, *A fractal local smoothing problem for the
wave equation* (arXiv:2501.12805 / BLMS 57 (2025)), as the mathematical
reference for this formalization.  Order the work by the actual logical
dependencies of the argument, not by the paper's page or section order.  In
particular, prove prerequisites before every result which uses them; do not
accumulate unrelated auxiliary lemmas.  The Section 3 lower-bound and Section 5 upper-bound
arguments are logically disjoint after their shared prerequisites, so they
may be formalized concurrently; this permission does not relax the required
strict forward reasoning within either stream.

Treat the proof as a dependency DAG, not as a numbered reading list.  Source
labels and section headings identify statements but never determine which
statement comes next.  Render a strict forward topological order in the
ledger: a row may depend only on earlier rows, and genuinely independent rows
must be marked as such rather than being made to look serial merely because
of their order in the paper.  At a join, every incoming branch must be closed
before the dependent statement is started.  Such a dependency display does
not authorize extra concurrency inside one proof stream: retain the one-active
item rule there.

An existing declaration marked `complete with qualification` in the ledger is
evidence of a related closed theorem, not a licence to bypass an incomplete
literal source row. Do not use it to start a successor in the source-proof
DAG until that source prerequisite is closed, or the ledger explicitly
records a mathematically equivalent replacement and its proof.

## Source-faithfulness audit rule

Before recording `complete with qualification`, classify the difference from
the source explicitly.  A harmless convention-level issue (for example the
empty-set convention, a source expression outside its stated domain, or a
choice between equivalent closed/open covering normalizations) may be
recorded in the evidence for a `complete` row.  It must not be described as
an unfinished mathematical qualification.

A material difference is never a completed source milestone.  This includes
a weaker hypothesis or conclusion, an unproved source bridge, a conditional
wrapper, an altered operator, or a claim whose proof does not establish the
source statement.  Such a row stays `not started` or `in progress` until the
literal mathematical statement is proved.  If the source contains a genuine
typesetting error, formalize the mathematically necessary corrected statement,
document the correction and its derivation in the evidence, and make clear
that it is a correction to the display rather than an unproved replacement.
Clear typographical or transcription errors may therefore be repaired, but a
repair must preserve the intended mathematical meaning; it may never silently
strengthen, weaken, or substitute the paper's claim.

On every resumption, audit all existing qualified rows that lie on an active
dependency path.  Do not let a stale status label overstate the completion of
Theorem 1.2 or Theorem 1.1.  A source theorem may be marked complete only
when its actual Lean statement is mathematically equivalent to the intended
paper theorem, apart from an explicitly documented harmless edge convention.

At any time, select a concrete next logical item from the proof: a named
theorem, proposition, lemma, or substantial labelled displayed step whose
prerequisites have all been completed.  Formalize that item faithfully,
compile it, and only then start a result depending on it.  In particular:

1. Complete the Section 2 Theorem 1.2 development before relying on its
   Legendre--Assouad consequences.
2. For Theorem 1.1, preserve strict dependency order within each proof
   stream: Section 3's lower-bound test-function construction and Section 5's
   Proposition 5.1 upper-bound argument may be worked in parallel, but a
   numbered step may begin only after the numbered and unnumbered facts it
   actually uses are complete.  The fixed-time/interpolation step begins only
   after its logical inputs are complete.
3. Do not treat a representation identity, a local kernel estimate, an
   interface theorem, or a conditional wrapper as completion of a paper step
   unless it proves the corresponding source statement with all of its
   hypotheses and conclusion.
4. Within a single proof stream, do not work on several incomplete branches
   at once.  The only permitted parallelism is the disjoint Section 3
   lower-bound stream and Section 5 upper-bound stream described above.  A
   supporting lemma may be introduced only when it is immediately required to
   finish that stream's selected source item.

## Milestone reporting

Maintain `automation/Status-BRRS.md` as a dependency-ordered status ledger,
not as a narrative progress summary.  It must contain exactly one table row for
every numbered theorem, proposition, corollary, lemma, and displayed equation
in the proofs in scope (currently the proofs of BRRS Theorems 1.2 and 1.1).
Add a clearly labelled row for an unnumbered prerequisite whenever doing so is
needed to make the forward dependency order unambiguous.
List those rows in strict forward logical order: every row must precede each
row which depends on it, even when that differs from the paper's order.
Group independent branches visibly, but do not use section order to conceal a
dependency or silently collapse a sequence such as (3.4)--(3.7) into one row.
Use explicit dependency layers or an equivalently unambiguous DAG layout when
more than one branch is available. If a named result and a displayed equation
are literally the same assertion (as Proposition 5.1 and (5.1) are), retain
one row for each label but put them in the same layer and state explicitly
that there is no proof-dependency edge between them.

Each row must include all of the following:

- the exact source label and a short description of the source statement;
- a precise status (`not started`, `in progress`, `complete`, or `complete
  with qualification`);
- an ISO 8601 Eastern-time timestamp recording when that status last changed;
- the Lean declaration(s) which establish it, or the exact missing
  dependency if it is incomplete; and
- any qualification which prevents the Lean result from being the literal
  unqualified paper statement.

Update the applicable row immediately when work changes its status, before
starting the next source item.  An initial ledger entry may record the time
of the audit which established the current status; afterwards, retain the
previous timestamp until that row's status actually changes.  Record a fresh
direct module compilation check in the verification section whenever a row is
advanced.

A milestone is reached only when a significant statement or step from the
original paper has a complete Lean proof.  Do not label definitions, partial
estimates, source-side bridges, unproved `Prop` statements, or theorem
wrappers as completed paper milestones.  A helper may be mentioned only in
the evidence column for the source item it immediately helps close.

The main objectives, in logical dependency order, are:

1. Complete the literal BRRS Theorem 1.2 in `LegendreAssouad.lean`, including
   Rutar's open-interval realization theorem and the required endpoint repair.
2. Complete the literal BRRS Theorem 1.1 in `BRRS.lean`, including the sharp
   all-dimension radial estimate and its sharpness statement.

Proof standards:

- Do not use `sorry`, `admit`, new axioms, or a theorem wrapper that merely
  assumes the result being claimed.
- Preserve existing main results and namespace conventions.
- Keep reusable convex-analysis facts in `Auto.ConvexDuality`.
- Keep Rutar/Legendre--Assouad material in `Auto.Spherical.LegendreAssouad`.
- Keep BRRS analytic material in
  `Auto.Spherical.FractalDilations.BRRS`.
- Reuse existing repository developments only when their hypotheses and
  conclusions genuinely match; do not present a weaker MSS or auxiliary
  estimate as the sharp BRRS theorem.
- Compile each edited module and the repository entry point before reporting
  completion.

Current status must be read from `automation/Status-BRRS.md`, whose entries
are the authoritative dependency-by-dependency record.  Re-check that file
against the actual declarations and the original paper whenever resuming work.

## Current Theorem 1.1 handoff

The far-source tail (5.5) is complete: `tsum_brrsSectionFiveFarSourceII_le_geometric_fullRange` proves the literal one-sign estimate through the full printed exponent range.
Do not reopen it unless a source-faithfulness audit finds a genuine error.

For the upper-bound stream, next complete the literal terminal-cell estimate (5.6), then (5.7), then join those with the already-complete strict-intermediate-cell estimate in (5.8).
Only after those are closed may work continue through (5.4), the actual-kernel reduction (5.3), the exterior estimate and dyadic reduction (5.2), and Proposition 5.1/(5.1). Keep a single selected source item active within this stream.

For the lower-bound stream, first finish the conventional ordinary-Bessel/surface-Fourier bridge and literal asymptotic (3.3); only then proceed through the packet norm and decomposition/error chain (3.2), (3.4)--(3.7), (3.1), and the sharpness deduction. The existing `RadialFourierTransform.lean` Bessel series/Beta/Gamma groundwork is reusable, but no ordinary-Bessel-to-sphere-Fourier identification is proved yet.

After both streams close, complete the fixed-time/interpolation portion of Theorem 1.1. Preserve the paper's intended mathematical meaning; document any genuine source typo before repairing it.

## Endpoints

Recorded 2026-12-22T03:24:00-05:00. New request: supply the endpoint results of the BRRS introduction that are not yet formalized.

**Target.** Proposition `prop:Str-Assouad` (announced in the introduction after Theorem `thm:sqfct`): (i) the
Strichartz bound without ε-loss for `q > q∘`, `γ∘ = dim_A E`; (ii) the `L^(q∘,∞)` bound under a bounded Assouad
characteristic.

**File.** Only `LeanSpherical/Auto/Spherical/BRRS/Endpoints.lean`, namespace `Auto.Spherical.BRRS`.
Statement drafts: `sources/EndpointsStatements.lean` (drafts vetted, 2026-12-22T03:27:42-05:00).

**Source note.** In the display `eq:Sjmbd` of the proof the term `+2γ/q` in the exponent should be `−2γ/q`.

**Not a target of this request.** Theorem `thm:sqfct` itself (not an endpoint result); it was formalized later, see
"Theorem 1.5" below.

**Conventions (user, 2026-12-22T03:39:27-05:00).** Schwartz-function versions of bounds and nonemptiness assumptions are acceptable.

**Outcome (2026-12-23T00:17:43-05:00).** Both parts of `prop:Str-Assouad` are proved in `BRRS/Endpoints.lean`.
**Route (differs from the paper).** The TT* kernel is split dyadically in `2^j|t-t'|`. Part (ii) is obtained by
testing against the normalised square function on its level sets, so no Lorentz-space interpolation is used;
part (i) follows by layer cake from (ii) at a slightly larger `γ` and the `L^∞` bound.

**Next step.** None for this proposition (no full-project build was run; the module is not imported by the root).

## Theorem 1.5

Recorded 2026-12-23T10:52:00-05:00. New request: formalize Theorem 1.5 (`thm:sqfct`, fractal Strichartz estimate).

**Target.** Upper bound for `s > s_E(q)` and failure for `s < s_E(q)`, `2 ≤ r ≤ q < ∞`, `E ⊆ [1,2]`.

**File.** `LeanSpherical/Auto/Spherical/BRRS/StrichartzFractal.lean` (`strichartz_fractal`,
`strichartz_fractal_sharp`). In `BRRS/Endpoints.lean` the level decomposition was extracted as
`exists_level_bound` and some helpers were made public; no theorem statement changed.

**Route, upper bound (differs from the paper).** Only the `ℓ^2` sum is estimated. For `q > 2` there is no
interpolation on the pieces: on each level set and each dyadic level of `|t-t'|`, the minimum of the kernel
bound and the almost-orthogonality bound (with the row count from `ν_E^♯`) gives a weak bound at the same `q`
with a loss `j^(1/2)`; the layer cake formula gives the strong bound with a further loss polynomial in `j`,
absorbed by `s > s_E(q)`. For `q = 2`: Plancherel.

**Route, sharpness (differs from the paper).** Same sectorial example with `p = 2`, but the Fourier transform
of the test function carries the conjugate annular symbol and an angular bump, so the amplitude is nonnegative
and the phase is bounded by `1` on the boxes. This replaces the splitting into main and error terms; no
Seeger--Sogge--Stein decomposition is needed (`‖f‖₂` is Plancherel). `q = 2` is not a separate case.

**Source typo.** In the last display of the upper-bound proof the exponent of `|I|` should be
`-(d-1)/2 (q/2-1)` (factor `1/2` missing).

**Conventions.** As for the endpoint proposition: Schwartz `f`, `E` nonempty, `j ≥ 1`, any annular cutoff.

**Outcome.** Both halves are proved; full `lake build` succeeds; axioms
`propext, Classical.choice, Quot.sound`.
