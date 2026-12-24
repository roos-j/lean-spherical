## Formalization of spherical maximal functions

[![Lean](https://github.com/roos-j/lean-spherical/actions/workflows/lean_action_ci.yml/badge.svg?branch=master)](https://github.com/roos-j/lean-spherical/actions/workflows/lean_action_ci.yml)

This repository contains formalizations for some of the basic Lebesgue space theory of spherical maximal functions with an emphasis on restricted dilation sets, as well as related results. It includes in particular a formalization of Bourgain's circular maximal theorem.

Original results that have not previously appeared:

* (Dec 24, 2026) Solutions to remaining problems from [Roos-Seeger '25](https://arxiv.org/abs/2511.11283): [`LeanSpherical/Auto/Problems`](https://github.com/roos-j/lean-spherical/tree/master/LeanSpherical/Auto/Problems)
* (Dec 17, 2026) Counterexample for fractal local smoothing, Conjecture 1.6 of [BRRS '25](https://arxiv.org/abs/2501.12805): [`Auto.Problems.FractalLocalSmoothing.theorem_one`](https://github.com/roos-j/lean-spherical/blob/bf88443a20179ad9a19bdffc0a6f6a2ec436af82/LeanSpherical/Auto/Problems/FractalLocalSmoothing.lean#L3786-L3794)
* (Dec 15, 2026) Counterexample for weak (1,1) boundedness of the parabolic maximal function, Remark 2.2 of [Roos-Seeger '25](https://arxiv.org/abs/2511.11283): [`Auto.Problems.ParabolicWeakEndpoint.oneSidedMaximal_not_weakTypeOne`](https://github.com/roos-j/lean-spherical/blob/bf88443a20179ad9a19bdffc0a6f6a2ec436af82/LeanSpherical/Auto/Problems/ParabolicWeakEndpoint.lean#L2875-L2876), [`Auto.Problems.ParabolicWeakEndpoint.symmetricMaximal_not_weakTypeOne`](https://github.com/roos-j/lean-spherical/blob/bf88443a20179ad9a19bdffc0a6f6a2ec436af82/LeanSpherical/Auto/Problems/ParabolicWeakEndpoint.lean#L2878-L2879)
* (Dec 15, 2026) Counterexample for weak (1,1) boundedness of the lacunary spherical maximal function, Problem 2.1 of [Roos-Seeger '25](https://arxiv.org/abs/2511.11283): [`Auto.Problems.LacunarySphericalEndpoint.dyadicSphericalMaximal_not_weakTypeOne`](https://github.com/roos-j/lean-spherical/blob/bf88443a20179ad9a19bdffc0a6f6a2ec436af82/LeanSpherical/Auto/Problems/LacunarySphericalEndpoint.lean#L15143-L15144)

Completed formalizations with human-written Lean statements:

* (Jul 29, 2026) Stein's spherical maximal theorem: [`Spherical.eLpNorm_sphericalMaximal_le`](https://github.com/roos-j/lean-spherical/blob/bf88443a20179ad9a19bdffc0a6f6a2ec436af82/LeanSpherical/Theorems.lean#L38-L45)
* (Aug 24, 2026) Bourgain's circular maximal theorem: [`Spherical.eLpNorm_sphericalMaximal_le`](https://github.com/roos-j/lean-spherical/blob/bf88443a20179ad9a19bdffc0a6f6a2ec436af82/LeanSpherical/Theorems.lean#L38-L45)
* (Aug 25, 2026) Lacunary spherical maximal theorem: [`Spherical.RestrictedDilations.eLpNorm_lacunarySphericalMaximal_le_schwartzMap`](https://github.com/roos-j/lean-spherical/blob/bf88443a20179ad9a19bdffc0a6f6a2ec436af82/LeanSpherical/Theorems.lean#L85-L91)
* (Aug 25, 2026) $`L^p \to L^p`$ bounds for restricted dilation sets: [Seeger-Wainger-Wright '08](https://doi.org/10.1017/S0305004100073503): [`Spherical.RestrictedDilations.eLpNorm_restrictedSphericalMaximal_le`](https://github.com/roos-j/lean-spherical/blob/bf88443a20179ad9a19bdffc0a6f6a2ec436af82/LeanSpherical/Theorems.lean#L66-L75)
* (Aug 25, 2026) Power weights, Thm. 1.1 of [Fraccaroli-Roos-Seeger '26](https://arxiv.org/abs/2602.17613): [`Spherical.PowerWeights.closure_typeSet_eq`](https://github.com/roos-j/lean-spherical/blob/bf88443a20179ad9a19bdffc0a6f6a2ec436af82/LeanSpherical/Theorems.lean#L123-L127)
* (Aug 28, 2026) $`L^p`$ improving for fractal dilation sets, $`d\ge 2`$, large sets: Thm. 1.1 of [Roos-Seeger '23](https://arxiv.org/abs/2004.00984)
* (Aug 28, 2026) Typeset characterization theorem: Thm. 1.2 of [Roos-Seeger '23](https://arxiv.org/abs/2004.00984)
* (Oct 15, 2026) Endpoint power weight estimates, [FLLRS '26](https://arxiv.org/pdf/2610.18316)

Completed formalizations with machine-generated Lean statements:

* (Aug 26, 2026) $`L^p`$ improving for fractal dilation sets: Thm. 1 of [AHRS](https://arxiv.org/abs/1909.05389),
and Thm. 2 of [AHRS](https://arxiv.org/abs/1909.05389) (sharpness examples)
* (Sep 1, 2026) Legendre-Assouad function characterization: Thm. 1.2 of [BRRS '25](https://arxiv.org/abs/2501.12805)
* (Sep 3, 2026) Fractal local smoothing on radial functions: Thm. 1.1 of [BRRS '25](https://arxiv.org/abs/2501.12805)
* (Sep 6, 2026) Spherical maximal functions on radial functions [BRS '24](https://arxiv.org/abs/2412.09390)
* (Dec 22, 2026) Spherical maximal functions on Heisenberg groups: [RSS '22](https://arxiv.org/abs/2103.09734)
* (Dec 22, 2026) Spherical maximal functions on Heisenberg groups, restricted dilation sets: [RSS '23](https://arxiv.org/abs/2208.02774)

### Palomar

Some of the results in this repository have been registered on Palomar:

* (Oct 20, 2026) Endpoint power weight inequalities for spherical maximal functions in Lean: [PALOMAR-2026-10-20-000016](https://palomar-registry.org/entry.html?id=PALOMAR-2026-10-20-000016&version=1)
* (Sep 8, 2026) Formalization of power weight inequalities for spherical maximal functions: [PALOMAR-2026-09-07-000007](https://palomar-registry.org/entry.html?id=PALOMAR-2026-09-07-000007&version=3)
* (Sep 6, 2026) Spherical maximal functions: theorems of Stein and Bourgain: [PALOMAR-2026-09-06-000003](https://palomar-registry.org/entry.html?id=PALOMAR-2026-09-06-000003&version=1)

### Autoformalization

Almost all of the ~890k lines of code in this project were machine-generated by coding agents, mainly:

* (Jul/Aug 2026) Codex/gpt-5.6-terra-ultra, Claude/opus-5-high
* (Oct 2026) Claude/Opus 5.5 Medium, Codex/GPT-6 Astra Light, Codex/GPT-6.1 Sol Ultra
* (Nov 2026) Codex/GPT-6.2 Sol Light
* (Dec 2026) Claude/Sonnet 5.6 Medium (supervised by Claude/Opus 5.6 Medium)

This project maintains strict separation of machine-generated code from human-generated code. All machine-generated code is located in the `Auto` subfolder and lives in the `Auto` namespace in Lean.

The only human-generated code consists of definitions and main theorem statements. 
These are located in [`Definitions.lean`](https://github.com/roos-j/lean-spherical/blob/master/LeanSpherical/Definitions.lean).
and [`Theorems.lean`](https://github.com/roos-j/lean-spherical/blob/master/LeanSpherical/Theorems.lean), respectively.

(Dec 24, 2026) Remaining problems from Roos-Seeger '25: Claude/Opus 5.6 Medium was given an ~80 page manuscript with solutions, generated by GPT-6.3 Astra Pro, and instructed to autoformalize it, including prerequisites, using Sonnet subagents. This took about 18 hours, 660M tokens (95% cache reads, ~$250 at API cost) and created ~158k lines of Lean.

(Dec 22, 2026) Claude/Opus 5.6 Medium was instructed to autoformalize both RSS papers using Sonnet subagents and to supervise their progress. Appropriate prerequisites from FIO theory were identified and formalized automatically. This full process took less than 6 hours, 276M tokens (94% cache reads, $109 at API cost) and created ~59k lines of Lean. No further prompts beyond the initial set of instructions were needed.

(Dec 2026) Initially, the plan was to keep this consistent for all main results, but with recent advances in AI this appears no longer necessary. AI-generated theorem statements are reviewed both by a human and by the next tier AI relative to what generated them.

(Oct 15, 2026) FLLRS: The bulk of the paper was formalized by Claude Opus 5.5 Medium, but it was not able to complete the case `d = 2, gamma = 1` which requires local smoothing and is not detailed in the source paper. This estimate was originally proved in  an earlier paper by J. Lee. The remaining task was completed by Codex/GPT-6.1 Sol Ultra, which was instructed to follow a certain simplification of the original argument. (Likely the Ultra setting was not needed for this task.)

(Aug 25, 2026) FRS, `d=2`: In a final stage, the remaining theorems in the repository were also generalized to the planar case. The main obstruction here was the type set characterization theorem of Fraccaroli-Roos-Seeger which relies on an input from an older paper of Duoandikoetxea-Vega that had to be formalized as well to fully finish the planar case. This was done using Claude/opus-5-high and took about 6 hours. 

(Aug 25, 2026) Bourgain: In the next stage, Bourgain's circular maximal theorem was formalized. This is a significantly deeper result than anything that had been done so far in this repository. The first step was to generate a blueprint using gpt-5.6-sol-pro. It was given the instructions to follow the standard argument via Mockenhaupt-Seeger-Sogge's local smoothing estimate for the wave equation. It then took several days worth of running Codex/5.6-terra-ultra continuously before the MSS theorem, and Bourgain's theorem were both formalized. Perhaps unsurprisingly, the main bottleneck were the combinatorial Kakeya-type estimates for plates.

(Aug 25, 2026) AHRS: The next stage began an attempt to autoformalize arXiv:1909.05389 and successfully finished the lower bounds Thm. 2. The process was paused before Thm. 1 could be finished, but Thm. 1 of arXiv:1909.05389 was completed in a later session with Claude/opus-5. 

(Aug 2, 2026) FRS, `d >= 3`: In the next stage, the main theorem of [arXiv:2602.17613](https://arxiv.org/abs/2602.17613) was formalized, with the additional assumption `d >= 3`. This took a single session with Codex/gpt-5.6-terra-ultra that ran for ~25h.

At this point the formalization had grown to about ~180k lines of code.

(Aug 2, 2026) Stein's theorem:
The formalization proceeded in several stages. First, Stein's spherical maximal theorem and its necessary prerequisites were formalized. Many of these prerequisites are not currently in Mathlib, though some of them are contained in existing projects such as the [Carleson project](https://github.com/fpvandoorn/carleson). These include Marcinkiewicz interpolation, weak (1,1) boundedness of the Hardy-Littlewood maximal function, Fourier decay of the surface measure of the sphere, and other basic things.

### Prerequisite results

Many standard theorems in harmonic analysis are contained in this project. They could be cleaned up and presented in convenient, reusable form:
  - Mikhlin multiplier theorem
  - Hardy-Littlewood maximal function
  - Rademacher functions / Khinchine's inequality
  - Littlewood-Paley theory
  - interpolation theorems (several redundant versions currently)
  - Stationary phase estimates, surface measure Fourier decay
  - Mockenhaupt-Seeger-Sogge local smoothing estimate
  - Cotlar-Stein lemma
  - Calderon-Vaillancourt theorem
  - Hardy-Littlewood-Sobolev inequality
  - Hörmander's L^2 oscillatory integral estimate
  - Oscillatory integrals with the cone condition
  - Oscillatory integrals with fold singularities (Greenleaf-Seeger)
  - Bourgain's restricted weak-type interpolation
  - Convex duality for the Legendre transform
  - Fourier transform of radial functions
  - Basic facts on fractal dimensions including Minkowski dimension, Assouad dimension, Assouad spectrum, Legendre-Assouad function
  - Lee's endpoint estimate for the circular maximal function
  - Square function estimate for the cone
  - Multilinear restriction estimate
  - Incidence estimate for circles (Marcus-Tardos, Pramanik-Yang-Zahl)
  - Whitney decomposition
