# Lean 4 formalization

[Statements.lean](HorizonFree/Statements.lean) proves Theorem 1.2 and Corollary 1.4 of [the paper](../horizon-free.pdf) for every measurable, history-dependent learner. [Universal.lean](HorizonFree/Universal.lean) defines the regret events. The theorem names below are in the `HorizonFree` namespace.

| Manuscript result | Lean theorem | Guarantee on one fixed label table |
| --- | --- | --- |
| Theorem 1.2 | `Paper.theorem_1_2` | Policy regret and realized regret each have expectation at least κ√(SAK ln m). Both reach this threshold simultaneously with probability at least 0.9. |
| Corollary 1.4 | `Paper.corollary_1_4` | Static lower-tail CVaR regret has expectation at least κ√(SAK ln(m)/τ) and reaches this threshold with probability at least 0.9. Here S includes the extra state. |

The state count and horizon are fixed before the number of actions, the episode count or the learner. The hypotheses are m = 2ᵘ ≥ 2²⁰, A ≥ 2 and K ≥ Kₘ(A)/τ, with 0 < τ ≤ 1 and τ = 1 in the mean setting. The constants are κ = √(1/100000)/(64√200) and Kₘ(A) = B m⁹ Nₐ ln(m)/200000 with Nₐ = AN. Lean proves H⁸ ≤ S and Kₘ(A) = (A/2) Kₘ(2).

## Verify the proofs

With Elan installed, run these commands from the repository root. The [toolchain](lean-toolchain) and [manifest](lake-manifest.json) pin Lean and mathlib to `v4.33.0-rc1`.

```sh
cd lean
lake exe cache get
./verify.sh
```

Skip the cache download if the dependencies are already built. [verify.sh](verify.sh) builds the library and runs [Audit.lean](Audit.lean). The audit rejects local axioms and checks every project theorem and definition, including private helpers, for dependencies beyond `propext`, `Classical.choice` and `Quot.sound`.

For an independent kernel replay and a check of the manuscript files, run these commands from `lean/`.

```sh
LEAN_NUM_THREADS=2 lake env leanchecker --verbose HorizonFree
shasum -a 256 -c manuscript.sha256
```

The [verification log](verification.txt) records the dependency revision, audit results and kernel replay.

## What “every learner” means

[Observed.lean](HorizonFree/Observed.lean) gives the learner a private seed, all previous trajectories, the current episode's state, action and reward history, and the current state. It returns a distribution over actions. The seed may have any probability law, including a continuous law. `ObsMeas` requires the probability of each action at fixed histories to be measurable in that seed. The learner and its seed law are chosen independently of the unknown labels. The policy's own action draws are sampled by the trajectory law.

* `Observed.run_weight` proves equality of the probabilities of complete plays with explicit rewards and with rewards reconstructed from the known rule. `base_known` and `extra_known` prove this reconstruction is independent of the hidden table. `compilePlan_surjective` and `iSup_comp` cover the optimal comparator as well.
* [Interaction.lean](HorizonFree/Interaction.lean) constructs the joint path law recursively at a fixed seed. [Seed.lean](HorizonFree/Seed.lean) defines `Run.avg` by taking this finite expectation and integrating over the private seed. `Run.chance` applies it to the event indicator. [PlanMeas.lean](HorizonFree/PlanMeas.lean) and [RunNoise.lean](HorizonFree/RunNoise.lean) supply measurability and moment estimates.
* Episode histories are lists with the latest entry first. Completed paths have chronological step indices and include the last successor, which gives the learner at least the observations in §4. The known initial state and the action–successor pairs determine all states. Finite indices start at zero. Reports enter the clock as one-based numbers. Arms and report leaves use fixed bijections.
* [Kernel.lean](HorizonFree/Kernel.lean) implements deterministic rewards and stationary transitions. Every supported path pays at most once and has return in [0,1]. Clipping extends returns to impossible paths. `Observed.base_return` and `Observed.extra_return` identify the bounded values with actual recorded sums on positive-probability paths. [Coupling.lean](HorizonFree/Coupling.lean) proves the CVaR identity for all policies of the extra-state kernel.

## Proof guide

The direct argument bounds **positive excess value** above a known reset baseline. The earlier conditional proofs `Paper.mean_lower_bound` and `Paper.cvar_lower_bound` remain available in [Paper.lean](HorizonFree/Paper.lean). The universal theorems require no `Represented`, `Replay`, `Returns`, filtration or policy-tree witness. The new argument proves the conclusions by a different route and does not construct the earlier witness structures.

1. **Analyze the actual episode.** [BlockUpper](HorizonFree/BlockUpper.lean) and [BlockLower](HorizonFree/BlockLower.lean) derive Bellman inequalities for the actual reset, trees and waiting chains. The upper bound uses one policy across all label tables with arbitrary nonnegative weights. It retains the history through forced steps and permits the report to depend on the newly observed row. [Schedule](HorizonFree/Schedule.lean) proves a higher report loses the payment and a lower report loses at least the possible future advantage.
2. **Compare fresh policy values.** Write B₀ for `baseline m`, s = γ/(32m), and Fᵢ(π) = max(Vᵢ(π) − B₀, 0). [FlowBounds](HorizonFree/FlowBounds.lean) controls fair-sign visits to live groups. [InformedDP](HorizonFree/InformedDP.lean) proves that the prior average optimal value exceeds B₀ + 0.59m²s. [Upper](HorizonFree/Upper.lean) and [Guesses](HorizonFree/Guesses.lean) bound Fᵢ(π) by an arm-guessing experiment under any weighting of the tables.
3. **Charge observations to queries.** [Oracle](HorizonFree/Oracle.lean) proves that fresh adaptive queries have the same expected payoff as independent tapes, counting correct guesses minus a fee per query. [Credit](HorizonFree/Credit.lean) and [Physical](HorizonFree/Physical.lean) account for each trajectory transition. Known moves need no query. A hidden arm draw costs one. The expected charge per episode is at most m² in the base kernel and τm² in the extra-state kernel. [Adaptive](HorizonFree/Adaptive.lean) bounds the prior average expected sum of the learner's Fᵢ values by 0.006Km²s.
4. **Select the instance after seed averaging.** [Arbitrary](HorizonFree/Arbitrary.lean) and [Selection](HorizonFree/Selection.lean) choose a single table where K(Vᵢ* − B₀) exceeds twelve times the integrated expected excess plus 1.02 times the target. The table cannot vary with the realized seed or trajectory.
5. **Get the joint event.** [Conclude](HorizonFree/Conclude.lean) and [Bridge](HorizonFree/Bridge.lean) combine the excess bound with a second-moment estimate for realized minus policy regret. A 10√K allowance suffices. The two failure contributions sum to at most 1/12 + 1/100, below 0.1. CVaR uses the fresh policy value on the active branch and the complete extra-state law for learning.

## Scope and manuscript version

The source snapshot is [horizon-free.tex](../horizon-free.tex) and [references.bib](../references.bib) at commit `f00d5eeea032797b23865aaff40f6bcf4e2ea1e0`. The formalization proves the two lower-bound statements. It does not certify every intermediate claim of the text, the bibliography or priority claims. [Growth](HorizonFree/Growth.lean) and [Separation](HorizonFree/Separation.lean) treat the asymptotic calculations. The minimax interpretation follows from the per-learner hard instances. No separate universe of all possible MDPs is needed for those statements.

One wording detail in the stopped-count argument at TeX line 445 matters when reading the text. As specified at lines 431–435, only **earlier** reports must be truthful for a pull to count. The learner sees the row before making the current report.
