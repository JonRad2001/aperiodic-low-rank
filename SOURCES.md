# Sources, earlier work and contributions

## The question

M. V. Volkov, [*List of Results on the Černý Conjecture and Reset Thresholds for Synchronizing Automata*](https://arxiv.org/abs/2508.15655), entry B2. Strongly connected aperiodic automata with $n$ states always have a reset word. The entry conjectures that length $n-1$ suffices and reports that this was confirmed by exhaustive search for two letters up to 11 states and for three letters up to 7 states. It gives $\lfloor n(n+1)/6\rfloor$ as the best general upper bound, from Volkov's [*Synchronizing automata preserving a chain of partial orders*](https://doi.org/10.1016/j.tcs.2009.03.021).

The same question is [an open problem on Left to Solve](https://lefttosolve.com/p/sync-aperiodic-strong-n-1). The definitions in [OMAStatements](OMAStatements/S_sync_aperiodic_strong_n_1.lean) come from there, written by thatoneguy006. The upstream file states the open problem with a placeholder proof. Our copy turns it into a proposition that nothing asserts.

## Work this repository builds on

* **Qwert-ly**, [reduction R1, pull request 353562](https://github.com/lefttosolve2/open-math-agents/pull/353562). It introduced the projection onto minimal states, the reduction to the components of a stable order and the proof for connected orders with at most three minimal or three maximal states. The file is [included](OMAReductions/R_sync_aperiodic_strong_n_1_R1.lean) under the Apache License 2.0 with one marked change. Our proof imports `connected_min_le_three` and lemmas on orbits.
* **winsid96**, [reduction R2, pull request 395667](https://github.com/lefttosolve2/open-math-agents/pull/395667). For a word of length $s$ whose image is covered by three states it proves the bound $n-1$ if $16s<n$, and if $4s<n$ for two states. For a single letter this already covers rank three when $n>16$. Our result covers rank five and all $n$, but needs a single letter. The three-point argument used here is adapted from [pull request 398189](https://github.com/lefttosolve2/open-math-agents/pull/398189).
* **vavo**, [computer-assisted argument for connected orders with four minimal states](https://github.com/vavo/open-math-agents-submissions/blob/c424f09ca7789495389c3e2795be7c406cc03e91/research/dual-reset-2866/four.md). It is a written argument without a Lean proof. Our four-point tables answer a narrower question and were generated separately, but the idea to search over projected alphabets comes from there.
* **A. N. Trahtman**, [*The Černý Conjecture for Aperiodic Automata*](https://arxiv.org/abs/2105.09105), and Volkov's paper above for stable partial orders. We claim no novelty for Section 1 of the proof.

## Neighbouring results

* E. Rodaro and R. Venturi, [*The hereditariness problem for the Černý conjecture*](https://arxiv.org/abs/2509.17992) and [*On the structure of possible minimal counterexamples to the Černý conjecture*](https://arxiv.org/abs/2612.02285), study when bounds pass from quotients to an automaton. They treat general synchronizing automata and the quadratic Černý bound. In the parts we could read we found no linear merging bound $n-c$ for aperiodic automata.
* Volkov's entry A7 covers letters of small rank in general synchronizing automata and gives the bound $(n-1)^2$.
* M. V. Volkov, [*Slowly synchronizing automata with idempotent letters of low rank*](https://arxiv.org/abs/1807.07048), constructs strongly connected automata with letters of rank $n/2$ that need about $n^2/2$ letters. They are not aperiodic. A small rank alone does not give a linear bound with constant 1.
* The [companion project](https://github.com/JonRad2001/aperiodic-reset) constructs automata that attain $n-1$ for every $n\ge6$.

## Limits of the search

Literature and repository checks were made on 29 and 30 December 2026. They covered arXiv, web search, the problem board and all pull requests for this problem on Left to Solve. They did not cover zbMATH or MathSciNet, and two of the papers above were read only in part. We found no earlier statement of the two results. That does not prove priority, and we would like to hear about anything we missed.

## Contributions

* **Jonathan Radeck** ([@JonRad2001](https://github.com/JonRad2001)) initiated and funded the project, chose the direction and the parallel use of several AI systems, set the publication criteria and approved the public release. He maintains the repository. He does not claim to have derived the proofs by hand.
* **OpenAI Codex (GPT-6.3 Astra)** agents found and formalized the theorems on small rank and on merging classes, including the finite tables.
* **Claude Opus 5.6** wrote [LowRank.lean](LowRank.lean) with the combined statements and the result on smallest counterexamples, wrote the numerical test and the English text, compared the results with the literature and rebuilt all modules from source.
* The people named above did the earlier work. None of them has endorsed this repository. No independent human review has taken place.
