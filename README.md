# Short reset words for aperiodic automata

Imagine a machine with $n$ states and a few buttons. You do not know which state it is in. A **reset word** is a fixed sequence of buttons that ends in the same state no matter where the machine started. How long does the shortest one have to be?

For strongly connected aperiodic automata the conjectured answer is at most $n-1$. This is [entry B2 in Volkov's list](https://arxiv.org/abs/2508.15655) and still open. The best general bound listed there is $\lfloor n(n+1)/6\rfloor$. This repository proves $n-1$ under two extra conditions, for every number of states and every finite alphabet. The proofs are checked in Lean.

*Strongly connected* means that every state can be reached from every other. *Aperiodic* means that no word moves states around in a cycle of length two or more.

## Results

**1. One button with at most five outcomes is enough.** If some letter maps the whole state set onto at most five states, there is a reset word of length at most $n-1$. Nothing is assumed about the other letters.

**2. Classes can be merged at a fair price.** Let a congruence have $c$ classes. If one class has at most three states, or if all classes have at most five, then each class can be merged into one state by a word of length at most $n-c$. So a reset word of the quotient extends to a reset word of the automaton with at most $n-c$ more letters, and the bound $n-1$ passes from the quotient to the automaton.

**3. What a smallest counterexample would look like.** If the conjecture fails, take a counterexample with the fewest states. Every letter then has at least six outcomes. For every congruence except equality, all classes have at least four states and some class has at least six.

| Statement in [LowRank.lean](LowRank.lean) | Content |
|---|---|
| `LowRank.rank_five` | Result 1 |
| `LowRank.merge_class`, `LowRank.lift_short` | Result 2 |
| `LowRank.quotient_rank_five` | Results 1 and 2 combined |
| `LowRank.smallest_counterexample` | Result 3 |

These statements use only finite sets, lists and iteration, so they can be read without the rest of the code. [PROOF.md](PROOF.md) contains the mathematical argument. [SOURCES.md](SOURCES.md) lists the work this builds on and where the searches for earlier results stopped.

The conjecture itself stays open. Our methods stop when all letters have six or more outcomes.

## Check it yourself

You need [elan](https://github.com/leanprover/elan), Git and Python 3.11 or newer.

```sh
lake exe cache get
lake build
python3 -B tests/audit.py
python3 -B tests/examples.py
```

The audit replays every module in the Lean kernel and queries the axioms behind every theorem of `LowRank.lean`. Only `propext`, `Classical.choice` and `Quot.sound` are allowed. The [examples](tests/examples.py) are independent of the proofs. They search random automata for violations and work through a 14-state automaton in detail. The [public workflow](.github/workflows/check.yml) runs all of it.

## Credit

This is a contribution to a problem that several people have worked on in public. The largest part of the foundation is [the reduction by Qwert-ly](https://github.com/lefttosolve2/open-math-agents/pull/353562), written for [Left to Solve](https://lefttosolve.com/p/sync-aperiodic-strong-n-1). It is [included here](OMAReductions/R_sync_aperiodic_strong_n_1_R1.lean) and used for the case of at most three minimal states. Ideas from vavo and winsid96 are credited in [SOURCES.md](SOURCES.md).

[Jonathan Radeck](https://github.com/JonRad2001) started and paid for this project, chose the direction, ran several AI systems against each other and set the rule that only machine-checked statements are published as proved. GPT-6.3 Astra agents in Codex found and formalized both main results. Claude Opus 5.6 wrote the common statement file with the combined results, rebuilt everything from source, compared the results with the literature and prepared the release. No human specialist has refereed the text so far.

Licensed under [Apache 2.0](LICENSE).
