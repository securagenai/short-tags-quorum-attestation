# Artifact: Short Tags for Quorum Attestation Without Prior Agreement

Version 1.5, 17 December 2026. Accompanies the paper of the same title by Georgios
Feretzakis, Anastasia Zafeiri and Alexandros Papaspyridis (securagen.ai). Results are
referred to by name; theorem numbers are those of the paper.

Everything here runs offline once the Lean toolchain is installed.

## Contents

| Path | What it is |
|------|------------|
| `lean/` | Lean 4 project `ShortAttest` (Lean 4.36.0, core library only: no Mathlib, no Batteries) |
| `lean/Audit.lean` | prints the axioms behind each of the 79 theorems |
| `lean/audit_output.txt` | the output we obtained |
| `code/paper_numbers.py` | recomputes the numbers of the section "Parameters and cost"; every inequality quoted in the paper is checked with exact integer or rational arithmetic, other exponents are printed as approximations (`~`) |
| `code/exact_game.py` | optimal adaptive adversary on tiny instances, by dynamic programming: without a support floor (equal to the soundness theorem) and with one (equal to the sharper count) |
| `code/attack_sim.py` | Monte-Carlo check of the interpolation attack (all identities except L-1 endorsers draw) against the binomial formula |
| `code/finite_converse.py` | exact-integer evaluation of the finite converse: r >= 32 (Example A), r >= 48 (Example B); with corruptions fixed in advance r >= 31 and r >= 47; closed form: r >= 25 and r >= 41, checked with exact rational arithmetic |
| `code/lemma_tests.py` | attempts to falsify the Bernoulli comparison and the channel lemma, on random channels and on projective planes |
| `code/*.expected.txt` | the output we obtained from each script |
| `.github/workflows/check.yml` | continuous integration: repeats every check below on GitHub's machines |
| `CITATION.cff` | citation metadata (used by GitHub and Zenodo) |
| `LICENSE` | Apache License 2.0 |

## Build the proofs

Install `elan`, the Lean version manager (https://github.com/leanprover/elan; on Windows
use the installer described there):

    curl -sSfL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh | sh -s -- -y --default-toolchain none

Then, in a new shell:

    cd lean
    lake build                 # about 25 s on two cores
    lake env lean Audit.lean   # axioms: propext, Classical.choice, Quot.sound only

`elan` reads the version from `lean/lean-toolchain`. There is no `sorry`, no `native_decide`
and no added axiom (from the top directory of the artifact):

    cd ..
    grep -rnE "\bsorry\b|native_decide|^axiom " lean/ShortAttest/     # prints nothing

## What is proved (Lean)

| Statement | Name | File |
|-----------|------|------|
| A false certificate contains at least `q - f - L + 1` honest mismatches | `discrepancy_count` | `Counting.lean` |
| One witness set: at most `S^(n-(k-D)) * a^(k-D)` bad coin sequences | `cnt1_le`, `bnd_eq` | `Game.lean` |
| All `choose n k` witness sets are enumerated, none missing | `masks_length`, `masks_complete` | `Union.lean` |
| Union bound over witness sets | `cntU_le_sum` | `Union.lean` |
| **Adaptive soundness for any (D, a)-code, counting form** | `adaptive_soundness`, `adaptive_soundness_prob` | `Union.lean` |
| Polynomial root bound over a commutative ring without zero divisors | `roots_zero`, `agree_points` | `Poly.lean` |
| **Adaptive soundness of the Reed–Solomon construction, counting form** | `rs_adaptive_soundness` | `Poly.lean` |
| Example A (`< 2^-167.2`) and Example B (`< 2^-129.8`) for the count, as quoted in Table 1 of the paper | `exampleA_rs_tenths`, `exampleB_rs_tenths` | `Numeric.lean` |
| The same with integer exponents (`< 2^-167`, `< 2^-129`) | `exampleA_rs`, `exampleB_rs` | `Numeric.lean` |
| Two quorums of `q` share at least `2q - n - f` honest members | `honest_intersection` | `Unique.lean` |
| **Uniqueness, combinatorial core: if `D + n + f <= 2q`, two accepted certificates carry the same claim** | `unique_claim`, `rs_unique_claim` | `Unique.lean` |
| Executable count equals the specification | `cntU_eq_cntUB` | `Compute.lean` |
| Concrete instance over GF(7): hypotheses hold, bound attained (4 of 8), uniqueness instantiated | `Sanity.tight`, `Sanity.rs_instance_tight`, `Sanity.unique_instance` | `Sanity.lean` |

1,563 lines, 79 theorems; `Audit.lean` checks the axioms of every one of them.

## What is not proved in Lean

* The reduction from the full game (corruptions, certificate selection) to the counting
  statements of soundness and uniqueness. It is argued on paper; for soundness it is the
  first paragraph of the proof of the soundness theorem.
* The sharper count (binomial factor C(n-L+1, k) instead of C(n, k)), which gives 39-bit
  tags for Example A. It has a paper proof and is confirmed by exhaustive search on six
  small games with q = n and f = 0, where its binomial factor is 1; the machine-checked bound is the one with C(n, k), which gives 40 bits.
* The lower bounds (deterministic encoders, no slack, the two necessary conditions for
  uniqueness, the finite converse with its three lemmas, the closed form and the
  asymptotic rate) and the interpolation attack. These have paper proofs only. The two
  certificates r >= 32 and r >= 48 are exact integer computations on top of those proofs.
* No field of characteristic two is constructed. The theorem holds for every ring that
  satisfies its hypotheses; GF(7) is checked to be an instance.
* The authentication layer (one-time signatures, registry) is not modelled.

## Model in one paragraph

`Draw` = (identity, statement, private coin). An adversary is a function from the list of
previous draws to the next identity and statement; it is deterministic, adaptive and
unbounded. A mask marks `k` of the `n` chronological positions. `cntU` counts the coin
sequences in `(Fin S)^n` for which the draws marked by some mask are all "compatible
mismatches" of one claim `y`: the signer's statement differs from `y`, yet its tag equals
the tag of `y` for the same coin. The theorem bounds this count for every adversary in
which each identity draws at most once.

## Run the scripts

From the top directory of the artifact:

    python3 code/paper_numbers.py
    python3 code/exact_game.py      # every optimum equals the corresponding bound
    python3 code/attack_sim.py
    python3 code/finite_converse.py   # about 1 s; reproduces the certificates
    python3 code/lemma_tests.py       # about 10 s

Each script prints exactly the content of the matching `code/<name>.expected.txt`.
Standard library only; tested with Python 3.11, 3.12 and 3.13.

## Continuous integration

`.github/workflows/check.yml` runs on every push. It installs Lean with `elan`, builds the
proofs, compares the axiom audit with `lean/audit_output.txt`, checks that no `sorry`,
`native_decide` or added axiom occurs, and reruns the five scripts against their recorded
outputs.

## License and citation

Copyright 2026 securagen.ai P.C. Licensed under the Apache License, Version 2.0; see
`LICENSE`.

Please cite the paper: G. Feretzakis, A. Zafeiri and A. Papaspyridis, *Short Tags for
Quorum Attestation Without Prior Agreement: Rate Bounds and a Machine-Checked Soundness
Core*, Cryptology ePrint Archive, 2026. Metadata for citing this artifact itself is in
`CITATION.cff`.
