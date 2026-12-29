# Entropy annealing for policy mirror descent: Lean formalisation

This repository contains a formalisation in [Lean 4](https://lean-lang.org), using [Mathlib](https://github.com/leanprover-community/mathlib4), of the results of the paper

> D. Sethi, D. Šiška and Y. Zhang, *Entropy annealing for policy mirror descent in continuous time and space*, 2024. [arXiv:2405.20250](https://arxiv.org/abs/2405.20250)

The paper studies a policy mirror descent flow for entropy-regularised stochastic exit time control problems. It shows that the flow converges exponentially if the strength of the regularisation is fixed, and it gives convergence rates for the unregularised problem if the regularisation is decreased along the flow.

**The formalisation is conditional.** The paper relies on theorems on elliptic equations and on weak solutions of stochastic differential equations which are not available in Mathlib. They are explicit hypotheses of the Lean theorems, see [What is assumed](#what-is-assumed).

## Contents

| Path | Contents |
|---|---|
| [`lean`](lean) | the Lean project |
| [`article-entropy-annealing-for-policy-mirror-descent-in-cont-time-and-space`](article-entropy-annealing-for-policy-mirror-descent-in-cont-time-and-space) | the LaTeX source of the paper, with an additional Appendix C on the formalisation |

Appendix C gives the Lean statement of each result of Section 2, and the places where the formal proof differs from the one in the paper. It has a table translating the Lean notation into that of the paper. It also contains two proofs which are shorter than those in the paper: the well-posedness of the HJB equations without the Leray–Schauder theorem (Section C.5), and the bias for convex action sets without Laplace asymptotics (Section C.7). Corrections to the rest of the text are marked in magenta.

## What has been formalised

The numbers are those of the version of the paper in this repository. All names are in the namespace `EntropyAnnealing.ControlProblem`, and all theorems in the table are in [Main](lean/EntropyAnnealing/Main.lean).

| Result | Name in Lean |
|---|---|
| Proposition 2.2, Bellman equation for a fixed policy | `v_iff`, `value_eq`, `trace_bounded` |
| Theorem 2.3, well-posedness of the flow | `wellPosedness` |
| Theorem 2.4, the value function decreases along the flow | `cost_derivative`, `cost_antitone` |
| Proposition 2.5, optimal policy of the regularised problem | `verification` |
| Proposition 2.6, error bound | `error_bound` |
| Theorem 2.7, explicit error bound | `explicit_error_bound`, `explicit_error_bound_finite` |
| Corollary 2.8, exponential convergence for a constant scheduler | `error_bound_const` |
| Theorem 2.10, bias due to the regularisation | `verification_unregularised`, `regularisation_bias`, `tendsto_bias`, `optimal_policies_converge` |
| Theorem 2.11, finite action spaces, constant scheduler | `hamiltonian_finite`, `rate_finite_const` |
| Theorem 2.13, general action spaces, constant scheduler | `rate_const` |
| Proposition 2.14, bias for a minimiser in the interior | `biasRate_of_interior_min` |
| Proposition 2.15, bias for linear-quadratic coefficients | `biasRate_of_linear_quadratic` |
| Theorem 2.16, finite action spaces, annealing | `rate_finite_anneal` |
| Theorem 2.17, general action spaces, annealing | `anneal_converges`, `rate_anneal` |

The statements include the corrections marked in magenta in the paper, for example in Theorems 2.7 and 2.17. Table 1 in Appendix C also lists the auxiliary results. Remark 2.18 and the discussion of controlled diffusion coefficients in Section 2.6 have not been formalised.

## What is assumed

There are two hypotheses. They are not axioms, and each theorem which needs them has them in its statement.

- `EllipticTheory`, in [Setting](lean/EntropyAnnealing/Setting.lean): existence, an a priori estimate and the maximum principle for strong solutions of *linear* Dirichlet problems. This is the W^{2,p} theory in Chapter 9 of Gilbarg and Trudinger, combined with the Sobolev embedding.
- `ControlProblem.ItoKrylov`, in [Diffusion](lean/EntropyAnnealing/Diffusion.lean): existence of weak solutions, finite expected exit times, and Itô's formula for functions in Sobolev spaces (Krylov).

Mathlib has no stochastic integral, so weak solutions are defined through the martingale problem of Stroock and Varadhan. The equivalence of this definition with the usual one has not been formalised.

## Checking the proofs

Install Lean's version manager [elan](https://github.com/leanprover/elan) and run

```sh
cd lean
lake exe cache get   # downloads the compiled Mathlib; needs several GB of disk space
lake build
```

The correct versions of Lean and Mathlib (both 4.37.1) are selected automatically. A successful build means that Lean has checked all proofs. They do not use the placeholder `sorry`, and they depend only on Lean's three standard axioms. To confirm this for a given theorem, run for example

```sh
echo 'import EntropyAnnealing
#print axioms EntropyAnnealing.ControlProblem.rate_anneal' | lake env lean --stdin
```

which should list only `propext`, `Classical.choice` and `Quot.sound`. The two hypotheses above do not appear in this list. They are visible in the statement of the theorem, which `#check` prints.

Lean cannot check that the definitions and statements say the same as the paper. This has to be judged by reading them, and Appendix C is meant to make that easier.

## Building the paper

```sh
cd article-entropy-annealing-for-policy-mirror-descent-in-cont-time-and-space
latexmk -pdf main.tex
```

The file names in Appendix C are links to the local copy of the Lean files. To link to this repository on GitHub instead, change `\leanonlinefalse` to `\leanonlinetrue` at the top of `main.tex`.

Compiled PDFs are not tracked by git, except for a copy with the name `entropy-annealing-with-lean-appendix.pdf`. To add or update it, run

```sh
cp main.pdf entropy-annealing-with-lean-appendix.pdf
git add entropy-annealing-with-lean-appendix.pdf
```

and commit.

## Use of AI

The Lean code, Appendix C and this README were written by an AI system, Claude (Anthropic). It also proposed the corrections marked in magenta. The rest of the paper was written by its authors.

Five Lean files are taken or adapted from the [formalisation of an earlier paper](https://github.com/deterministicdavid/lean-fisher-rao-grad-flow-for-ent-reg-MDPs), which is available under the MIT licence: `Gibbs`, `KLMeasurable`, `Tilted`, `BddFunctions` and `GlobalODE`. This is stated at the top of each file.

## Licence

The Lean code, that is, the folder [`lean`](lean), is available under the [MIT licence](lean/LICENCE). This licence does not cover the paper.
