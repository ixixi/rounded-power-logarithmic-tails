# Joint algebraic independence of rounded-power products and logarithmic tails

[YURI ODAGIRI](https://orcid.org/0009-0001-2250-1784) · Preprint · 31 December 2026

[Paper](paper/main.pdf) · [TeX source](paper/main.tex) · [Statement and declaration map](checks/Claims.tsv)

OpenAI Codex developed the Lean proofs and assisted with the mathematical arguments and the English manuscript.

## The result

Let $k$ be the field of algebraic numbers in $\mathbb C$. For $\gamma=(3+\sqrt 5)/2$ and $m\ge 1$ put

$$
 M_m=\prod_{j\ge 0}\frac{\lfloor\gamma^{m5^j}\rfloor}{\gamma^{m5^j}}.
$$

At least one of $(M_1,\log M_1)$ and $(M_5,\log M_5)$ is algebraically independent over $k$. The [four entries together are dependent](TailProof/Choice/Joint.lean) by `TailProof.firstFourDependent`. The proof leaves open which pair succeeds.

Keep all $M_d$ for positive $d$ prime to five. From each row of real logarithms $(\log M_{d5^r})_{r\ge 0}$ omit at most one time. There is **one choice for all rows** that makes the surviving logarithms and all the retained products jointly algebraically independent over $k$. The same logarithms are algebraically independent over the perturbation field of the companion paper.

For any $s$ distinct rows, the $2s$ products and logarithms taken at time $r$ have transcendence degree $2s$ except at most $s$ times over the entire set of natural numbers. In particular some $r$ between $0$ and $s$ works.

## Lean entry points

Use `import TailProof`. The [full map](checks/Claims.tsv) gives the TeX label, Lean declaration, source file and role of every named result. The main declarations are in the `TailProof` namespace.

| Paper | Lean | Scope |
| --- | --- | --- |
| §1, Theorem 1.1 | [`joint`](TailProof/Arithmetic/DiffFinal.lean) | One family of omissions over both coefficient fields and joint independence over $k$ |
| §1, Corollary 1.2 | [`commonTimes` and `oneOfTwo`](TailProof/Arithmetic/DiffFinal.lean) | Exceptional times and the concrete pair alternative |
| §2 | [`M_hasProd`, `M_pos`, `Y_diff`](TailProof/Products/Floor.lean) | Convergence, strict positivity and logarithmic differences |
| §2, Lemma 2.2 | [`product_mem_field`](TailProof/Products/Orbit.lean) | Every positive-index product lies in the perturbation field |
| §3, Lemma 3.3 | [`functionAI_ratFunc`](TailProof/Products/Function.lean) | Functional independence, with poles excluded in the rational function formulation |
| §3, Theorem 3.4 | [`productAI`](TailProof/Products/Value.lean) | Independence of all representative products by a finite shift and a quadratic norm |
| §4 | [`newPrime`](TailProof/Arithmetic/Prime.lean), [`independent_logs`](TailProof/Arithmetic/DiffK.lean), [`logFactorAI`](TailProof/Arithmetic/DiffBase.lean) | Primitive primes, rational linear independence, then algebraic independence |
| §4, Lemma 4.3 | [`differences` and `differences_over_orbit`](TailProof/Arithmetic/DiffFinal.lean) | Change of coefficient field for the labelled differences |
| §5, Lemmas 5.1 and 5.2 | [`independentEndpoints` and `choose`](TailProof/Choice/Select.lean) | Simultaneous selection by finite replacement and compactness |
| §5, Corollary 5.3 | [`finiteSupport`](TailProof/Arithmetic/DiffFinal.lean) | Common finite support of all circuits for finitely many rows |
| §5, last paragraph | [`initial_failure` and `summable_initial_failure`](TailProof/Products/OrbitExamples.lean) in `TailProof.Examples` | Independent increments alone cannot guarantee the initial time |

For $m \ge 3$ the proof finds a prime at which the quadratic unit has order $6m$. It treats the first two terms separately. The [cyclotomic estimates](TailProof/Arithmetic/PrimeBounds.lean) include the bound $\phi(6m) \ge 8$ for even $m \ge 3$ and show that an odd exceptional prime is the largest prime factor of $6m$.

The functional and value results use one polynomial obstruction on the fifth-power orbit. The value proof works with finite truncations and applies conjugation only to quadratic integers. Neither result requires the period field or the logarithm theorem.

The trace recurrence in §2 follows the idea of [`RPH/Examples.lean`](https://github.com/ixixi/rounded-powers-hilbert/blob/main/RPH/Examples.lean). The recurrence and floor estimate are proved here directly.

## Dependencies and checks

Use Lean 4.35.0 and the commits fixed in [`lake-manifest.json`](lake-manifest.json). The [companion library at b9f4c05f2dde](https://github.com/ixixi/relative-subspace-approximation/tree/b9f4c05f2dde1e3bb515c48ed661be3f3c16e280) supplies `OrbitProof.periodSeparation` and the port of [OpenAI's Lean sources](https://github.com/openai/math/tree/0364b3e06d1c3b91010358658966a9ae79491f15/lean). In the `OAI.NumberTheory.Transcendence` namespace, the logarithmic inputs are `Curves.log_mem_periodField` and `MixedTate.algebraicIndependent_logarithms`. They apply to the normalized factors, whose exponentials after taking real logarithms are algebraic. The full products require a separate argument.

The OpenAI sources in the companion library are distributed there under the [Apache License 2.0](https://github.com/ixixi/relative-subspace-approximation/blob/b9f4c05f2dde1e3bb515c48ed661be3f3c16e280/vendor/oai/LICENSE). See its [port and attribution notes](https://github.com/ixixi/relative-subspace-approximation/blob/b9f4c05f2dde1e3bb515c48ed661be3f3c16e280/vendor/oai/README.md) for the exact upstream revision and changes.

~~~sh
lake build TailProof TailsReview.Solution
lake env lean checks/Verify.lean
lake env lean checks/VerifyFinal.lean
~~~

[`Verify.lean`](checks/Verify.lean) checks every declaration contributed by the library and the solution, including private and generated declarations. It traverses all dependencies for axioms and rejects anything outside `propext`, `Classical.choice` and `Quot.sound`. It also checks the declaration map against the imported modules, source paths and manuscript labels. [`VerifyFinal.lean`](checks/VerifyFinal.lean) independently specifies fifteen statements, including the explicit product statement, both fields of coefficients, the time bound, finite support, the external inputs and the auxiliary bounds for primitive divisors. It checks the two-variable specialization of the perturbation-field definition in §2 and the chain of totient bounds for even indices in §4. It also verifies 42 direct references in the proof terms, including the actual uses of both period results and the logarithm theorem.

## Explicit comparison

[`TailsReview.Solution`](TailsReview/Solution.lean) proves `TailsReview.joint_tails` using the explicit real infinite products. A value of `none` keeps the entire row and `some r` omits exactly time $r$. The theorem retains the labels via a disjoint sum. [`TailsReview.Challenge`](TailsReview/Challenge.lean) contains one intentional placeholder for comparison and is kept outside the import closure of the solution and the two checks. Run the following separately on Linux with Bubblewrap available.

~~~sh
lake build TailsReview.Challenge
lake comparator
~~~

The comparison checks the joint indexed family. The stronger statements about coefficient fields, common times and finite supports are covered by the separate checks above.

## Rebuilding the paper

Run `pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error main.tex` twice from `paper/`. The proof diagram is drawn directly by TikZ.
