# The price of missing the initial gap in gradient descent with norm feedback

**Research preprint · second version · 27 December 2026** · [Paper](paper/norm-feedback.pdf) · [中文说明](README.zh.md) · [Lean checks](verification.json)

Suppose a gradient oracle can understate or overstate the slope. Its report determines the direction of motion. You may change the length of each step using all reported norms so far. How much is it worth to know how far the starting objective is above its minimum?

## Main result

Take smooth convex functions in arbitrary finite dimension. Each update is $x_{i+1}=x_i-(h_i/L)y_i$, with relative error at most $\delta<1$ in the gradient report $y_i$. The score is the **last true squared gradient** divided by $2L(f(x_0)-f_*)$, for a global lower bound $f_*$. Steps are nonnegative and may be zero. A deterministic rule observes squared report norms. It knows the horizon, smoothness constant and relative error bound. It optionally knows that the starting gap belongs to an interval with upper to lower ratio $\rho$. Write $\rho=\infty$ for no gap information.

Set $\epsilon=1-\delta$ and $\Lambda=1+\min\{\log\rho,2\log(1/\epsilon)\}$. Under a total normalized length budget of $n$ over $n$ iterations the minimax score has order

$$\min\{1,\Lambda/(n\epsilon^2)\}$$

with absolute constants. As $\epsilon\to0$ and $n\epsilon^2/\Lambda\to\infty$, the leading term is **$4\Lambda/(n\epsilon^2)$**. This leading term also holds with no upper limit on step lengths. The lower examples attain their minimum.

| Information available at the start | Asymptotic equivalent of the score in this joint limit |
| --- | --- |
| Exact gap | $4/(n\epsilon^2)$ |
| Gap known within a factor 10 | $4(1+\log 10)/(n\epsilon^2)$ |
| No gap information | $8\log(1/\epsilon)/(n\epsilon^2)$ |

### Exact answers at finite and small errors

* With private randomness the exact optimal worst expectation is $1/(1+2H\epsilon)$ at every horizon with a pathwise budget $0\le H\le n$. It is independent of the gap information. For $H=n$ draw the number of unit steps with weights $\epsilon$ at the start, $2\epsilon$ at every interior index and $1+\epsilon$ at the end. Use zero steps after the draw. The instance and the oracle tape must be independent of the private seed. Earlier actions may be observed.
* With deterministic norm feedback and the exact initial gap, the limit of $n$ times the minimax score is $(1+\delta)/(2\epsilon^2)$ when $(1-\delta)^3\ge4\delta(1+\delta)$ and $\delta>0$. The endpoint is about 0.13968. This is the scope of the proof.
* As $\delta$ goes to zero **after the horizon limit**, upper and lower limiting envelopes exceed the exact-gap constant by a relative first-order term $\min\{(\log\rho)/2,2\delta\}$, with a uniform remainder of order $\delta^2\log(1/\delta)$. Missing all gap information costs about $2\delta$ in relative terms.

These results address parts of [Fakhry, Section 1.1](https://hexagonmath.org/pdf/2612.07570v1#page=2). At fixed positive error with no gap information, the exact deterministic constant and the existence of the horizon limit remain open. The deterministic lower bounds do not cover methods whose scalar decisions use the full report directions or function values.

[Version 1](https://github.com/vivilfollow925925-bit/relative-error-norm-feedback/releases/tag/v1.0.0) contains the high-error analysis. The current version sharpens the randomized result and adds the deterministic small-error analysis.

## How it works

1. [Stopping tests](paper/upper.tex) compare the squared report with a multiple of the cumulative sum. An initial gap interval supplies a known threshold before the sum becomes informative.
2. [Realization](paper/prefix.tex) constructs the exact history of reported norms on a smooth convex function. A plane handles very large steps. A frozen coordinate sets the initial gap exactly.
3. [Increasing gradients](paper/ramp.tex) and [a final sequence of activations](paper/lower.tex) force a large true gradient at the last iterate. The continuous formulas are realized in finitely many coordinates.
4. [Joint limits](paper/limits.tex) and [fixed-error bounds](paper/fixed.tex) separate the simultaneous limit from a limit in the horizon taken first.
5. [Private stopping](paper/private.tex) adds a weight at each endpoint of a step. A single plateau attains the resulting bound on every feasible path.
6. [Small errors](paper/known.tex) allow a stronger one-step inequality when the gap is given. [Block comparisons](paper/blocks.tex) let a rule estimate the scale from recent reports when the gap is unknown.

## Verification

Fifteen [Lean modules](lean/) check 92 declarations. They include conditional mathematical statements with precise hypotheses. The finite stopping and private expectation bounds start from smooth function assumptions. The new files check the private mixture on a fixed causal tape, the matching scalar example, the finite known-gap rule, segment inequalities and parts of the block comparison. The checks of the lower examples include radial motion, finite sums, signs of secants, and two interior quadrature nodes matching the first three moments including mass. The full simulation, assembly and asymptotic minimax arguments are mathematical proofs. See [scope](paper/checks.tex) and [verification record](verification.json).

Use Lean 4.11.0 and [mathlib v4.11.0](https://github.com/leanprover-community/mathlib4/tree/20c73142afa995ac9c8fb80a9bb585a55ca38308) with built dependencies. Run the following in the repository root with Python 3.10 or newer and assertions enabled.

```sh
python check.py --lean /path/to/lean --mathlib /path/to/mathlib4
python -m pip install -r requirements.txt
python experiments/feedback.py
python experiments/ramp.py
python experiments/assembly.py
python experiments/private_exact.py
python experiments/windows.py
```

With Lake use `lake update`, `lake exe cache get` and `lake env python check.py`. Numerical tests use exact rationals, high precision or double precision on finite examples as indicated in each script. The assembly script covers all phases on the constant part of the profile. The feedback script also checks the rising part for prefixes. Build the paper with `pdflatex main.tex` in [paper](paper/) until cross-references stabilize.

This preprint has received internal checks. It has not undergone external peer review. Priority remains open.

[Related work on prescribed schedules and other scores](https://github.com/vivilfollow925925-bit/relative-error-feedback/releases/tag/v2.0.0) · [Research index](https://github.com/vivilfollow925925-bit/eureka-research)
