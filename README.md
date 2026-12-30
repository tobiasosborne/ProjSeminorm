# ProjSeminorm

A Lean 4 formalization investigating whether the projective tensor seminorm is
multiplicative on pure tensors **without** assuming isometric bidual embedding.

**Answer: no.** The property fails over `ℚ₂` already in dimension 2. The
counterexample is formalized in
[`ProjSeminorm/CrossPropertyFails.lean`](ProjSeminorm/CrossPropertyFails.lean).

**Status**: 11 Lean files, sorry-free, standard axioms only, builds against mathlib
`v4.27.0`.

## The Problem

For a finite family of seminormed spaces `{E_i}` over a nontrivially normed
field `𝕜`, the **projective seminorm** on `⨂[𝕜] i, E i` is defined as:

```
π(x) = inf { ∑_j ∏_i ‖m_j(i)‖ : x = ∑_j ⨂_i m_j(i) }
```

The infimum is over all representations of `x` as a sum of pure tensors.

**The question** ("Cross Property"): is it always true that `π(⨂ₜ m_i) = ∏ ‖m_i‖`?

The **upper bound** `π(⨂ₜ m_i) ≤ ∏ ‖m_i‖` is trivial (take the one-term
representation). The lower bound is the hard part.

### Origin

Mathlib4 PR [#33969](https://github.com/leanprover-community/mathlib4/pull/33969)
(by David Gross and Davood Haji Taghi Tehrani) proves multiplicativity under an
additional hypothesis:

```lean
theorem projectiveSeminorm_tprod_of_bidual_iso
    (m : Π i, E i)
    (h_bidual : ∀ i, ‖inclusionInDoubleDual 𝕜 _ (m i)‖ = ‖m i‖) :
    projectiveSeminorm (⨂ₜ[𝕜] i, m i) = ∏ i, ‖m i‖
```

The `h_bidual` hypothesis requires that each `m i` has the same norm in its
double dual. This holds automatically over `ℝ` and `ℂ` (by Hahn-Banach).

**This project asks**: can `h_bidual` be removed over a general
`NontriviallyNormedField`?

## Results

### The Cross Property is false in general

mathlib's `NormedSpace` over `ℚ_p` only requires the ordinary triangle
inequality, so a norm on a `ℚ_p`-vector space need not be ultrametric. That is
where the property breaks.

Let `E := ℓ¹(ℚ₂³) / span{(1,1,1)}` with the quotient norm. This is a
2-dimensional normed space over `ℚ₂`: concretely `ℚ₂²` with

```
‖(x, y)‖ = inf_t ( |x - t| + |y - t| + |t| )
```

the largest norm for which `e₁`, `e₂` and `e₁ + e₂` all have norm `≤ 1`. Let
`a`, `b` be the images of the first two basis vectors and `v := a + 2 • b`. Then:

```
‖v‖ = inf_t ( |1+t| + |2+t| + |t| ) = 3/2                 so ‖v‖ · ‖v‖ = 9/4

v ⊗ v = -(a ⊗ a) + 2 • (b ⊗ b) + 2 • ((a+b) ⊗ (a+b))
cost  = |-1| + |2| + |2| = 1 + 1/2 + 1/2 = 2  <  9/4
```

* **Lower bound on `‖v‖`**: three uses of the ultrametric inequality in the
  *field* give `max(|1+t|, |t|) ≥ 1`, `max(|2+t|, |t|) ≥ 1/2` and
  `max(|1+t|, |2+t|) ≥ 1`, which force the sum to be at least `3/2`. (The Lean
  file proves `3/2 ≤ ‖v‖`, which is all the argument needs; `t = 0` gives
  equality.)
* **Why the cheap representation exists**: `E` has three norm-one directions
  in a 2-dimensional space, so representations are not unique, and in a
  non-archimedean field a small coefficient is absorbed into a larger one at no
  cost. The product representation `(a + 2b) ⊗ (a + 2b)` pays for the cross
  terms `2 • (a ⊗ b + b ⊗ a)`; rewriting them as
  `2 • ((a+b) ⊗ (a+b) - a ⊗ a - b ⊗ b)` lets them be absorbed.

Formal statements, in namespace `ProjSeminorm.CrossPropertyFails`:

```lean
theorem cross_property_fails :
    projectiveSeminorm (⨂ₜ[ℚ_[2]] i, (![v, v] : Fin 2 → E) i)
      < ∏ i, ‖(![v, v] : Fin 2 → E) i‖

theorem not_unconditional_cross_property :
    ¬ ∀ (𝕜 : Type) [NontriviallyNormedField 𝕜] (ι : Type) [Fintype ι] (F : ι → Type)
        [∀ i, SeminormedAddCommGroup (F i)] [∀ i, NormedSpace 𝕜 (F i)] (m : Π i, F i),
        projectiveSeminorm (⨂ₜ[𝕜] i, m i) = ∏ i, ‖m i‖
```

Not formalized: the same construction with `v = a + p • b` works over `ℚ_p` for
every prime `p` (`‖v‖ = 1 + 1/p`, cost `1 + 2/p`, gap `1/p²`).

### Where the Cross Property does hold (all sorry-free)

| Theorem | File | Hypothesis |
|---|---|---|
| `projectiveSeminorm_tprod_of_bidual_iso` | `WithBidual.lean` | `h_bidual` (the statement of PR #33969, re-derived via norming sequences and a continuous dual distribution map) |
| `projectiveSeminorm_tprod` | `RCLike.lean` | `𝕜` is `ℝ` or `ℂ` |
| `projectiveSeminorm_tprod_ultrametric` | `SchneiderReduction.lean` | `𝕜` complete and non-archimedean, each factor finite-dimensional with an ultrametric norm |
| `projectiveSeminorm_tprod_l1` | `L1CrossProperty.lean` | each factor has a basis `b` with `‖v‖ = ∑ j, ‖b.coord j v‖ * ‖b j‖`; any `𝕜` |
| `collinear_cost_ge` | `CancellationTrick.lean` | no hypothesis on the spaces, but only for representations whose second factors are collinear (binary tensor product) |

The `ℓ¹` case shows that `h_bidual` is sufficient but not necessary: for the
norm `|x| + |y|` on `ℚ_p²` the bidual norm of `(1, 1)` is at most `1`, while
`‖(1, 1)‖ = 2`, yet the Cross Property holds there.

### Consequence for mathlib

`h_bidual` cannot simply be dropped from
`projectiveSeminorm_tprod_of_bidual_iso`. The statement with `h_bidual` and its
`RCLike` corollary are the right ones for mathlib.

## What the earlier analysis got wrong

Until December 2026 this project conjectured that the Cross Property holds
unconditionally. Three claims in the older documents are false:

* *"Over `ℚ_p`, Ingleton's theorem gives Hahn-Banach, so `h_bidual` is
  automatic."* Ingleton's theorem is about ultrametric normed spaces over
  spherically complete fields. It does not apply to norms that only satisfy
  the ordinary triangle inequality.
* *"In finite dimensions `h_bidual` always holds, so a counterexample must be
  infinite-dimensional."* The counterexample is 2-dimensional.
* *"The only doubtful case is non-spherically-complete fields such as `ℂ_p`."*
  Spherical completeness is not the dividing line. What matters is whether the
  norms on the spaces are ultrametric.

The following files predate the counterexample and are kept as a record of the
investigation. Their conjectures that the Cross Property holds unconditionally
(including the "FD-CP" conjecture) are refuted: `CROSS_PROPERTY_REPORT.md`,
`PROOF_STRATEGY.md`, `AGENT_GAMMA_REPORT.md`, `RESEARCH_PROPOSALS.md`,
`report/`, `reports/`, `three-term-cp/`, and the session log in `HANDOFF.md`
before Session 28.

## Mathematical Background

### Why `h_bidual` enters the duality proof

For functionals `f_i ∈ E_i*` with `‖f_i‖ ≤ 1`:

```
|∏ f_i(m_i)| = |dualDistrib(⨂ f_i)(⨂ m_i)| ≤ ‖dualDistrib(⨂ f_i)‖ · π(⨂ m_i)
```

Since `‖dualDistrib(⨂ f_i)‖ ≤ ∏ ‖f_i‖ ≤ 1`, taking the supremum over `f_i`
gives:

```
∏ ‖inclusionInDoubleDual(m_i)‖ ≤ π(⨂ m_i) ≤ ∏ ‖m_i‖
```

The left side equals `∏ ‖m_i‖` precisely when `h_bidual` holds. Over a
non-archimedean field every functional is ultrametric
(`|f(x + y)| ≤ max(|f(x)|, |f(y)|)`), so functionals cannot see the
non-ultrametric part of a norm, and the left side can be strictly smaller.

### Why the direct algebraic approach fails

Given `v ⊗ w = ∑ v_j ⊗ w_j` with `{w_j}` linearly dependent, one can reduce
to an independent set `{w_k}_{k≤s}` by writing `w_j = ∑_k a_{jk} w_k` and
combining: `u_k = v_k + ∑_{j>s} a_{jk} v_j`. For the **reduced**
representation the lower bound holds (`reduced_representation_cost_ge` in
`DirectApproach.lean`):

```
∑_k ‖u_k‖ · ‖w_k‖ = ‖v‖ · ∑_k |c_k| · ‖w_k‖ ≥ ‖v‖ · ‖w‖
```

But connecting this to the **original** cost requires
`∑_k |a_{jk}| · ‖w_k‖ ≤ ‖w_j‖`, while the triangle inequality gives only
`‖w_j‖ ≤ ∑_k |a_{jk}| · ‖w_k‖`, the wrong direction. The counterexample shows
this obstruction is real: a representation with linearly dependent vectors can
be strictly cheaper than every reduced one.

### Related literature

* Schneider, *Nonarchimedean Functional Analysis*
  ([notes](https://ivv5hpp.uni-muenster.de/u/pschnei/publ/lectnotes/nfa.pdf)),
  Prop 17.4, proves multiplicativity for the ultrametric "max" projective norm
  on ultrametric normed spaces, using ε-orthogonal bases.
  `SchneiderReduction.lean` adapts this to mathlib's "sum" seminorm.
* `ℝ` or `ℂ` with the norm `|x|^p`, `0 < p < 1`, is also a nontrivially normed
  field; normed spaces over it are the `p`-normed quasi-Banach spaces. N. J.
  Kalton, *An example in the theory of bilinear maps*, Canad. Math. Bull. 25
  (1982), 377–379, gives a `p`-convex quasi-Banach space `E` on which every
  continuous bilinear map into a `p`-convex quasi-Banach space is zero. Read in
  the present setting, the projective seminorm vanishes on `E ⊗ E`. This
  translation is ours and is not formalized.

## Open questions

* Which condition on the norms characterizes the Cross Property? `h_bidual` is
  sufficient but not necessary. An easy common generalization of the bidual
  and `ℓ¹` cases (not formalized): the property holds whenever each norm is a
  supremum of seminorms `x ↦ ‖T x‖` with `T` a linear map into an `ℓ¹`-type
  space, functionals being the 1-dimensional case. By the counterexample, not
  every norm over `ℚ_p` is of this form.
* What is the exact value of `π(v ⊗ v)` in the counterexample? The
  formalization only shows `π(v ⊗ v) ≤ 2`.

## File Structure

| File | Lines | Content |
|---|---|---|
| `Basic.lean` | 27 | Imports, universe variables, namespace |
| `NormingSeq.lean` | 51 | `isLUB_opNorm`, `exists_norming_sequence` |
| `DualDistribL.lean` | 69 | `projectiveSeminorm_field_tprod`, `dualDistribL` (continuous dual distribution), evaluation and norm bounds |
| `WithBidual.lean` | 106 | `projectiveSeminorm_tprod_of_bidual_iso` |
| `RCLike.lean` | 43 | `projectiveSeminorm_tprod` (unconditional over `ℝ`/`ℂ`) |
| `DirectApproach.lean` | 146 | Formal analysis of why the direct algebraic approach fails |
| `CancellationTrick.lean` | 158 | `tmul_norm_product_eq`, `collinear_cost_ge` |
| `SchneiderReduction.lean` | 874 | `exists_epsOrthogonal_basis`, `projectiveSeminorm_tprod_ultrametric` |
| `L1CrossProperty.lean` | 140 | `projectiveSeminorm_tprod_l1` |
| `CrossPropertyFails.lean` | 242 | **The counterexample**: `cross_property_fails`, `not_unconditional_cross_property` |
| `Counterexample.lean` | 125 | Documentation only: case-by-case summary of where the property holds and fails |

### Dependency chain

```
Basic.lean
├── DualDistribL.lean  (+ NormingSeq.lean)
│   ├── WithBidual.lean
│   │   └── RCLike.lean
│   └── SchneiderReduction.lean  (+ CancellationTrick.lean)
├── L1CrossProperty.lean  (+ CancellationTrick.lean)
├── DirectApproach.lean
├── CrossPropertyFails.lean
└── Counterexample.lean
```

## API Note

This project pins mathlib `v4.27.0`. There, `‖x‖` for `x : ⨂[𝕜] i, E i` uses
`injectiveSeminorm`, so the project writes `projectiveSeminorm x` explicitly
throughout. In current mathlib the norm on `⨂[𝕜] i, E i` is the projective
seminorm and `injectiveSeminorm` is deprecated; porting forward will need the
statements adjusted accordingly.

## Building

```bash
lake exe cache get                      # once, in a fresh clone
lake build ProjSeminorm 2>&1 | tail -40
```

**Never** run bare `lake build`, and do not skip the cache step: either one
compiles all of mathlib from source (~2 hours).

## Related

- **Mathlib PR**: [#33969](https://github.com/leanprover-community/mathlib4/pull/33969)
- **Mathlib file**: `Mathlib/Analysis/Normed/Module/PiTensorProduct/ProjectiveSeminorm.lean`

## License

Apache 2.0
